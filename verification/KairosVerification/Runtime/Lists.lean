/-
Proofs of the native list operations (`Kairos/Runtime/Lists.lean`): each
computes Logos's function on the decoded arguments. They are stated against
Logos's definitions (`__eo_list_erase_rec` and the others), so a change to
those breaks this file, not the checker. A native for a program CPC has
dropped is stated against a copy of Logos's definition (`Dropped.lean`).
-/
import Kairos.Runtime.Lists
import KairosVerification.Gen.Intern
import KairosVerification.Runtime.ListModel
import KairosVerification.Runtime.Dropped

namespace Kairos.Native
open Eo Kairos Store SmtEval

variable {sem : Sem}

/-! ## Facts about ids -/
theorem Ok.withStore' {α : Type} {f : Store → K α} {σ : Store} {Q : α → Store → Prop}
    (h : Ok (f σ) σ Q) : Ok (Kairos.withStore f) σ Q := h

theorem view_zero {σ : Store} (hI : Inv sem σ) : σ.view 0 = .Stuck := by
  simp [Store.view, hI.stuck0]

theorem ne_zero_of_app {σ : Store} (hI : Inv sem σ) {l a b : Id} (hv : σ.view l = .Apply a b) :
    l ≠ 0 := by
  rintro rfl; rw [view_zero hI] at hv; cases hv

theorem dec_stuck_iff {σ : Store} (hI : Inv sem σ) {x : Id} (hx : x < σ.size) :
    σ.decode x = .Stuck ↔ x = 0 := by
  constructor
  · intro h
    exact decode_inj hI x 0 hx (size_pos hI) (by rw [h, decode_zero hI])
  · rintro rfl; exact decode_zero hI

theorem dec_eq_iff {σ : Store} (hI : Inv sem σ) {x y : Id} (hx : x < σ.size) (hy : y < σ.size) :
    σ.decode x = σ.decode y ↔ x = y :=
  ⟨decode_inj hI x y hx hy, fun h => h ▸ rfl⟩

/-- A cell `Apply (Apply f x) y`, read back. -/
theorem cell_dec {σ : Store} (hI : Inv sem σ) {l fx y f x : Id}
    (hl : σ.view l = .Apply fx y) (hfx : σ.view fx = .Apply f x) :
    σ.decode l = .Apply (.Apply (σ.decode f) (σ.decode x)) (σ.decode y) := by
  rw [decode_of_view hI hl]
  simp only [Node.toTerm]
  rw [decode_of_view hI hfx]
  rfl

theorem cell_valid {σ : Store} (hI : Inv sem σ) {l fx y f x : Id} (hlv : l < σ.size)
    (hl : σ.view l = .Apply fx y) (hfx : σ.view fx = .Apply f x) :
    fx < σ.size ∧ y < σ.size ∧ f < σ.size ∧ x < σ.size := by
  obtain ⟨h1, h2⟩ := valid_of_app hI hlv hl
  obtain ⟨h3, h4⟩ := valid_of_app hI h1 hfx
  exact ⟨h1, h2, h3, h4⟩

/-- An id that is not a cell does not read as one. -/
theorem not_cell {σ : Store} (hI : Inv sem σ) {l : Id}
    (h : ∀ fx y, σ.view l = .Apply fx y → ∀ f x, σ.view fx = .Apply f x → False) :
    ∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False := by
  intro F X Y hd
  obtain ⟨fx, y, hl, hfx, _⟩ := decode_Apply_inv hI hd
  obtain ⟨f, x, hfx', _, _⟩ := decode_Apply_inv hI hfx
  exact h fx y hl f x hfx'

theorem not_cell_of_view {σ : Store} (hI : Inv sem σ) {l : Id}
    (h : ∀ fx y, σ.view l = .Apply fx y → False) :
    ∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False :=
  not_cell hI fun fx y hl _ _ _ => h fx y hl

theorem not_cell_of_head {σ : Store} (hI : Inv sem σ) {l fx y : Id} (hl : σ.view l = .Apply fx y)
    (h : ∀ f x, σ.view fx = .Apply f x → False) :
    ∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False :=
  not_cell hI fun fx' y' hl' f x hfx => by
    rw [hl] at hl'; cases hl'; exact h f x hfx

@[simp] theorem ite_true' (a b : Term) : __eo_ite (.Boolean true) a b = a := by
  simp [__eo_ite, native_ite, native_teq]
@[simp] theorem ite_false' (a b : Term) : __eo_ite (.Boolean false) a b = b := by
  simp [__eo_ite, native_ite, native_teq]
@[simp] theorem ite_stuck' (a b : Term) : __eo_ite .Stuck a b = .Stuck := by
  simp [__eo_ite, native_ite, native_teq]

theorem eo_eq_ids {σ : Store} (hI : Inv sem σ) {x z : Id} (hx : x < σ.size) (hz : z < σ.size)
    (hx0 : x ≠ 0) (hz0 : z ≠ 0) :
    __eo_eq (σ.decode x) (σ.decode z) = .Boolean (decide (x = z)) := by
  rw [__eo_eq.eq_3 _ _ (fun h => hx0 ((dec_stuck_iff hI hx).mp h))
    (fun h => hz0 ((dec_stuck_iff hI hz).mp h))]
  simp only [native_teq, Term.Boolean.injEq]
  by_cases h : x = z
  · subst h; simp
  · have : ¬ σ.decode z = σ.decode x := fun e => h ((dec_eq_iff hI hz hx).mp e).symm
    simp [h, this]

/-- The answer of a list walk: `none` is the list itself (not `Stuck`). -/
def OPost (sem : Sem) (σ : Store) (l : Id) (t : Term) (r? : Option Id) (σ' : Store) : Prop :=
  Inv sem σ' ∧ Extends σ σ' ∧
    match r? with
    | none => σ.decode l = t ∧ l ≠ 0
    | some r => r < σ'.size ∧ σ'.decode r = t

theorem OPost.some_zero {σ : Store} (hI : Inv sem σ) {l : Id} :
    OPost sem σ l .Stuck (some 0) σ :=
  ⟨hI, Extends.refl σ, size_pos hI, decode_zero hI⟩

theorem OPost.none_of {σ : Store} (hI : Inv sem σ) {l : Id} {t : Term} (h : σ.decode l = t)
    (hl : l ≠ 0) : OPost sem σ l t none σ :=
  ⟨hI, Extends.refl σ, h, hl⟩

/-- The value of a walk, as an id: `none` is the list. -/
theorem OPost.sim {σ σ' : Store} {l : Id} {t : Term} {r? : Option Id} (hl : l < σ.size)
    (h : OPost sem σ l t r? σ') :
    Post sem σ t (match r? with | none => l | some r => r) σ' := by
  obtain ⟨hI', hE, h⟩ := h
  cases r? with
  | none => exact ⟨hI', hE, Nat.lt_of_lt_of_le hl hE.size_le, by rw [decode_extends hE l hl]; exact h.1⟩
  | some r => exact ⟨hI', hE, h.1, h.2⟩

/-- Interning a cell onto a walked tail. -/
theorem intern_cell {σ σ1 : Store} (hI1 : Inv sem σ1) (hE : Extends σ σ1) {fx r : Id}
    (hfx : fx < σ.size) (hr : r < σ1.size) {l : Id} {t : Term}
    (ht : Term.Apply (σ.decode fx) (σ1.decode r) = t) :
    Ok (do let c ← intern (.Apply fx r); pure (some c) : K (Option Id)) σ1 (OPost sem σ l t) := by
  apply Ok.bind
  apply Ok.mono (intern_sim hI1 (n := .Apply fx r)
    (by simp [Node.children, Nat.lt_of_lt_of_le hfx hE.size_le, hr]))
  intro c σ2 ⟨hI2, hE2, hc, hd⟩
  refine Ok.pure ⟨hI2, hE.trans hE2, hc, ?_⟩
  rw [hd]; simp only [Node.toTerm]; rw [decode_extends hE fx hfx]; exact ht

theorem OPost.getD {σ σ' : Store} {l : Id} {t : Term} {r? : Option Id} (hl : l < σ.size)
    (h : OPost sem σ l t r? σ') :
    Inv sem σ' ∧ Extends σ σ' ∧ r?.getD l < σ'.size ∧ σ'.decode (r?.getD l) = t := by
  have := h.sim hl
  cases r? <;> exact ⟨this.inv, this.ext, this.valid, this.dec⟩

/-- A valid id other than 0 is not `Stuck`. -/
theorem ns {σ : Store} (hI : Inv sem σ) {x : Id} (hx : x < σ.size) (h0 : x ≠ 0) :
    σ.decode x = .Stuck → False := fun e => h0 ((dec_stuck_iff hI hx).mp e)

/-! ## `__eo_list_erase_rec` -/
theorem eraseR_spec {z : Id} :
    ∀ (n : Nat) {σ : Store} {l : Id}, Inv sem σ → l < σ.size → z < σ.size → z ≠ 0 →
      Ok (eraseR z n l) σ (OPost sem σ l (__eo_list_erase_rec (σ.decode l) (σ.decode z)))
  | 0, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, hI, hl, hz, hz0 => by
    have hZ : σ.decode z = .Stuck → False := fun h => hz0 ((dec_stuck_iff hI hz).mp h)
    unfold eraseR
    apply Ok.withStore'
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, hf, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_erase_rec.eq_3 _ _ _ _ hZ]
        by_cases hx0 : x = 0
        · simp only [hx0, ↓reduceIte]
          subst hx0
          rw [decode_zero hI, __eo_eq.eq_1, ite_stuck']
          exact Ok.pure (OPost.some_zero hI)
        · simp only [hx0, ↓reduceIte]
          rw [eo_eq_ids hI hx hz hx0 hz0]
          by_cases hxz : x = z
          · simp only [hxz, ↓reduceIte, decide_true, ite_true']
            exact Ok.pure ⟨hI, Extends.refl σ, hy, rfl⟩
          · simp only [hxz, ↓reduceIte, decide_false, ite_false']
            apply Ok.bind
            apply Ok.mono (eraseR_spec n hI hy hz hz0)
            intro r? σ1 ⟨hI1, hE1, hr⟩
            have hFX : Term.Apply (σ.decode f) (σ.decode x) ≠ .Stuck := by simp
            cases r? with
            | none =>
              obtain ⟨hd, hy0⟩ := hr
              refine Ok.pure ⟨hI1, hE1, ?_, ne_zero_of_app hI hv⟩
              rw [← hd, __eo_mk_apply.eq_3 _ _ (fun h => hFX h)
                (fun h => hy0 ((dec_stuck_iff hI hy).mp h))]
              exact (cell_dec hI hv hfx)
            | some r =>
              obtain ⟨hrv, hrd⟩ := hr
              simp only
              by_cases hr0 : r = 0
              · simp only [hr0, ↓reduceIte]
                subst hr0
                rw [decode_zero hI1] at hrd
                rw [← hrd, __eo_mk_apply.eq_2 _ (fun h => hFX h)]
                exact Ok.pure ⟨hI1, hE1, size_pos hI1, decode_zero hI1⟩
              · simp only [hr0, ↓reduceIte]
                refine intern_cell hI1 hE1 hfxv hrv ?_
                rw [decode_of_view hI hfx, hrd]
                simp only [Node.toTerm]
                rw [__eo_mk_apply.eq_3 _ _ (fun h => hFX h) (fun h => hr0 ((dec_stuck_iff hI1 hrv).mp
                  (hrd.trans h)))]
      · rename_i hfx
        have hl0 := ne_zero_of_app hI hv
        simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_erase_rec.eq_4 _ _ (fun h => hl0 ((dec_stuck_iff hI hl).mp h))
          (not_cell_of_head hI hv fun f x h => hfx f x h) hZ]
    · rename_i hv
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte]
        subst hl0
        rw [decode_zero hI, __eo_list_erase_rec.eq_1]
        exact Ok.pure (OPost.some_zero hI)
      · simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_erase_rec.eq_4 _ _ (fun h => hl0 ((dec_stuck_iff hI hl).mp h))
          (not_cell_of_view hI fun fx y h => hv fx y h) hZ]

theorem erase_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l z : Id} (hl : l < σ.size)
    (hz : z < σ.size) :
    Sim sem σ (erase n l z) (__eo_list_erase_rec (σ.decode l) (σ.decode z)) := by
  unfold erase
  by_cases h : l = 0 ∨ z = 0
  · simp only [h, ↓reduceIte]
    refine Ok.pure ⟨hI, Extends.refl σ, size_pos hI, ?_⟩
    rw [decode_zero hI]
    by_cases hl0 : l = 0
    · subst hl0; rw [decode_zero hI, __eo_list_erase_rec.eq_1]
    · have hz0 : z = 0 := h.resolve_left hl0
      subst hz0
      rw [decode_zero hI, __eo_list_erase_rec.eq_2 _ (fun e => hl0 ((dec_stuck_iff hI hl).mp e))]
  · simp only [h, ↓reduceIte]
    have hz0 : z ≠ 0 := fun e => h (.inr e)
    apply Ok.bind
    apply Ok.mono (eraseR_spec n hI hl hz hz0)
    intro r? σ1 hp
    have := hp.sim hl
    cases r? <;> exact Ok.pure this

/-! ## `__eo_list_erase_all_rec` -/
theorem eraseAllR_spec {z : Id} :
    ∀ (n : Nat) {σ : Store} {l : Id}, Inv sem σ → l < σ.size → z < σ.size → z ≠ 0 →
      Ok (eraseAllR z n l) σ (OPost sem σ l (__eo_list_erase_all_rec (σ.decode l) (σ.decode z)))
  | 0, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, hI, hl, hz, hz0 => by
    have hZ := ns hI hz hz0
    unfold eraseAllR
    apply Ok.withStore'
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, hf, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_erase_all_rec.eq_3 _ _ _ _ hZ]
        by_cases hfx0 : f = 0 ∨ x = 0
        · simp only [hfx0, ↓reduceIte]
          by_cases hf0 : f = 0
          · subst hf0; rw [decode_zero hI, __eo_prepend_if.eq_1]
            exact Ok.pure (OPost.some_zero hI)
          · have hx0 : x = 0 := hfx0.resolve_left hf0
            subst hx0; rw [decode_zero hI, __eo_prepend_if.eq_2 _ _ _ (ns hI hf hf0)]
            exact Ok.pure (OPost.some_zero hI)
        · simp only [hfx0, ↓reduceIte]
          have hf0 : f ≠ 0 := fun e => hfx0 (.inl e)
          have hx0 : x ≠ 0 := fun e => hfx0 (.inr e)
          apply Ok.bind
          apply Ok.mono (eraseAllR_spec n hI hy hz hz0)
          intro r? σ1 hp
          obtain ⟨hI1, hE1, hresv, hresd⟩ := hp.getD hy
          rw [eo_eq_ids hI hz hx hz0 hx0, __eo_not.eq_1]
          have hF := ns hI hf hf0
          have hX := ns hI hx hx0
          by_cases hres0 : r?.getD y = 0
          · simp only [hres0, ↓reduceIte]
            rw [hres0, decode_zero hI1] at hresd
            rw [← hresd, __eo_prepend_if.eq_3 _ _ _ hF hX]
            exact Ok.pure ⟨hI1, hE1, size_pos hI1, decode_zero hI1⟩
          · simp only [hres0, ↓reduceIte]
            have hR : σ1.decode (r?.getD y) = .Stuck → False := ns hI1 hresv hres0
            by_cases hxz : x = z
            · subst hxz
              simp only [↓reduceIte, decide_true, native_not, Bool.not_true]
              rw [← hresd, __eo_prepend_if.eq_5 _ _ _ hF hX hR]
              exact Ok.pure ⟨hI1, hE1, hresv, rfl⟩
            · have hzx : ¬ z = x := fun e => hxz e.symm
              simp only [hxz, ↓reduceIte, hzx, decide_false, native_not, Bool.not_false]
              rw [← hresd, __eo_prepend_if.eq_4 _ _ _ hF hX hR]
              cases r? with
              | none =>
                obtain ⟨hd, _⟩ := hp.2.2
                refine Ok.pure ⟨hI1, hE1, ?_, ne_zero_of_app hI hv⟩
                simp only [Option.getD_none] at hresd ⊢
                rw [cell_dec hI hv hfx, decode_extends hE1 y hy]
              | some r =>
                simp only [Option.getD_some] at hresv ⊢
                refine intern_cell hI1 hE1 hfxv hresv ?_
                rw [decode_of_view hI hfx]; rfl
      · rename_i hfx
        have hl0 := ne_zero_of_app hI hv
        simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_erase_all_rec.eq_4 _ _ (ns hI hl hl0)
          (not_cell_of_head hI hv fun f x h => hfx f x h) hZ]
    · rename_i hv
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte]
        subst hl0
        rw [decode_zero hI, __eo_list_erase_all_rec.eq_1]
        exact Ok.pure (OPost.some_zero hI)
      · simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_erase_all_rec.eq_4 _ _ (ns hI hl hl0)
          (not_cell_of_view hI fun fx y h => hv fx y h) hZ]

theorem eraseAll_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l z : Id} (hl : l < σ.size)
    (hz : z < σ.size) :
    Sim sem σ (eraseAll n l z) (__eo_list_erase_all_rec (σ.decode l) (σ.decode z)) := by
  unfold eraseAll
  by_cases h : l = 0 ∨ z = 0
  · simp only [h, ↓reduceIte]
    refine Ok.pure ⟨hI, Extends.refl σ, size_pos hI, ?_⟩
    rw [decode_zero hI]
    by_cases hl0 : l = 0
    · subst hl0; rw [decode_zero hI, __eo_list_erase_all_rec.eq_1]
    · have hz0 : z = 0 := h.resolve_left hl0
      subst hz0
      rw [decode_zero hI, __eo_list_erase_all_rec.eq_2 _ (ns hI hl hl0)]
  · simp only [h, ↓reduceIte]
    have hz0 : z ≠ 0 := fun e => h (.inr e)
    apply Ok.bind
    apply Ok.mono (eraseAllR_spec n hI hl hz hz0)
    intro r? σ1 hp
    have := hp.sim hl
    cases r? <;> exact Ok.pure this

/-! ## `__eo_list_setof_rec` -/
theorem setofR_spec :
    ∀ (n : Nat) {σ : Store} {l : Id}, Inv sem σ → l < σ.size →
      Ok (setofR n l) σ (OPost sem σ l (__eo_list_setof_rec (σ.decode l)))
  | 0, _, _, _, _ => Ok.throw
  | n + 1, σ, l, hI, hl => by
    unfold setofR
    apply Ok.withStore'
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, hf, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_setof_rec.eq_2]
        have hFX : Term.Apply (σ.decode f) (σ.decode x) = .Stuck → False := by simp
        apply Ok.bind
        apply Ok.mono (setofR_spec n hI hy)
        intro s? σ1 hp
        obtain ⟨hI1, hE1, hsv, hsd⟩ := hp.getD hy
        apply Ok.bind
        apply Ok.mono (eraseAll_sim (n := n) hI1 hsv (Nat.lt_of_lt_of_le hx hE1.size_le))
        intro e σ2 ⟨hI2, hE2, hev, hed⟩
        rw [hsd, decode_extends hE1 x hx] at hed
        have hE12 := hE1.trans hE2
        by_cases he0 : e = 0
        · simp only [he0, ↓reduceIte]
          rw [he0, decode_zero hI2] at hed
          rw [← hed, __eo_mk_apply.eq_2 _ hFX]
          exact Ok.pure ⟨hI2, hE12, size_pos hI2, decode_zero hI2⟩
        · simp only [he0, ↓reduceIte]
          have hEs := ns hI2 hev he0
          rw [← hed, __eo_mk_apply.eq_3 _ _ hFX hEs]
          by_cases hey : e = y
          · simp only [hey, ↓reduceIte]
            subst hey
            refine Ok.pure ⟨hI2, hE12, ?_, ne_zero_of_app hI hv⟩
            rw [cell_dec hI hv hfx, decode_extends hE12 e hy]
          · simp only [hey, ↓reduceIte]
            refine intern_cell hI2 hE12 hfxv hev ?_
            rw [decode_of_view hI hfx]; rfl
      · rename_i hfx
        have hl0 := ne_zero_of_app hI hv
        simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_setof_rec.eq_3 _ (ns hI hl hl0) (not_cell_of_head hI hv fun f x h => hfx f x h)]
    · rename_i hv
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte]
        subst hl0
        rw [decode_zero hI, __eo_list_setof_rec.eq_1]
        exact Ok.pure (OPost.some_zero hI)
      · simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_setof_rec.eq_3 _ (ns hI hl hl0) (not_cell_of_view hI fun fx y h => hv fx y h)]

theorem setofRec_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l : Id} (hl : l < σ.size) :
    Sim sem σ (setof.setofRec n l) (__eo_list_setof_rec (σ.decode l)) := by
  unfold setof.setofRec
  apply Ok.bind
  apply Ok.mono (setofR_spec n hI hl)
  intro r? σ1 hp
  have := hp.sim hl
  cases r? <;> exact Ok.pure this

/-! ## `__eo_list_diff_rec` -/
theorem diffR_spec :
    ∀ (n : Nat) {σ : Store} {l b : Id}, Inv sem σ → l < σ.size → b < σ.size →
      Ok (diffR n l b) σ (OPost sem σ l (__eo_list_diff_rec (σ.decode l) (σ.decode b)))
  | 0, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, b, hI, hl, hb => by
    unfold diffR
    apply Ok.withStore'
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte]
      subst hb0
      rw [decode_zero hI]
      by_cases hl0 : l = 0
      · subst hl0; rw [decode_zero hI, __eo_list_diff_rec.eq_1]
        exact Ok.pure (OPost.some_zero hI)
      · rw [__eo_list_diff_rec.eq_2 _ (ns hI hl hl0)]
        exact Ok.pure (OPost.some_zero hI)
    simp only [hb0, ↓reduceIte]
    have hB := ns hI hb hb0
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, hf, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_diff_rec.eq_3 _ _ _ _ hB]
        by_cases hfx0 : f = 0 ∨ x = 0
        · simp only [hfx0, ↓reduceIte]
          by_cases hf0 : f = 0
          · subst hf0; rw [decode_zero hI, __eo_prepend_if.eq_1]
            exact Ok.pure (OPost.some_zero hI)
          · have hx0 : x = 0 := hfx0.resolve_left hf0
            subst hx0; rw [decode_zero hI, __eo_prepend_if.eq_2 _ _ _ (ns hI hf hf0)]
            exact Ok.pure (OPost.some_zero hI)
        · simp only [hfx0, ↓reduceIte]
          have hf0 : f ≠ 0 := fun e => hfx0 (.inl e)
          have hx0 : x ≠ 0 := fun e => hfx0 (.inr e)
          have hF := ns hI hf hf0
          have hX := ns hI hx hx0
          apply Ok.bind
          apply Ok.mono (erase_sim (n := n) hI hb hx)
          intro v σ1 ⟨hI1, hE1, hvv, hvd⟩
          rw [← hvd]
          by_cases hv0 : v = 0
          · simp only [hv0, ↓reduceIte]
            subst hv0
            rw [decode_zero hI1, __eo_eq.eq_1]
            have : __eo_list_diff_rec (σ.decode y) .Stuck = .Stuck := by
              by_cases hy0 : y = 0
              · subst hy0; rw [decode_zero hI, __eo_list_diff_rec.eq_1]
              · rw [__eo_list_diff_rec.eq_2 _ (ns hI hy hy0)]
            rw [this, __eo_prepend_if.eq_3 _ _ _ hF hX]
            exact Ok.pure ⟨hI1, hE1, size_pos hI1, decode_zero hI1⟩
          · simp only [hv0, ↓reduceIte]
            have hy1 := Nat.lt_of_lt_of_le hy hE1.size_le
            have hb1 := Nat.lt_of_lt_of_le hb hE1.size_le
            apply Ok.bind
            apply Ok.mono (diffR_spec n hI1 hy1 hvv)
            intro r? σ2 hp
            obtain ⟨hI2, hE2, hresv, hresd⟩ := hp.getD hy1
            rw [decode_extends hE1 y hy] at hresd
            have hE12 := hE1.trans hE2
            rw [← decode_extends hE1 b hb, eo_eq_ids hI1 hvv hb1 hv0 hb0]
            by_cases hres0 : r?.getD y = 0
            · simp only [hres0, ↓reduceIte]
              rw [hres0, decode_zero hI2] at hresd
              rw [← hresd, __eo_prepend_if.eq_3 _ _ _ hF hX]
              exact Ok.pure ⟨hI2, hE12, size_pos hI2, decode_zero hI2⟩
            · simp only [hres0, ↓reduceIte]
              have hR := ns hI2 hresv hres0
              by_cases hvb : v = b
              · simp only [hvb, ↓reduceIte, decide_true]
                rw [hvb] at hresd
                rw [← hresd, __eo_prepend_if.eq_4 _ _ _ hF hX hR]
                cases r? with
                | none =>
                  refine Ok.pure ⟨hI2, hE12, ?_, ne_zero_of_app hI hv⟩
                  simp only [Option.getD_none] at hresd ⊢
                  rw [cell_dec hI hv hfx, decode_extends hE12 y hy]
                | some r =>
                  simp only [Option.getD_some] at hresv ⊢
                  refine intern_cell hI2 hE12 hfxv hresv ?_
                  rw [decode_of_view hI hfx]; rfl
              · simp only [hvb, ↓reduceIte, decide_false]
                rw [← hresd, __eo_prepend_if.eq_5 _ _ _ hF hX hR]
                exact Ok.pure ⟨hI2, hE12, hresv, rfl⟩
      · rename_i hfx
        have hl0 := ne_zero_of_app hI hv
        simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_diff_rec.eq_4 _ _ (ns hI hl hl0)
          (not_cell_of_head hI hv fun f x h => hfx f x h) hB]
    · rename_i hv
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte]
        subst hl0
        rw [decode_zero hI, __eo_list_diff_rec.eq_1]
        exact Ok.pure (OPost.some_zero hI)
      · simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_diff_rec.eq_4 _ _ (ns hI hl hl0)
          (not_cell_of_view hI fun fx y h => hv fx y h) hB]

theorem diffRec_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l b : Id} (hl : l < σ.size)
    (hb : b < σ.size) :
    Sim sem σ (diff.diffRec n l b) (__eo_list_diff_rec (σ.decode l) (σ.decode b)) := by
  unfold diff.diffRec
  apply Ok.bind
  apply Ok.mono (diffR_spec n hI hl hb)
  intro r? σ1 hp
  have := hp.sim hl
  cases r? <;> exact Ok.pure this

/-! ## The linear versions -/
open Model in
/-- What `elemsOf` finds: the cells of a clean list and its end. -/
theorem elemsOf_spec {σ : Store} (hI : Inv sem σ) :
    ∀ (n : Nat) (l : Id) (acc xs : Array Id), l < σ.size → elemsOf σ n l acc = some xs →
      ∃ (cs : List (Id × Id)) (e : Id), xs.toList = acc.toList ++ cs.map Prod.snd ∧
        σ.decode l = mkL σ.decode cs (σ.decode e) ∧ IsEnd (σ.decode e) ∧
        (∀ p ∈ cs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0)
  | 0, _, _, _, _, h => by simp [elemsOf] at h
  | n + 1, l, acc, xs, hl, h => by
    unfold elemsOf at h
    have hend : l ≠ 0 → (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        (if l = 0 then none else some acc) = some xs →
        ∃ (cs : List (Id × Id)) (e : Id), xs.toList = acc.toList ++ cs.map Prod.snd ∧
          σ.decode l = mkL σ.decode cs (σ.decode e) ∧ IsEnd (σ.decode e) ∧
          (∀ p ∈ cs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) := by
      intro hl0 hnc h
      simp only [hl0, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], l, by simp, rfl, ⟨ns hI hl hl0, hnc⟩, by simp⟩
    split at h
    · rename_i fx y hv
      split at h
      · rename_i f x hfx
        split at h
        · simp at h
        · rename_i h0
          obtain ⟨_, hy, hf, hx⟩ := cell_valid hI hl hv hfx
          obtain ⟨cs, e, h1, h2, h3, h4⟩ := elemsOf_spec hI n y (acc.push x) xs hy h
          refine ⟨(f, x) :: cs, e, by simp [h1], ?_, h3, ?_⟩
          · rw [cell_dec hI hv hfx, h2]; rfl
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨hf, hx, fun e => h0 (.inl e), fun e => h0 (.inr e)⟩
            · exact h4 p hp
      · rename_i hfx
        by_cases hl0 : l = 0
        · simp [hl0] at h
        exact hend hl0 (not_cell_of_head hI hv fun f x h => hfx f x h) h
    · rename_i hv
      by_cases hl0 : l = 0
      · simp [hl0] at h
      exact hend hl0 (not_cell_of_view hI fun fx y h => hv fx y h) h

open Model in
theorem clean_of {σ : Store} (hI : Inv sem σ) {cs : List (Id × Id)}
    (h : ∀ p ∈ cs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) : Clean σ.decode cs :=
  fun p hp => have ⟨h1, h2, h3, h4⟩ := h p hp; ⟨ns hI h1 h3, ns hI h2 h4⟩

open Model in
theorem injAll_of {σ : Store} (hI : Inv sem σ) {cs : List (Id × Id)}
    (h : ∀ p ∈ cs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) : InjAll σ.decode cs :=
  fun p hp q hq e => decode_inj hI _ _ (h p hp).2.1 (h q hq).2.1 e

open Model in
theorem select_drop (keep : Array Bool) (i : Nat) (c : Id × Id) (cs : List (Id × Id)) :
    select (keep.toList.drop i) (c :: cs) =
      if keep[i]?.getD true then c :: select (keep.toList.drop (i + 1)) cs
      else select (keep.toList.drop (i + 1)) cs := by
  by_cases hi : i < keep.size
  · rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp [select, Array.getElem?_eq_getElem hi]
  · have h1 : keep.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    have h2 : keep.toList.drop (i + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
    rw [h1, h2, Array.getElem?_eq_none (by omega)]
    simp [select]

open Model in
theorem select_nil (bs : List Bool) : select bs [] = [] := by
  cases bs <;> rfl

open Model in
theorem keepR_spec (keep : Array Bool) :
    ∀ (n i : Nat) {σ : Store} {l : Id} (cs : List (Id × Id)) {E : Term}, Inv sem σ → l < σ.size →
      IsEnd E → σ.decode l = mkL σ.decode cs E →
      Ok (keepR keep n i l) σ (OPost sem σ l (mkL σ.decode (select (keep.toList.drop i) cs) E))
  | 0, _, _, _, _, _, _, _, _, _ => Ok.throw
  | n + 1, i, σ, l, cs, E, hI, hl, hE, hd => by
    unfold keepR
    apply Ok.withStore'
    -- not a cell: `cs` is empty, and the list is its end
    have atEnd : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Ok (pure none : K (Option Id)) σ
          (OPost sem σ l (mkL σ.decode (select (keep.toList.drop i) cs) E)) := by
      intro hnc
      cases cs with
      | cons c cs => exact absurd (by rw [hd]; rfl) (hnc _ _ (mkL σ.decode cs E))
      | nil =>
        rw [select_nil]
        have hd' : σ.decode l = E := hd
        have hl0 : l ≠ 0 := fun e => hE.1 (by rw [← hd', e, decode_zero hI])
        exact Ok.pure (OPost.none_of hI hd hl0)
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, _, _⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx] at hd
        cases cs with
        | nil => exact absurd hd.symm (fun h => hE.2 _ _ _ h)
        | cons c cs =>
          obtain ⟨f', x'⟩ := c
          simp only [mkL, Term.Apply.injEq] at hd
          obtain ⟨⟨hf', hx'⟩, hy'⟩ := hd
          rw [select_drop]
          apply Ok.bind
          apply Ok.mono (keepR_spec keep n (i + 1) cs hI hy hE hy')
          intro r? σ1 hp
          have hfxd : σ.decode fx = .Apply (σ.decode f') (σ.decode x') := by
            rw [decode_of_view hI hfx, ← hf', ← hx']; rfl
          by_cases hk : keep[i]?.getD true
          · simp only [hk, ↓reduceIte]
            cases r? with
            | none =>
              obtain ⟨hI1, hE1, hd1, _⟩ := hp
              refine Ok.pure ⟨hI1, hE1, ?_, ne_zero_of_app hI hv⟩
              rw [cell_dec hI hv hfx, hd1, hf', hx']; rfl
            | some r =>
              obtain ⟨hI1, hE1, hr, hrd⟩ := hp
              refine intern_cell hI1 hE1 hfxv hr ?_
              rw [hfxd, hrd]; rfl
          · simp only [hk, ↓reduceIte, Bool.false_eq_true]
            obtain ⟨hI1, hE1, hv1, hd1⟩ := hp.getD hy
            exact Ok.pure ⟨hI1, hE1, hv1, hd1⟩
      · rename_i hfx
        exact atEnd (not_cell_of_head hI hv fun f x h => hfx f x h)
    · rename_i hv
      exact atEnd (not_cell_of_view hI fun fx y h => hv fx y h)

theorem setof_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l : Id} (hl : l < σ.size) :
    Sim sem σ (setof n l) (__eo_list_setof_rec (σ.decode l)) := by
  unfold setof
  apply Ok.withStore'
  split
  · rename_i xs hxs
    split
    · exact setofRec_sim hI hl
    · obtain ⟨cs, e, hx, hd, hend, hv⟩ := elemsOf_spec hI n l #[] xs hl hxs
      apply Ok.bind
      apply Ok.mono (keepR_spec (setofKeep xs) n 0 cs hI hl hend hd)
      intro r? σ1 hp
      rw [List.drop_zero, Model.select_setof xs cs (by simpa using hx),
        ← Model.setof_mkL hend cs (clean_of hI hv) (injAll_of hI hv), ← hd] at hp
      have := hp.sim hl
      cases r? <;> exact Ok.pure this
  · exact setofRec_sim hI hl

/-- The keys of a fold of inserts of 0 are the elements, all counted 0. -/
theorem zeros_fold : ∀ (xs : List Id) (m : Std.HashMap Id Nat),
    (∀ x ∈ m, m.getD x 0 = 0) →
    (∀ x ∈ xs.foldl (fun m x => m.insert x 0) m, (xs.foldl (fun m x => m.insert x 0) m).getD x 0 = 0) ∧
      (∀ x, x ∈ xs ∨ x ∈ m → x ∈ xs.foldl (fun m x => m.insert x 0) m)
  | [], m, h => ⟨h, fun x hx => by simpa using hx⟩
  | y :: xs, m, h => by
    simp only [List.foldl_cons]
    have h' : ∀ x ∈ m.insert y 0, (m.insert y 0).getD x 0 = 0 := by
      intro x hx
      rw [Std.HashMap.getD_insert]
      split
      · rfl
      · exact h x (by rw [Std.HashMap.mem_insert] at hx; simp_all)
    obtain ⟨h1, h2⟩ := zeros_fold xs (m.insert y 0) h'
    refine ⟨h1, fun x hx => h2 x ?_⟩
    simp only [List.mem_cons] at hx
    rw [Std.HashMap.mem_insert]
    rcases hx with (rfl | hx) | hx
    · exact .inr (.inl (by simp))
    · exact .inl hx
    · exact .inr (.inr hx)

open Model in
/-- What `countIn` finds: the cells of a clean list, and each key of `m`
counted once more for each of its occurrences. -/
theorem countIn_spec {σ : Store} (hI : Inv sem σ) :
    ∀ (n : Nat) (b : Id) (m m' : Std.HashMap Id Nat), b < σ.size → countIn σ n b m = some m' →
      ∃ (qs : List (Id × Id)) (e : Id), σ.decode b = mkL σ.decode qs (σ.decode e) ∧
        IsEnd (σ.decode e) ∧ (∀ p ∈ qs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
        ∀ x ∈ m, x ∈ m' ∧ m'.getD x 0 = m.getD x 0 + cnt x qs
  | 0, _, _, _, _, h => by simp [countIn] at h
  | n + 1, b, m, m', hb, h => by
    unfold countIn at h
    have hend : b ≠ 0 → (∀ F X Y, σ.decode b = .Apply (.Apply F X) Y → False) →
        (if b = 0 then none else some m) = some m' →
        ∃ (qs : List (Id × Id)) (e : Id), σ.decode b = mkL σ.decode qs (σ.decode e) ∧
          IsEnd (σ.decode e) ∧ (∀ p ∈ qs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
          ∀ x ∈ m, x ∈ m' ∧ m'.getD x 0 = m.getD x 0 + cnt x qs := by
      intro hb0 hnc h
      simp only [hb0, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], b, rfl, ⟨ns hI hb hb0, hnc⟩, by simp, fun x hx => ⟨hx, by simp [cnt]⟩⟩
    split at h
    · rename_i fx y hv
      split at h
      · rename_i f x hfx
        split at h
        · simp at h
        · rename_i h0
          obtain ⟨_, hy, hf, hx⟩ := cell_valid hI hb hv hfx
          have hcell : ∀ (m1 : Std.HashMap Id Nat), countIn σ n y m1 = some m' →
              (∀ z ∈ m, z ∈ m1 ∧ m1.getD z 0 = m.getD z 0 + (if z = x then 1 else 0)) →
              ∃ (qs : List (Id × Id)) (e : Id), σ.decode b = mkL σ.decode qs (σ.decode e) ∧
                IsEnd (σ.decode e) ∧ (∀ p ∈ qs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0) ∧
                ∀ z ∈ m, z ∈ m' ∧ m'.getD z 0 = m.getD z 0 + cnt z qs := by
            intro m1 h1 hm1
            obtain ⟨qs, e, d1, d2, d3, d4⟩ := countIn_spec hI n y m1 m' hy h1
            refine ⟨(f, x) :: qs, e, ?_, d2, ?_, ?_⟩
            · rw [cell_dec hI hv hfx, d1]; rfl
            · intro p hp
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp
              · exact ⟨hf, hx, fun e => h0 (.inl e), fun e => h0 (.inr e)⟩
              · exact d3 p hp
            · intro z hz
              obtain ⟨hz1, hz2⟩ := hm1 z hz
              obtain ⟨hz3, hz4⟩ := d4 z hz1
              refine ⟨hz3, ?_⟩
              rw [hz4, hz2]
              simp only [cnt, List.map_cons, List.count_cons]
              by_cases hzx : z = x
              · subst hzx; simp; omega
              · have : (x == z) = false := by simp [Ne.symm hzx]
                simp [hzx, this]
          split at h
          · rename_i c hc
            refine hcell _ h fun z hz => ⟨Std.HashMap.mem_insert.mpr (.inr hz), ?_⟩
            rw [Std.HashMap.getD_insert]
            by_cases hzx : z = x
            · subst hzx
              simp [Std.HashMap.getD_eq_getD_getElem?, hc]
            · have : (x == z) = false := by simp [Ne.symm hzx]
              simp [this, hzx]
          · rename_i hc
            refine hcell _ h fun z hz => ⟨hz, ?_⟩
            by_cases hzx : z = x
            · subst hzx
              rw [Std.HashMap.mem_iff_isSome_getElem?, hc] at hz
              simp at hz
            · simp [hzx]
      · rename_i hfx
        by_cases hb0 : b = 0
        · simp [hb0] at h
        exact hend hb0 (not_cell_of_head hI hv fun f x h => hfx f x h) h
    · rename_i hv
      by_cases hb0 : b = 0
      · simp [hb0] at h
      exact hend hb0 (not_cell_of_view hI fun fx y h => hv fx y h) h

theorem diff_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l b : Id} (hl : l < σ.size)
    (hb : b < σ.size) :
    Sim sem σ (diff n l b) (__eo_list_diff_rec (σ.decode l) (σ.decode b)) := by
  unfold diff
  apply Ok.withStore'
  split
  · rename_i xs hxs
    split
    · exact diffRec_sim hI hl hb
    · split
      · exact diffRec_sim hI hl hb
      · rename_i counts hc
        obtain ⟨cs, e, hx, hd, hend, hv⟩ := elemsOf_spec hI n l #[] xs hl hxs
        obtain ⟨qs, e', hd', hend', hv', hcnt⟩ := countIn_spec hI n b _ counts hb hc
        have hx' : xs.toList = cs.map Prod.snd := by simpa using hx
        have hz := zeros_fold xs.toList ∅ (by simp)
        have hM : xs.foldl (fun (m : Std.HashMap Id Nat) x => m.insert x 0) ∅ =
            xs.toList.foldl (fun (m : Std.HashMap Id Nat) x => m.insert x 0) ∅ :=
          (Array.foldl_toList ..).symm
        rw [hM] at hcnt
        apply Ok.bind
        apply Ok.mono (keepR_spec (diffKeep xs counts) n 0 cs hI hl hend hd)
        intro r? σ1 hp
        have hm : ∀ x ∈ cs.map Prod.snd, counts.getD x 0 = Model.cnt x qs := by
          intro x hxm
          have hk := hz.2 x (.inl (by rw [hx']; exact hxm))
          obtain ⟨_, h2⟩ := hcnt x hk
          rw [h2, hz.1 x hk, Nat.zero_add]
        have hall : ∀ p ∈ cs ++ qs, p.1 < σ.size ∧ p.2 < σ.size ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 := by
          intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact hv p h
          · exact hv' p h
        rw [List.drop_zero, Model.select_diff xs cs qs counts hx' hm,
          ← Model.diff_mkL hend hend' cs qs (clean_of hI hv) (clean_of hI hv') (injAll_of hI hall),
          ← hd, ← hd'] at hp
        have := hp.sim hl
        cases r? <;> exact Ok.pure this
  · exact diffRec_sim hI hl hb

/-! ## `__eo_get_nil_rec` -/
theorem requires_self {F t : Term} (hF : F = .Stuck → False) : __eo_requires F F t = t := by
  simp only [__eo_requires, native_ite, native_teq, native_not, decide_true, ↓reduceIte]
  have : decide (F = .Stuck) = false := decide_eq_false hF
  simp [this]

theorem requires_ne {F G t : Term} (h : F = G → False) : __eo_requires F G t = .Stuck := by
  simp only [__eo_requires, native_ite, native_teq]
  have : decide (F = G) = false := decide_eq_false h
  simp [this]

theorem requires_true {X t : Term} :
    __eo_requires X (.Boolean true) t = if X = .Boolean true then t else .Stuck := by
  by_cases h : X = .Boolean true <;> simp [__eo_requires, native_ite, native_teq, native_not, h]

theorem getNilR_spec {isNil : Id → Id → K Id}
    (hNil : ∀ {σ : Store} {a b : Id}, Inv sem σ → a < σ.size → b < σ.size →
      Sim sem σ (isNil a b) (__eo_is_list_nil (σ.decode a) (σ.decode b))) {f : Id} :
    ∀ (n : Nat) {σ : Store} {l : Id}, Inv sem σ → l < σ.size → f < σ.size → f ≠ 0 →
      Sim sem σ (getNilR isNil f n l) (__eo_get_nil_rec (σ.decode f) (σ.decode l))
  | 0, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, hI, hl, hf, hf0 => by
    have hF := ns hI hf hf0
    unfold getNilR
    apply Ok.withStore'
    by_cases hl0 : l = 0
    · simp only [hl0, ↓reduceIte]
      subst hl0
      rw [decode_zero hI, __eo_get_nil_rec.eq_2 _ hF]
      exact Sim.pure hI (size_pos hI) (decode_zero hI)
    simp only [hl0, ↓reduceIte]
    have hL := ns hI hl hl0
    -- the end of the list
    have atNil : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Sim sem σ (do
          let b ← isNil f l
          Kairos.withStore fun σ => pure (if σ.view b = .Boolean true then l else 0))
          (__eo_get_nil_rec (σ.decode f) (σ.decode l)) := by
      intro hnc
      rw [__eo_get_nil_rec.eq_4 _ _ hF hL (fun g x y h => hnc g x y h), requires_true]
      apply Ok.bind
      apply Ok.mono (hNil hI hf hl)
      intro b σ1 ⟨hI1, hE1, hbv, hbd⟩
      apply Ok.withStore'
      rw [← hbd]
      by_cases hvb : σ1.view b = .Boolean true
      · have : σ1.decode b = .Boolean true := by rw [decode_of_view hI1 hvb]; rfl
        simp only [hvb, ↓reduceIte, this]
        exact Ok.pure ⟨hI1, hE1, Nat.lt_of_lt_of_le hl hE1.size_le, decode_extends hE1 l hl⟩
      · have : ¬ σ1.decode b = .Boolean true := fun e =>
          hvb (decode_leaf_inv hI1 (n := .Boolean true) rfl (d := fun _ => .Stuck) e)
        simp only [hvb, ↓reduceIte, this]
        exact Ok.pure ⟨hI1, hE1, size_pos hI1, decode_zero hI1⟩
    split
    · rename_i gx y hv
      split
      · rename_i g x hgx
        obtain ⟨_, hy, hg, _⟩ := cell_valid hI hl hv hgx
        rw [cell_dec hI hv hgx, __eo_get_nil_rec.eq_3 _ _ _ _ hF]
        by_cases hgf : g = f
        · simp only [hgf, ↓reduceIte]
          subst hgf
          rw [requires_self hF]
          exact getNilR_spec hNil n hI hy hg hf0
        · simp only [hgf, ↓reduceIte]
          rw [requires_ne (fun e => hgf ((dec_eq_iff hI hf hg).mp e).symm)]
          exact Sim.pure hI (size_pos hI) (decode_zero hI)
      · rename_i hgx
        exact atNil (not_cell_of_head hI hv fun g x h => hgx g x h)
    · rename_i hv
      exact atNil (not_cell_of_view hI fun gx y h => hv gx y h)

theorem getNil_sim {isNil : Id → Id → K Id} {n : Nat}
    (hNil : ∀ {σ : Store} {a b : Id}, Inv sem σ → a < σ.size → b < σ.size →
      Sim sem σ (isNil a b) (__eo_is_list_nil (σ.decode a) (σ.decode b)))
    {σ : Store} (hI : Inv sem σ) {f l : Id} (hf : f < σ.size) (hl : l < σ.size) :
    Sim sem σ (getNil isNil n f l) (__eo_get_nil_rec (σ.decode f) (σ.decode l)) := by
  unfold getNil
  by_cases hf0 : f = 0
  · simp only [hf0, ↓reduceIte]
    subst hf0
    rw [decode_zero hI, __eo_get_nil_rec.eq_1]
    exact Sim.pure hI (size_pos hI) (decode_zero hI)
  · simp only [hf0, ↓reduceIte]
    exact getNilR_spec hNil n hI hl hf hf0

/-! ## `__eo_is_list` -/
theorem bool_sim {σ : Store} (hI : Inv sem σ) {t : Term} (b : Bool) (h : t = .Boolean b) :
    Sim sem σ (pure (if b then 1 else 2)) t := by
  obtain ⟨_, _, hv, hb⟩ := bool_interned hI b
  exact Sim.pure hI hv (by rw [decode_of_view hI hb, h]; rfl)

theorem is_ok_stuck : __eo_is_ok .Stuck = .Boolean false := by
  simp [__eo_is_ok, native_teq, native_not]

theorem is_ok_of {t : Term} (h : t ≠ .Stuck) : __eo_is_ok t = .Boolean true := by
  simp [__eo_is_ok, native_teq, native_not, h]

/-- Recording a list keeps the invariant and the nodes. -/
theorem markList_spec {σ : Store} (hI : Inv sem σ) {f l : Id} (h : ListOk σ f l) :
    Ok (markList f l) σ (fun _ σ' => Inv sem σ' ∧ σ'.nodes = σ.nodes) := by
  obtain ⟨nodes, heads, next, cache, lists⟩ := σ
  unfold Ok markList
  refine ⟨⟨⟨hI.stuck0, hI.true1, hI.false2, hI.next_size, hI.linked, hI.uniq⟩, hI.wf, hI.cache, ?_⟩, rfl⟩
  intro l' f' hl'
  suffices hs : ListOk ⟨nodes, heads, next, cache, lists⟩ f' l' from hs
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hl'
  by_cases he : l = l'
  · subst he
    simp only [↓reduceIte] at hl'
    split at hl'
    · have : f = f' := by simp at hl'; omega
      subst this; exact h
    · simp at hl'; rw [← hl'.2]; exact h
  · simp only [he, ↓reduceIte] at hl'
    by_cases hs : l < lists.size
    · simp only [hs, ↓reduceIte] at hl'; exact hI.lists l' f' hl'
    · simp only [hs, ↓reduceIte, Array.getElem?_append] at hl'
      split at hl'
      · exact hI.lists l' f' hl'
      · rw [Array.getElem?_replicate] at hl'
        split at hl' <;> simp at hl'

theorem isListR_spec {isNil : Id → Id → K Id}
    (hNil : ∀ {σ : Store} {a b : Id}, Inv sem σ → a < σ.size → b < σ.size →
      Sim sem σ (isNil a b) (__eo_is_list_nil (σ.decode a) (σ.decode b))) {f : Id} :
    ∀ (n : Nat) {σ : Store} {l : Id}, Inv sem σ → l < σ.size → f < σ.size → f ≠ 0 →
      Sim sem σ (isListR isNil f n l) (__eo_is_ok (__eo_get_nil_rec (σ.decode f) (σ.decode l)))
  | 0, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, hI, hl, hf, hf0 => by
    have hF := ns hI hf hf0
    unfold isListR
    apply Ok.withStore'
    by_cases hm : σ.lists[l]?.getD 0 = f + 1
    · simp only [hm, ↓reduceIte]
      have hm' : σ.lists[l]? = some (f + 1) := by
        cases h : σ.lists[l]? <;> simp_all
      exact bool_sim hI true (hI.lists l f hm').2.2.2
    simp only [hm, ↓reduceIte]
    have atNil : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Sim sem σ (isListR.isNilB isNil f l)
          (__eo_is_ok (__eo_get_nil_rec (σ.decode f) (σ.decode l))) := by
      intro hnc
      unfold isListR.isNilB
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte]
        refine bool_sim hI false ?_
        rw [decode_zero hI, __eo_get_nil_rec.eq_2 _ hF, is_ok_stuck]
      simp only [hl0, ↓reduceIte]
      have hL := ns hI hl hl0
      rw [__eo_get_nil_rec.eq_4 _ _ hF hL (fun g x y h => hnc g x y h), requires_true]
      apply Ok.bind
      apply Ok.mono (hNil hI hf hl)
      intro b σ1 ⟨hI1, hE1, hbv, hbd⟩
      rw [← hbd]
      apply Ok.mono (P := Post sem σ1 _) (Q := Post sem σ _) ?_ (fun _ _ h => h.weaken hE1)
      by_cases hb1 : b = 1
      · have hv : σ1.view b = .Boolean true := (view_bool_iff (b := true) hI1).mpr hb1
        have : σ1.decode b = .Boolean true := by rw [decode_of_view hI1 hv]; rfl
        rw [ite_eq_left this, ite_eq_left hb1]
        exact bool_sim hI1 true (is_ok_of hL)
      · have : ¬ σ1.decode b = .Boolean true := fun e =>
          hb1 ((view_bool_iff (b := true) hI1).mp
            (decode_leaf_inv hI1 (n := .Boolean true) rfl (d := fun _ => .Stuck) e))
        rw [ite_eq_right this, ite_eq_right hb1]
        exact bool_sim hI1 false is_ok_stuck
    split
    · rename_i gx y hv
      split
      · rename_i g x hgx
        obtain ⟨_, hy, hg, _⟩ := cell_valid hI hl hv hgx
        have hrec : __eo_get_nil_rec (σ.decode f) (σ.decode l) =
            __eo_get_nil_rec (σ.decode f) (σ.decode y) ∨ g ≠ f := by
          by_cases hgf : g = f
          · left; subst hgf
            rw [cell_dec hI hv hgx, __eo_get_nil_rec.eq_3 _ _ _ _ hF, requires_self hF]
          · exact .inr hgf
        by_cases hgf : g = f
        · simp only [hgf, ↓reduceIte]
          have he := (hrec.resolve_right (fun h => h hgf))
          rw [he]
          apply Ok.bind
          apply Ok.mono (isListR_spec hNil n hI hy hf hf0)
          intro r σ1 hP
          by_cases hr1 : r = 1
          · simp only [hr1, ↓reduceIte]
            have hok : ListOk σ1 f l := by
              refine ⟨Nat.lt_of_lt_of_le hl hP.ext.size_le, Nat.lt_of_lt_of_le hf hP.ext.size_le,
                hf0, ?_⟩
              rw [decode_extends hP.ext f hf, decode_extends hP.ext l hl, he, ← hP.dec, hr1]
              have : σ1.view 1 = .Boolean true := (view_bool_iff (b := true) hP.inv).mpr rfl
              rw [decode_of_view hP.inv this]; rfl
            apply Ok.bind
            apply Ok.mono (markList_spec hP.inv hok)
            rintro _ σ2 ⟨hI2, hn2⟩
            have hE2 : Extends σ1 σ2 := ⟨by simp [Store.size, hn2], fun i _ => by rw [hn2]⟩
            refine ⟨hI2, hP.ext.trans hE2, ?_, ?_⟩
            · rw [← hr1]; exact Nat.lt_of_lt_of_le hP.valid hE2.size_le
            · rw [← hr1, decode_extends hE2 r hP.valid]; exact hP.dec
          · simp only [hr1, ↓reduceIte]
            exact hP
        · simp only [hgf, ↓reduceIte]
          rw [cell_dec hI hv hgx, __eo_get_nil_rec.eq_3 _ _ _ _ hF,
            requires_ne (fun e => hgf ((dec_eq_iff hI hf hg).mp e).symm)]
          exact bool_sim hI false is_ok_stuck
      · rename_i hgx
        exact atNil (not_cell_of_head hI hv fun g x h => hgx g x h)
    · rename_i hv
      exact atNil (not_cell_of_view hI fun gx y h => hv gx y h)

theorem isList_sim {isNil : Id → Id → K Id} {n : Nat}
    (hNil : ∀ {σ : Store} {a b : Id}, Inv sem σ → a < σ.size → b < σ.size →
      Sim sem σ (isNil a b) (__eo_is_list_nil (σ.decode a) (σ.decode b)))
    {σ : Store} (hI : Inv sem σ) {f l : Id} (hf : f < σ.size) (hl : l < σ.size) :
    Sim sem σ (isList isNil n f l) (__eo_is_list (σ.decode f) (σ.decode l)) := by
  unfold isList
  by_cases hf0 : f = 0
  · simp only [hf0, true_or, ↓reduceIte]
    rw [decode_zero hI, __eo_is_list.eq_1]
    exact Sim.pure hI (size_pos hI) (decode_zero hI)
  by_cases hl0 : l = 0
  · simp only [hl0, or_true, ↓reduceIte]
    rw [decode_zero hI, __eo_is_list.eq_2 _ (ns hI hf hf0)]
    exact Sim.pure hI (size_pos hI) (decode_zero hI)
  simp only [hf0, hl0, or_self, ↓reduceIte]
  rw [__eo_is_list.eq_3 _ _ (ns hI hf hf0) (ns hI hl hl0)]
  exact isListR_spec hNil n hI hl hf hf0

/-! ## `__eo_cmp` -/
theorem natCmp_refl (a : Nat) : natCmp a a = .eq := by simp [natCmp]
theorem intCmp_refl (a : Int) : intCmp a a = .eq := by simp [intCmp]
theorem boolCmp_refl (a : Bool) : boolCmp a a = .eq := by cases a <;> rfl
theorem ratCmp_refl (a : native_Rat) : ratCmp a a = .eq := by
  simp [ratCmp, intCmp_refl, natCmp_refl]
theorem stringCmp_refl : ∀ a : native_String, stringCmp a a = .eq
  | [] => rfl
  | c :: s => by simp [stringCmp, natCmp_refl, stringCmp_refl s]

mutual
theorem termCmp_refl : ∀ t : Term, termCmp t t = .eq := by
  intro t
  cases t <;> simp only [termCmp, natCmp_refl, intCmp_refl, boolCmp_refl, ratCmp_refl,
    stringCmp_refl, userOpCmp, userOp1Cmp, userOp2Cmp, userOp3Cmp, termCmp_refl,
    datatypeDeclCmp_refl]
theorem datatypeDeclCmp_refl : ∀ t : DatatypeDecl, datatypeDeclCmp t t = .eq := by
  intro t
  cases t <;> simp only [datatypeDeclCmp, natCmp_refl, stringCmp_refl, datatypeCmp_refl,
    datatypeDeclCmp_refl]
theorem datatypeCmp_refl : ∀ t : Datatype, datatypeCmp t t = .eq := by
  intro t
  cases t <;> simp only [datatypeCmp, natCmp_refl, datatypeConsCmp_refl, datatypeCmp_refl]
theorem datatypeConsCmp_refl : ∀ t : DatatypeCons, datatypeConsCmp t t = .eq := by
  intro t
  cases t <;> simp only [datatypeConsCmp, natCmp_refl, termCmp_refl, datatypeConsCmp_refl]
end

theorem termCmp_of_ctor {s t : Term} (h : s.ctorIdx ≠ t.ctorIdx) :
    termCmp s t = natCmp s.ctorIdx t.ctorIdx := by
  cases s <;> first | rfl | (cases t <;> first | rfl | exact absurd rfl h)

theorem ctorIdx_toTerm (d : Id → Term) (n : Node) : (n.toTerm d).ctorIdx = n.ctorIdx := by
  cases n <;> rfl

theorem child_lt {σ : Store} (hI : Inv sem σ) {a : Id} {n : Node} (hv : σ.view a = n)
    (hn : n ≠ .Stuck) {j : Id} (hj : j ∈ n.children) : j < a := by
  have ha : a < σ.size := Classical.byContradiction fun h => hn (hv ▸ view_out h)
  exact lt_of_child hI ha (hv ▸ hj)

theorem cmpId_decl {σ : Store} {a : Id}
    (ih : ∀ m, m < a → ∀ b, cmpId σ m b = termCmp (σ.decode m) (σ.decode b)) {dd dd' : KDecl}
    (hlt : ∀ j, j ∈ dd.ids → j < a) :
    KDecl.cmp (fun x y => if _h : x < a then cmpId σ x y else .eq) dd dd' =
      datatypeDeclCmp (KDecl.toDecl σ.decode dd) (KDecl.toDecl σ.decode dd') :=
  KDecl.cmp_spec fun i hi j => by simp only [hlt i hi, ↓reduceDIte, ih i (hlt i hi)]

theorem cmpId_spec {σ : Store} (hI : Inv sem σ) :
    ∀ a b : Id, cmpId σ a b = termCmp (σ.decode a) (σ.decode b) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    rw [cmpId]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, termCmp_refl]
    simp only [hab, ↓reduceIte]
    have hlt : ∀ j ∈ (σ.view a).children, j < a := fun j hj => by
      by_cases ha : a < σ.size
      · exact lt_of_child hI ha hj
      · rw [view_out ha] at hj; simp [Node.children] at hj
    rw [decode_view' hI a, decode_view' hI b]
    cases hva : σ.view a <;> cases hvb : σ.view b <;>
      (try simp only [hva, Node.children, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq] at hlt) <;>
      simp only [Node.toTerm, termCmp, hlt, and_self, ↓reduceDIte, ih] <;>
      (try simp only [cmpId_decl ih hlt]) <;>
      (try rfl)

theorem cmp_sim {σ : Store} (hI : Inv sem σ) {a b : Id} (ha : a < σ.size) (hb : b < σ.size) :
    Sim sem σ (cmp a b) (__eo_cmp (σ.decode a) (σ.decode b)) := by
  unfold cmp
  by_cases ha0 : a = 0
  · simp only [ha0, true_or, ↓reduceIte]
    rw [decode_zero hI, __eo_cmp.eq_1]
    exact Sim.pure hI (size_pos hI) (decode_zero hI)
  by_cases hb0 : b = 0
  · simp only [hb0, or_true, ↓reduceIte]
    rw [decode_zero hI, __eo_cmp.eq_2 _ (ns hI ha ha0)]
    exact Sim.pure hI (size_pos hI) (decode_zero hI)
  simp only [ha0, hb0, or_self, ↓reduceIte]
  rw [__eo_cmp.eq_3 _ _ (ns hI ha ha0) (ns hI hb hb0)]
  apply Ok.withStore'
  refine (intern_sim hI (n := .Boolean _) (by simp [Node.children])).congr ?_
  simp only [Node.toTerm, cmpId_spec hI, native_tcmp]
  cases termCmp (σ.decode a) (σ.decode b) <;> rfl

/-! ## `__eo_list_concat_rec` -/
theorem sim_zero {σ : Store} (hI : Inv sem σ) {t : Term} (h : t = .Stuck) :
    Sim sem σ (pure 0) t :=
  Sim.pure hI (size_pos hI) (by rw [decode_zero hI, h])

theorem intern_app {σ σ1 : Store} (hI1 : Inv sem σ1) (hE : Extends σ σ1) {fx r : Id}
    (hfx : fx < σ.size) (hr : r < σ1.size) {t : Term}
    (ht : Term.Apply (σ.decode fx) (σ1.decode r) = t) :
    Sim sem σ1 (intern (.Apply fx r)) t := by
  refine (intern_sim hI1 (n := .Apply fx r)
    (by simp [Node.children, Nat.lt_of_lt_of_le hfx hE.size_le, hr])).congr ?_
  simp only [Node.toTerm]; rw [decode_extends hE fx hfx]; exact ht

theorem cell_head {σ : Store} (hI : Inv sem σ) {fx f x : Id} (hfx : σ.view fx = .Apply f x) :
    σ.decode fx = .Apply (σ.decode f) (σ.decode x) := by
  rw [decode_of_view hI hfx]; rfl

theorem app_ns {f x : Term} : Term.Apply f x = .Stuck → False := fun h => by cases h

/-- The end of a list walk: `Stuck` if the list is, or `r`. -/
theorem end_sim {σ : Store} (hI : Inv sem σ) {l r : Id} {t : Term} (hr : r < σ.size)
    (h0 : l = 0 → t = .Stuck) (h1 : l ≠ 0 → σ.decode r = t) :
    Sim sem σ (pure (if l = 0 then 0 else r)) t := by
  by_cases hl : l = 0
  · simp only [hl, ↓reduceIte]; exact sim_zero hI (h0 hl)
  · simp only [hl, ↓reduceIte]; exact Sim.pure hI hr (h1 hl)

theorem concatR_spec {z : Id} :
    ∀ (n : Nat) {σ : Store} {l : Id}, Inv sem σ → l < σ.size → z < σ.size → z ≠ 0 →
      Sim sem σ (concatR z n l) (__eo_list_concat_rec (σ.decode l) (σ.decode z))
  | 0, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, hI, hl, hz, hz0 => by
    have hZ := ns hI hz hz0
    unfold concatR
    apply Ok.withStore'
    have fin : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Sim sem σ (pure (if l = 0 then 0 else z))
          (__eo_list_concat_rec (σ.decode l) (σ.decode z)) := fun hnc =>
      end_sim hI hz (fun h => by rw [h, decode_zero hI, __eo_list_concat_rec.eq_1]) fun h => by
        have hL := ns hI hl h
        symm; apply __eo_list_concat_rec.eq_4 <;> assumption
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, _, _⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_concat_rec.eq_3 _ _ _ _ hZ]
        apply Ok.bind
        apply Ok.mono (concatR_spec n hI hy hz hz0)
        intro r σ1 hp
        rw [← hp.dec]
        refine Ok.mono (P := Post sem σ1 _) ?_ (fun _ _ h => h.weaken hp.ext)
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          exact sim_zero hp.inv (by rw [decode_zero hp.inv, __eo_mk_apply.eq_2 _ app_ns])
        · simp only [hr0, ↓reduceIte]
          rw [__eo_mk_apply.eq_3 _ _ app_ns (ns hp.inv hp.valid hr0)]
          exact intern_app hp.inv hp.ext hfxv hp.valid (by rw [cell_head hI hfx])
      · rename_i hfx
        exact fin (not_cell_of_head hI hv fun f x h => hfx f x h)
    · rename_i hv
      exact fin (not_cell_of_view hI fun fx y h => hv fx y h)

theorem concat_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l z : Id} (hl : l < σ.size)
    (hz : z < σ.size) :
    Sim sem σ (concat n l z) (__eo_list_concat_rec (σ.decode l) (σ.decode z)) := by
  unfold concat
  by_cases hz0 : z = 0
  · simp only [hz0, ↓reduceIte]
    refine sim_zero hI ?_
    rw [decode_zero hI]
    by_cases hl0 : l = 0
    · rw [hl0, decode_zero hI, __eo_list_concat_rec.eq_1]
    · rw [__eo_list_concat_rec.eq_2 _ (ns hI hl hl0)]
  · simp only [hz0, ↓reduceIte]
    exact concatR_spec n hI hl hz hz0

/-! ## `__eo_list_rev_rec` -/
theorem revR_spec :
    ∀ (n : Nat) {σ : Store} {l acc : Id}, Inv sem σ → l < σ.size → acc < σ.size → acc ≠ 0 →
      Sim sem σ (revR n l acc) (__eo_list_rev_rec (σ.decode l) (σ.decode acc))
  | 0, _, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, acc, hI, hl, hz, hz0 => by
    have hZ := ns hI hz hz0
    unfold revR
    apply Ok.withStore'
    have fin : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Sim sem σ (pure (if l = 0 then 0 else acc))
          (__eo_list_rev_rec (σ.decode l) (σ.decode acc)) := fun hnc =>
      end_sim hI hz (fun h => by rw [h, decode_zero hI, __eo_list_rev_rec.eq_1]) fun h => by
        have hL := ns hI hl h
        symm; apply __eo_list_rev_rec.eq_4 <;> assumption
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, _, _⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_rev_rec.eq_3 _ _ _ _ hZ]
        apply Ok.bind
        apply Ok.mono (intern_app hI (Extends.refl σ) hfxv hz rfl)
        intro c σ1 hp
        refine Ok.mono (P := Post sem σ1 _) ?_ (fun _ _ h => h.weaken hp.ext)
        have hd := hp.dec
        rw [cell_head hI hfx] at hd
        rw [← hd, ← decode_extends hp.ext y hy]
        refine revR_spec n hp.inv (Nat.lt_of_lt_of_le hy hp.ext.size_le) hp.valid ?_
        intro h0
        rw [h0, decode_zero hp.inv] at hd; cases hd
      · rename_i hfx
        exact fin (not_cell_of_head hI hv fun f x h => hfx f x h)
    · rename_i hv
      exact fin (not_cell_of_view hI fun fx y h => hv fx y h)

theorem rev_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l z : Id} (hl : l < σ.size)
    (hz : z < σ.size) :
    Sim sem σ (rev n l z) (__eo_list_rev_rec (σ.decode l) (σ.decode z)) := by
  unfold rev
  by_cases hz0 : z = 0
  · simp only [hz0, ↓reduceIte]
    refine sim_zero hI ?_
    rw [decode_zero hI]
    by_cases hl0 : l = 0
    · rw [hl0, decode_zero hI, __eo_list_rev_rec.eq_1]
    · rw [__eo_list_rev_rec.eq_2 _ (ns hI hl hl0)]
  · simp only [hz0, ↓reduceIte]
    exact revR_spec n hI hl hz hz0

/-! ## `__eo_get_elements_rec` -/
theorem elementsR_spec {k e : Id} :
    ∀ (n : Nat) {σ : Store} {l : Id}, Inv sem σ → l < σ.size → k < σ.size → e < σ.size →
      σ.decode k = .__eo_List_cons → σ.decode e = .__eo_List_nil →
      Sim sem σ (elementsR k e n l) (__eo_get_elements_rec (σ.decode l))
  | 0, _, _, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, hI, hl, hk, he, dk, de => by
    unfold elementsR
    apply Ok.withStore'
    have fin : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Sim sem σ (pure (if l = 0 then 0 else e))
          (__eo_get_elements_rec (σ.decode l)) := fun hnc =>
      end_sim hI he (fun h => by rw [h, decode_zero hI, __eo_get_elements_rec.eq_1]) fun h => by
        have hL := ns hI hl h
        rw [de]; symm; apply __eo_get_elements_rec.eq_3 <;> assumption
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨_, hy, _, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_get_elements_rec.eq_2]
        apply Ok.bind
        apply Ok.mono (elementsR_spec n hI hy hk he dk de)
        intro r σ1 hp
        rw [← hp.dec]
        refine Ok.mono (P := Post sem σ1 _) ?_ (fun _ _ h => h.weaken hp.ext)
        by_cases hr0 : r = 0
        · simp only [hr0, ↓reduceIte]
          exact sim_zero hp.inv (by rw [decode_zero hp.inv, __eo_mk_apply.eq_2 _ app_ns])
        · simp only [hr0, ↓reduceIte]
          rw [__eo_mk_apply.eq_3 _ _ app_ns (ns hp.inv hp.valid hr0)]
          apply Ok.bind
          apply Ok.mono (intern_app hp.inv hp.ext hk (Nat.lt_of_lt_of_le hx hp.ext.size_le) rfl)
          intro c σ2 hq
          refine Ok.mono (P := Post sem σ2 _) ?_ (fun _ _ h => h.weaken hq.ext)
          refine intern_app hq.inv (Extends.refl σ2) hq.valid
            (Nat.lt_of_lt_of_le hp.valid hq.ext.size_le) ?_
          rw [hq.dec, decode_extends hq.ext r hp.valid, dk, decode_extends hp.ext x hx]
      · rename_i hfx
        exact fin (not_cell_of_head hI hv fun f x h => hfx f x h)
    · rename_i hv
      exact fin (not_cell_of_view hI fun fx y h => hv fx y h)

theorem elements_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l : Id} (hl : l < σ.size) :
    Sim sem σ (elements n l) (__eo_get_elements_rec (σ.decode l)) := by
  unfold elements
  apply Ok.bind
  apply Ok.mono (intern_sim hI (n := .__eo_List_cons) (by simp [Node.children]))
  intro k σ1 hp
  apply Ok.bind
  apply Ok.mono (intern_sim hp.inv (n := .__eo_List_nil) (by simp [Node.children]))
  intro e σ2 hq
  have hE := hp.ext.trans hq.ext
  refine Ok.mono (P := Post sem σ2 _) ?_ (fun _ _ h => h.weaken hE)
  rw [← decode_extends hE l hl]
  refine elementsR_spec n hq.inv (Nat.lt_of_lt_of_le hl hE.size_le)
    (Nat.lt_of_lt_of_le hp.valid hq.ext.size_le) hq.valid ?_ hq.dec
  rw [decode_extends hq.ext k hp.valid]; exact hp.dec

/-! ## `__eo_list_len_rec` -/
theorem lenR_spec :
    ∀ (n : Nat) {σ : Store} {l : Id} {i : Nat}, Inv sem σ → l < σ.size →
      Ok (lenR n l i) σ (fun r? σ' => σ' = σ ∧ match r? with
        | none => __eo_list_len_rec (σ.decode l) = .Stuck
        | some k => __eo_list_len_rec (σ.decode l) = .Numeral ((k : Int) - (i : Int)))
  | 0, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, i, hI, hl => by
    unfold lenR
    apply Ok.withStore'
    have fin : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Ok (pure (if l = 0 then none else some i) : K (Option Nat)) σ (fun r? σ' => σ' = σ ∧ match r? with
        | none => __eo_list_len_rec (σ.decode l) = .Stuck
        | some k => __eo_list_len_rec (σ.decode l) = .Numeral ((k : Int) - (i : Int))) := fun hnc => by
      refine Ok.pure ⟨rfl, ?_⟩
      by_cases h : l = 0
      · simp only [h, ↓reduceIte]
        rw [decode_zero hI, __eo_list_len_rec.eq_1]
      · simp only [h, ↓reduceIte]
        have hL := ns hI hl h
        rw [Int.sub_self]
        apply __eo_list_len_rec.eq_3 <;> assumption
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨_, hy, _, _⟩ := cell_valid hI hl hv hfx
        apply Ok.mono (lenR_spec n (i := i + 1) hI hy)
        rintro r? σ' ⟨rfl, h⟩
        refine ⟨rfl, ?_⟩
        rw [cell_dec hI hv hfx, __eo_list_len_rec.eq_2]
        cases r? with
        | none => simp only at h ⊢; rw [h]; rfl
        | some k =>
          simp only at h ⊢
          rw [h, __eo_add.eq_1]
          have e : (1 : Int) + ((k : Int) - ((i + 1 : Nat) : Int)) = (k : Int) - (i : Int) := by omega
          exact congrArg Term.Numeral e
      · rename_i hfx
        exact fin (not_cell_of_head hI hv fun f x h => hfx f x h)
    · rename_i hv
      exact fin (not_cell_of_view hI fun fx y h => hv fx y h)

theorem intern_num {σ : Store} (hI : Inv sem σ) {i : Int} {t : Term} (h : t = .Numeral i) :
    Sim sem σ (intern (.Numeral i)) t :=
  (intern_sim hI (n := .Numeral i) (by simp [Node.children])).congr (by rw [h]; rfl)

theorem len_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l : Id} (hl : l < σ.size) :
    Sim sem σ (len n l) (__eo_list_len_rec (σ.decode l)) := by
  unfold len
  apply Ok.bind
  apply Ok.mono (lenR_spec n (i := 0) hI hl)
  rintro r? σ' ⟨rfl, h⟩
  cases r? with
  | none => exact sim_zero hI h
  | some k => exact intern_num hI (by simpa using h)

/-! ## `__eo_list_nth_rec` -/
theorem nthR_spec :
    ∀ (n : Nat) {σ : Store} {l : Id} {i : Int}, Inv sem σ → l < σ.size →
      Sim sem σ (nthR n l i) (__eo_list_nth_rec (σ.decode l) (.Numeral i))
  | 0, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, i, hI, hl => by
    unfold nthR
    apply Ok.withStore'
    have hN : Term.Numeral i = .Stuck → False := fun h => by cases h
    have fin : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Sim sem σ (pure 0) (__eo_list_nth_rec (σ.decode l) (.Numeral i)) := fun hnc =>
      sim_zero hI (by
        apply __eo_list_nth_rec.eq_4 <;>
          first | assumption | (intros; first | exact hnc _ _ _ (by assumption) | contradiction))
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨_, hy, _, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx]
        by_cases hi : i = 0
        · simp only [hi, ↓reduceIte]
          rw [__eo_list_nth_rec.eq_2]
          exact Sim.pure hI hx rfl
        · simp only [hi, ↓reduceIte]
          rw [__eo_list_nth_rec.eq_3 _ _ _ _ hN (fun h => by cases h; exact hi rfl),
            __eo_add.eq_1]
          exact nthR_spec n hI hy
      · rename_i hfx
        exact fin (not_cell_of_head hI hv fun f x h => hfx f x h)
    · rename_i hv
      exact fin (not_cell_of_view hI fun fx y h => hv fx y h)

theorem toTerm_ne_numeral {n : Node} (h : ∀ j, n = .Numeral j → False) (d : Id → Term)
    (j : Int) : n.toTerm d = .Numeral j → False := by
  cases n <;> simp_all [Node.toTerm]

theorem dec_ne_numeral {σ : Store} (hI : Inv sem σ) {i : Id}
    (h : ∀ j, σ.view i = .Numeral j → False) (j : Int) : σ.decode i = .Numeral j → False := by
  rw [decode_view' hI i]; exact toTerm_ne_numeral h _ j

theorem add_nonnum {I : Term} (h : ∀ j, I = .Numeral j → False) (k : Int) :
    __eo_add I (.Numeral k) = .Stuck := by
  cases I <;> simp_all [__eo_add]

theorem nth_rec_nonnum (L : Term) {I : Term} (h : ∀ j, I = .Numeral j → False) :
    __eo_list_nth_rec L I = .Stuck := by
  by_cases hs : I = .Stuck
  · subst hs; rw [__eo_list_nth_rec.eq_1]
  by_cases hc : ∃ F X Y, L = .Apply (.Apply F X) Y
  · obtain ⟨F, X, Y, rfl⟩ := hc
    rw [__eo_list_nth_rec.eq_3 _ _ _ _ hs (fun e => h 0 e), add_nonnum h,
      __eo_list_nth_rec.eq_1]
  · apply __eo_list_nth_rec.eq_4 <;>
      first | assumption | (intros; first | exact hc ⟨_, _, _, by assumption⟩ | contradiction)

theorem nth_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l i : Id} (hl : l < σ.size) :
    Sim sem σ (nth n l i) (__eo_list_nth_rec (σ.decode l) (σ.decode i)) := by
  unfold nth
  apply Ok.withStore'
  split
  · rename_i j hj
    rw [decode_of_view hI hj]
    exact nthR_spec n hI hl
  · rename_i hj
    exact sim_zero hI (nth_rec_nonnum _ (dec_ne_numeral hI hj))

/-! ## `__eo_list_find_rec` -/
theorem findR_spec {z : Id} :
    ∀ (n : Nat) {σ : Store} {l : Id} {i : Int}, Inv sem σ → l < σ.size → z < σ.size → z ≠ 0 →
      Ok (findR z n l i) σ (fun r? σ' => σ' = σ ∧ match r? with
        | none => __eo_list_find_rec (σ.decode l) (σ.decode z) (.Numeral i) = .Stuck
        | some k => __eo_list_find_rec (σ.decode l) (σ.decode z) (.Numeral i) = .Numeral k)
  | 0, _, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, i, hI, hl, hz, hz0 => by
    have hZ := ns hI hz hz0
    have hN : Term.Numeral i = .Stuck → False := fun h => by cases h
    unfold findR
    apply Ok.withStore'
    have fin : (∀ F X Y, σ.decode l = .Apply (.Apply F X) Y → False) →
        Ok (pure (if l = 0 then none else some (-1)) : K (Option Int)) σ (fun r? σ' => σ' = σ ∧ match r? with
        | none => __eo_list_find_rec (σ.decode l) (σ.decode z) (.Numeral i) = .Stuck
        | some k => __eo_list_find_rec (σ.decode l) (σ.decode z) (.Numeral i) = .Numeral k) := fun hnc => by
      refine Ok.pure ⟨rfl, ?_⟩
      by_cases h : l = 0
      · simp only [h, ↓reduceIte]
        rw [decode_zero hI, __eo_list_find_rec.eq_1]
      · simp only [h, ↓reduceIte]
        have hL := ns hI hl h
        apply __eo_list_find_rec.eq_5 <;> assumption
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨_, hy, _, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_find_rec.eq_4 _ _ _ _ _ hZ hN]
        by_cases hx0 : x = 0
        · simp only [hx0, ↓reduceIte]
          refine Ok.pure ⟨rfl, ?_⟩
          simp only
          rw [decode_zero hI, __eo_eq.eq_1, ite_stuck']
        simp only [hx0, ↓reduceIte]
        rw [eo_eq_ids hI hx hz hx0 hz0]
        by_cases hxz : x = z
        · simp only [hxz, ↓reduceIte, decide_true, ite_true']
          exact Ok.pure ⟨rfl, rfl⟩
        · simp only [hxz, ↓reduceIte, decide_false, ite_false', __eo_add.eq_1]
          exact findR_spec n hI hy hz hz0
      · rename_i hfx
        exact fin (not_cell_of_head hI hv fun f x h => hfx f x h)
    · rename_i hv
      exact fin (not_cell_of_view hI fun fx y h => hv fx y h)

theorem find_rec_stuck {L Z I : Term} (h : L = .Stuck ∨ Z = .Stuck ∨ I = .Stuck) :
    __eo_list_find_rec L Z I = .Stuck := by
  by_cases hL : L = .Stuck
  · subst hL; rw [__eo_list_find_rec.eq_1]
  by_cases hZ : Z = .Stuck
  · subst hZ; rw [__eo_list_find_rec.eq_2 _ _ hL]
  have hI : I = .Stuck := by simp_all
  subst hI; rw [__eo_list_find_rec.eq_3 _ _ hL hZ]

theorem findOther_sim {σ : Store} (hI : Inv sem σ) {l z i : Id} (hl : l < σ.size)
    (hz : z < σ.size) (hnum : ∀ j, σ.decode i = .Numeral j → False) :
    Sim sem σ (findOther σ l z i)
      (__eo_list_find_rec (σ.decode l) (σ.decode z) (σ.decode i)) := by
  unfold findOther
  by_cases h0 : i = 0 ∨ l = 0 ∨ z = 0 ∨ ¬ i < σ.size
  · simp only [h0, ↓reduceIte]
    refine sim_zero hI (find_rec_stuck ?_)
    rcases h0 with h | h | h | h
    · exact .inr (.inr (by rw [h, decode_zero hI]))
    · exact .inl (by rw [h, decode_zero hI])
    · exact .inr (.inl (by rw [h, decode_zero hI]))
    · exact .inr (.inr (decode_out h))
  simp only [h0, ↓reduceIte]
  simp only [not_or, Decidable.not_not] at h0
  obtain ⟨hi0, hl0, hz0, hi⟩ := h0
  have hZ := ns hI hz hz0
  have hIs := ns hI hi hi0
  split
  · rename_i fx y hv
    split
    · rename_i f x hfx
      obtain ⟨_, hy, _, hx⟩ := cell_valid hI hl hv hfx
      rw [cell_dec hI hv hfx, __eo_list_find_rec.eq_4 _ _ _ _ _ hZ hIs]
      by_cases hxz : x = z
      · subst hxz
        simp only [↓reduceIte, eo_eq_ids hI hx hz hz0 hz0, decide_true, ite_true']
        exact Sim.pure hI hi rfl
      · simp only [hxz, ↓reduceIte]
        refine sim_zero hI ?_
        by_cases hx0 : x = 0
        · rw [hx0, decode_zero hI, __eo_eq.eq_1, ite_stuck']
        · rw [eo_eq_ids hI hx hz hx0 hz0]
          simp only [hxz, decide_false, ite_false', add_nonnum hnum]
          exact find_rec_stuck (.inr (.inr rfl))
    · rename_i hfx
      refine intern_num hI ?_
      apply __eo_list_find_rec.eq_5 <;> first | assumption | exact ns hI hl hl0 |
        exact not_cell_of_head hI hv fun f x h => hfx f x h
  · rename_i hv
    refine intern_num hI ?_
    apply __eo_list_find_rec.eq_5 <;> first | assumption | exact ns hI hl hl0 |
      exact not_cell_of_view hI fun fx y h => hv fx y h

theorem findIdx_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l z i : Id} (hl : l < σ.size)
    (hz : z < σ.size) :
    Sim sem σ (findIdx n l z i) (__eo_list_find_rec (σ.decode l) (σ.decode z) (σ.decode i)) := by
  unfold findIdx
  apply Ok.withStore'
  split
  · rename_i j hj
    rw [decode_of_view hI hj]
    by_cases hz0 : z = 0
    · simp only [hz0, ↓reduceIte]
      refine sim_zero hI ?_
      rw [decode_zero hI]
      by_cases hl0 : l = 0
      · rw [hl0, decode_zero hI, __eo_list_find_rec.eq_1]
      · rw [__eo_list_find_rec.eq_2 _ _ (ns hI hl hl0)]
    · simp only [hz0, ↓reduceIte]
      apply Ok.bind
      apply Ok.mono (findR_spec n (i := j) hI hl hz hz0)
      rintro r? σ' ⟨rfl, h⟩
      cases r? with
      | none => exact sim_zero hI h
      | some k => exact intern_num hI h
  · rename_i hj
    exact findOther_sim hI hl hz (dec_ne_numeral hI hj)

/-! ## `__eo_list_minclude_rec` -/
theorem not_bool (b : Bool) : __eo_not (.Boolean b) = .Boolean (!b) := by
  rw [__eo_not.eq_1]; rfl
theorem not_stuck : __eo_not .Stuck = .Stuck := by simp [__eo_not]

theorem mincludeR_spec :
    ∀ (n : Nat) {σ : Store} {y z : Id}, Inv sem σ → y < σ.size → z < σ.size → y ≠ 0 →
      Sim sem σ (mincludeR n y z)
        (__eo_list_minclude_rec (σ.decode y) (σ.decode z) (.Boolean true))
  | 0, _, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, y, z, hI, hy, hz, hy0 => by
    have hY := ns hI hy hy0
    unfold mincludeR
    apply Ok.withStore'
    have hT : Term.Boolean true = .Stuck → False := fun h => by cases h
    have fin : (∀ X Z, σ.decode z = .Apply (.Apply .__eo_List_cons X) Z → False) →
        (σ.decode z = .__eo_List_nil → False) →
        Sim sem σ (pure 0) (__eo_list_minclude_rec (σ.decode y) (σ.decode z) (.Boolean true)) := by
      intro h1 h2
      refine sim_zero hI ?_
      by_cases hz0 : z = 0
      · rw [hz0, decode_zero hI, __eo_list_minclude_rec.eq_2 _ _ hY]
      · have hZ := ns hI hz hz0
        apply __eo_list_minclude_rec.eq_6 <;>
          first
          | assumption
          | (intros; first
              | contradiction
              | exact h1 _ _ (by assumption)
              | exact h2 (by assumption))
    split
    · rename_i cx z' hv
      have hnil : σ.decode z = .__eo_List_nil → False := fun h => by
        rw [decode_of_view hI hv] at h; cases h
      split
      · rename_i c x hcx
        split
        · rename_i hc
          obtain ⟨_, hz', _, hx⟩ := cell_valid hI hz hv hcx
          have dc : σ.decode c = .__eo_List_cons := by rw [decode_of_view hI hc]; rfl
          rw [cell_dec hI hv hcx, dc, __eo_list_minclude_rec.eq_4 _ _ _ hY]
          apply Ok.bind
          apply Ok.mono (erase_sim (n := n) hI hy hx)
          intro v σ1 hp
          refine Ok.mono (P := Post sem σ1 _) ?_ (fun _ _ h => h.weaken hp.ext)
          rw [← hp.dec]
          by_cases hv0 : v = 0
          · simp only [hv0, true_or, ↓reduceIte]
            exact sim_zero hp.inv (by rw [decode_zero hp.inv, __eo_list_minclude_rec.eq_1])
          have hV := ns hp.inv hp.valid hv0
          by_cases hz0 : z' = 0
          · simp only [hz0, or_true, ↓reduceIte]
            exact sim_zero hp.inv (by rw [decode_zero hI, __eo_list_minclude_rec.eq_2 _ _ hV])
          simp only [hv0, hz0, or_self, ↓reduceIte]
          have hz1 := Nat.lt_of_lt_of_le hz' hp.ext.size_le
          have hy1 := Nat.lt_of_lt_of_le hy hp.ext.size_le
          rw [← decode_extends hp.ext y hy, ← decode_extends hp.ext z' hz',
            eo_eq_ids hp.inv hp.valid hy1 hv0 hy0, not_bool]
          by_cases hvy : v = y
          · simp only [hvy, ↓reduceIte, decide_true, Bool.not_true]
            refine bool_sim hp.inv false ?_
            rw [hvy] at hV
            exact __eo_list_minclude_rec.eq_3 _ _ hV (ns hp.inv hz1 hz0)
          · simp only [hvy, ↓reduceIte, decide_false, Bool.not_false]
            exact mincludeR_spec n hp.inv hp.valid hz1 hv0
        · rename_i hc
          refine fin (fun X Z h => ?_) hnil
          rw [cell_dec hI hv hcx] at h
          simp only [Term.Apply.injEq] at h
          exact hc (decode_leaf_inv hI (n := .__eo_List_cons) rfl (d := fun _ => .Stuck) h.1.1)
      · rename_i hcx
        exact fin (fun X Z h => not_cell_of_head hI hv (fun f x h => hcx f x h) _ _ _ h) hnil
    · rename_i hv
      have dz : σ.decode z = .__eo_List_nil := by rw [decode_of_view hI hv]; rfl
      rw [dz, __eo_list_minclude_rec.eq_5 _ hY]
      exact bool_sim hI true rfl
    · rename_i hv1 hv2
      refine fin (fun X Z h => not_cell_of_view hI (fun f x h => hv1 f x h) _ _ _ h) (fun h => ?_)
      exact hv2 (decode_leaf_inv hI (n := .__eo_List_nil) rfl (d := fun _ => .Stuck) h)

theorem minclude_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {y z b : Id} (hy : y < σ.size)
    (hz : z < σ.size) :
    Sim sem σ (minclude n y z b)
      (__eo_list_minclude_rec (σ.decode y) (σ.decode z) (σ.decode b)) := by
  unfold minclude
  by_cases hy0 : y = 0
  · simp only [hy0, true_or, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_list_minclude_rec.eq_1])
  have hY := ns hI hy hy0
  by_cases hz0 : z = 0
  · simp only [hz0, or_true, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_list_minclude_rec.eq_2 _ _ hY])
  have hZ := ns hI hz hz0
  simp only [hy0, hz0, or_self, ↓reduceIte]
  by_cases hb1 : b = 1
  · simp only [hb1, ↓reduceIte]
    have : σ.decode 1 = .Boolean true := by
      exact decode_of_view hI ((view_bool_iff (b := true) hI).mpr rfl)
    rw [this]
    exact mincludeR_spec n hI hy hz hy0
  by_cases hb2 : b = 2
  · simp only [hb2, ↓reduceIte]
    have : σ.decode 2 = .Boolean false := by
      exact decode_of_view hI ((view_bool_iff (b := false) hI).mpr rfl)
    rw [this]
    exact bool_sim hI false (__eo_list_minclude_rec.eq_3 _ _ hY hZ)
  simp only [hb1, hb2, ↓reduceIte]
  refine sim_zero hI ?_
  have h1 : σ.decode b = .Boolean true → False := fun h => hb1
    ((view_bool_iff (b := true) hI).mp
      (decode_leaf_inv hI (n := .Boolean true) rfl (d := fun _ => .Stuck) h))
  have h2 : σ.decode b = .Boolean false → False := fun h => hb2
    ((view_bool_iff (b := false) hI).mp
      (decode_leaf_inv hI (n := .Boolean false) rfl (d := fun _ => .Stuck) h))
  apply __eo_list_minclude_rec.eq_6 <;>
    first
    | assumption
    | (intros; first | exact h1 (by assumption) | exact h2 (by assumption))

/-! ## `__eo_list_inter_rec` -/
theorem interR_spec :
    ∀ (n : Nat) {σ : Store} {l b : Id}, Inv sem σ → l < σ.size → b < σ.size →
      Ok (interR n l b) σ (OPost sem σ l (__eo_list_inter_rec (σ.decode l) (σ.decode b)))
  | 0, _, _, _, _, _, _ => Ok.throw
  | n + 1, σ, l, b, hI, hl, hb => by
    unfold interR
    apply Ok.withStore'
    by_cases hb0 : b = 0
    · simp only [hb0, ↓reduceIte]
      subst hb0
      rw [decode_zero hI]
      by_cases hl0 : l = 0
      · subst hl0; rw [decode_zero hI, __eo_list_inter_rec.eq_1]
        exact Ok.pure (OPost.some_zero hI)
      · rw [__eo_list_inter_rec.eq_2 _ (ns hI hl hl0)]
        exact Ok.pure (OPost.some_zero hI)
    simp only [hb0, ↓reduceIte]
    have hB := ns hI hb hb0
    split
    · rename_i fx y hv
      split
      · rename_i f x hfx
        obtain ⟨hfxv, hy, hf, hx⟩ := cell_valid hI hl hv hfx
        rw [cell_dec hI hv hfx, __eo_list_inter_rec.eq_3 _ _ _ _ hB]
        by_cases hfx0 : f = 0 ∨ x = 0
        · simp only [hfx0, ↓reduceIte]
          by_cases hf0 : f = 0
          · subst hf0; rw [decode_zero hI, __eo_prepend_if.eq_1]
            exact Ok.pure (OPost.some_zero hI)
          · have hx0 : x = 0 := hfx0.resolve_left hf0
            subst hx0; rw [decode_zero hI, __eo_prepend_if.eq_2 _ _ _ (ns hI hf hf0)]
            exact Ok.pure (OPost.some_zero hI)
        · simp only [hfx0, ↓reduceIte]
          have hf0 : f ≠ 0 := fun e => hfx0 (.inl e)
          have hx0 : x ≠ 0 := fun e => hfx0 (.inr e)
          have hF := ns hI hf hf0
          have hX := ns hI hx hx0
          apply Ok.bind
          apply Ok.mono (erase_sim (n := n) hI hb hx)
          intro v σ1 ⟨hI1, hE1, hvv, hvd⟩
          rw [← hvd]
          by_cases hv0 : v = 0
          · simp only [hv0, ↓reduceIte]
            subst hv0
            rw [decode_zero hI1, __eo_eq.eq_1, not_stuck]
            have : __eo_list_inter_rec (σ.decode y) .Stuck = .Stuck := by
              by_cases hy0 : y = 0
              · subst hy0; rw [decode_zero hI, __eo_list_inter_rec.eq_1]
              · rw [__eo_list_inter_rec.eq_2 _ (ns hI hy hy0)]
            rw [this, __eo_prepend_if.eq_3 _ _ _ hF hX]
            exact Ok.pure ⟨hI1, hE1, size_pos hI1, decode_zero hI1⟩
          · simp only [hv0, ↓reduceIte]
            have hy1 := Nat.lt_of_lt_of_le hy hE1.size_le
            have hb1 := Nat.lt_of_lt_of_le hb hE1.size_le
            apply Ok.bind
            apply Ok.mono (interR_spec n hI1 hy1 hvv)
            intro r? σ2 hp
            obtain ⟨hI2, hE2, hresv, hresd⟩ := hp.getD hy1
            rw [decode_extends hE1 y hy] at hresd
            have hE12 := hE1.trans hE2
            rw [← decode_extends hE1 b hb, eo_eq_ids hI1 hvv hb1 hv0 hb0, not_bool]
            by_cases hres0 : r?.getD y = 0
            · simp only [hres0, ↓reduceIte]
              rw [hres0, decode_zero hI2] at hresd
              rw [← hresd, __eo_prepend_if.eq_3 _ _ _ hF hX]
              exact Ok.pure ⟨hI2, hE12, size_pos hI2, decode_zero hI2⟩
            · simp only [hres0, ↓reduceIte]
              have hR := ns hI2 hresv hres0
              by_cases hvb : v = b
              · simp only [hvb, ↓reduceIte, decide_true, Bool.not_true]
                rw [hvb] at hresd
                rw [← hresd, __eo_prepend_if.eq_5 _ _ _ hF hX hR]
                exact Ok.pure ⟨hI2, hE12, hresv, rfl⟩
              · simp only [hvb, ↓reduceIte, decide_false, Bool.not_false]
                rw [← hresd, __eo_prepend_if.eq_4 _ _ _ hF hX hR]
                cases r? with
                | none =>
                  refine Ok.pure ⟨hI2, hE12, ?_, ne_zero_of_app hI hv⟩
                  simp only [Option.getD_none] at hresd ⊢
                  rw [cell_dec hI hv hfx, decode_extends hE12 y hy]
                | some r =>
                  simp only [Option.getD_some] at hresv ⊢
                  refine intern_cell hI2 hE12 hfxv hresv ?_
                  rw [decode_of_view hI hfx]; rfl
      · rename_i hfx
        have hl0 := ne_zero_of_app hI hv
        simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_inter_rec.eq_4 _ _ (ns hI hl hl0)
          (not_cell_of_head hI hv fun f x h => hfx f x h) hB]
    · rename_i hv
      by_cases hl0 : l = 0
      · simp only [hl0, ↓reduceIte]
        subst hl0
        rw [decode_zero hI, __eo_list_inter_rec.eq_1]
        exact Ok.pure (OPost.some_zero hI)
      · simp only [hl0, ↓reduceIte]
        refine Ok.pure (OPost.none_of hI ?_ hl0)
        rw [__eo_list_inter_rec.eq_4 _ _ (ns hI hl hl0)
          (not_cell_of_view hI fun fx y h => hv fx y h) hB]

theorem inter_sim {n : Nat} {σ : Store} (hI : Inv sem σ) {l b : Id} (hl : l < σ.size)
    (hb : b < σ.size) :
    Sim sem σ (inter n l b) (__eo_list_inter_rec (σ.decode l) (σ.decode b)) := by
  unfold inter
  apply Ok.bind
  apply Ok.mono (interR_spec n hI hl hb)
  intro r? σ1 hp
  have := hp.sim hl
  cases r? <;> exact Ok.pure this

/-! ## `__eo_list_repeat_rec` -/
theorem repeatR_spec {fa e : Id} {F A E : Term} (hF : F = .Stuck → False)
    (hA : A = .Stuck → False) (hE : __eo_nil F (__eo_typeof A) = E) :
    ∀ (i : Nat) {σ : Store}, Inv sem σ → fa < σ.size → e < σ.size →
      σ.decode fa = .Apply F A → σ.decode e = E →
      Sim sem σ (repeatR fa e i) (__eo_list_repeat_rec F A i)
  | 0, σ, hI, hfa, he, dfa, de => by
    have : __eo_list_repeat_rec F A 0 = E := by
      rw [← hE]
      apply __eo_list_repeat_rec.eq_4 <;>
        first | assumption | (intro n h; cases h)
    rw [this]
    exact Sim.pure hI he de
  | i + 1, σ, hI, hfa, he, dfa, de => by
    have : __eo_list_repeat_rec F A (i + 1)
        = __eo_mk_apply (.Apply F A) (__eo_list_repeat_rec F A i) :=
      __eo_list_repeat_rec.eq_3 _ _ _ hF hA
    rw [this]
    unfold repeatR
    apply Ok.bind
    apply Ok.mono (repeatR_spec hF hA hE i hI hfa he dfa de)
    intro r σ1 hp
    rw [← hp.dec]
    refine Ok.mono (P := Post sem σ1 _) ?_ (fun _ _ h => h.weaken hp.ext)
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      exact sim_zero hp.inv (by rw [decode_zero hp.inv, __eo_mk_apply.eq_2 _ app_ns])
    · simp only [hr0, ↓reduceIte]
      rw [__eo_mk_apply.eq_3 _ _ app_ns (ns hp.inv hp.valid hr0)]
      exact intern_app hp.inv hp.ext hfa hp.valid (by rw [dfa])

theorem rep_sim {typeOf : Id → K Id} {nilOf : Id → Id → K Id}
    (hT : ∀ {σ : Store} {a : Id}, Inv sem σ → a < σ.size →
      Sim sem σ (typeOf a) (__eo_typeof (σ.decode a)))
    (hN : ∀ {σ : Store} {a b : Id}, Inv sem σ → a < σ.size → b < σ.size →
      Sim sem σ (nilOf a b) (__eo_nil (σ.decode a) (σ.decode b)))
    {σ : Store} (hI : Inv sem σ) {f a : Id} {i : Nat} (hf : f < σ.size) (ha : a < σ.size) :
    Sim sem σ (rep typeOf nilOf f a i) (__eo_list_repeat_rec (σ.decode f) (σ.decode a) i) := by
  unfold rep
  by_cases hf0 : f = 0
  · simp only [hf0, true_or, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_list_repeat_rec.eq_1])
  have hF := ns hI hf hf0
  by_cases ha0 : a = 0
  · simp only [ha0, or_true, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_list_repeat_rec.eq_2 _ _ hF])
  have hA := ns hI ha ha0
  simp only [hf0, ha0, or_self, ↓reduceIte]
  apply Ok.bind
  apply Ok.mono (hT hI ha)
  intro t σ1 hp
  apply Ok.bind
  apply Ok.mono (hN hp.inv (Nat.lt_of_lt_of_le hf hp.ext.size_le) hp.valid)
  intro e σ2 hq
  have h12 := hp.ext.trans hq.ext
  apply Ok.bind
  apply Ok.mono (intern_app hq.inv h12 hf (Nat.lt_of_lt_of_le ha h12.size_le) rfl)
  intro fa σ3 hr
  have h13 := h12.trans hr.ext
  refine Ok.mono (P := Post sem σ3 _) ?_ (fun _ _ h => h.weaken h13)
  refine repeatR_spec hF hA rfl i hr.inv hr.valid
    (Nat.lt_of_lt_of_le hq.valid hr.ext.size_le) ?_ ?_
  · rw [hr.dec, decode_extends h12 a ha]
  · rw [decode_extends hr.ext e hq.valid, hq.dec, hp.dec, decode_extends hp.ext f hf]

/-! ## Small builtins -/
theorem mkApply_sim {σ : Store} (hI : Inv sem σ) {f x : Id} (hf : f < σ.size) (hx : x < σ.size) :
    Sim sem σ (mkApply f x) (__eo_mk_apply (σ.decode f) (σ.decode x)) := by
  unfold mkApply
  by_cases hf0 : f = 0
  · simp only [hf0, true_or, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_mk_apply.eq_1])
  have hF := ns hI hf hf0
  by_cases hx0 : x = 0
  · simp only [hx0, or_true, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_mk_apply.eq_2 _ hF])
  simp only [hf0, hx0, or_self, ↓reduceIte]
  rw [__eo_mk_apply.eq_3 _ _ hF (ns hI hx hx0)]
  exact intern_app hI (Extends.refl σ) hf hx rfl

theorem eq_sim {σ : Store} (hI : Inv sem σ) {a b : Id} (ha : a < σ.size) (hb : b < σ.size) :
    Sim sem σ (eq a b) (__eo_eq (σ.decode a) (σ.decode b)) := by
  unfold eq
  by_cases ha0 : a = 0
  · simp only [ha0, true_or, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_eq.eq_1])
  by_cases hb0 : b = 0
  · simp only [hb0, or_true, ↓reduceIte]
    exact sim_zero hI (by rw [decode_zero hI, __eo_eq.eq_2 _ (ns hI ha ha0)])
  simp only [ha0, hb0, or_self, ↓reduceIte]
  rw [eo_eq_ids hI ha hb ha0 hb0]
  by_cases h : b = a
  · simp only [h, ↓reduceIte, decide_true]; exact bool_sim hI true rfl
  · simp only [h, Ne.symm h, ↓reduceIte, decide_false]; exact bool_sim hI false rfl

theorem requires_sim {σ : Store} (hI : Inv sem σ) {a b c : Id} (ha : a < σ.size)
    (hb : b < σ.size) (hc : c < σ.size) :
    Sim sem σ (requires a b c) (__eo_requires (σ.decode a) (σ.decode b) (σ.decode c)) := by
  unfold requires
  by_cases hab : a = b
  · subst hab
    by_cases ha0 : a = 0
    · simp only [ha0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      refine sim_zero hI ?_
      simp [decode_zero hI, __eo_requires, native_ite, native_teq, native_not]
    · simp only [ha0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [requires_self (ns hI ha ha0)]
      exact Sim.pure hI hc rfl
  · simp only [hab, false_and, ↓reduceIte]
    exact sim_zero hI (requires_ne fun e => hab ((dec_eq_iff hI ha hb).mp e))

theorem isOk_sim {σ : Store} (hI : Inv sem σ) {a : Id} (ha : a < σ.size) :
    Sim sem σ (isOk a) (__eo_is_ok (σ.decode a)) := by
  unfold isOk
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte]
    exact bool_sim hI false (by rw [decode_zero hI, is_ok_stuck])
  · simp only [ha0, ↓reduceIte]
    exact bool_sim hI true (is_ok_of (ns hI ha ha0))

end Kairos.Native
