/-
Proofs of the native datatype helpers (`Kairos/Runtime/Datatypes.lean`): each
computes Logos's function, on the datatype its argument reads as
(`KDt.toDt`). They are stated against Logos's definitions, so a change to
those breaks this file, not the checker.
-/
import Kairos.Runtime.Datatypes
import KairosVerification.Runtime.Lists
import KairosVerification.Runtime.Decl

namespace Kairos.Native
open Eo SmtEval

variable {sem : Sem}

theorem mem_head {T : Id} {c : List Id} {d : List (List Id)} : T ∈ ((T :: c) :: d).flatten := by
  simp

theorem mem_tail {j : Id} {c : List Id} {d : List (List Id)} (h : j ∈ d.flatten) :
    j ∈ (c :: d).flatten := by
  simp only [List.flatten_cons, List.mem_append]; exact .inr h

theorem mem_shift {j T : Id} {c : List Id} {d : List (List Id)} (h : j ∈ (c :: d).flatten) :
    j ∈ ((T :: c) :: d).flatten := by
  simp only [List.flatten_cons, List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h
  · exact .inl (.inr h)
  · exact .inr h

theorem not_ref_of_view {σ : Store} (hI : Inv sem σ) {T : Id}
    (hn : ∀ s, σ.view T = .DatatypeTypeRef s → False) (s : native_String) :
    σ.decode T ≠ .DatatypeTypeRef s := by
  intro hs
  rw [decode_view' hI T] at hs
  cases hv : σ.view T <;> rw [hv] at hs <;> simp only [Node.toTerm, reduceCtorEq] at hs
  all_goals exact hn _ hv

theorem fieldRes_not_ref {d : Id → Term} {r : Option KDecl} {t : Term}
    (h : ∀ s, t ≠ .DatatypeTypeRef s) : KDt.fieldRes d r t = t := by
  cases r <;> cases t <;> simp_all [KDt.fieldRes]

theorem fieldType_sim {σ : Store} (hI : Inv sem σ) {res : Option KDecl}
    (hr : ∀ dd, res = some dd → KDecl.valid σ dd) {T : Id} (hT : T < σ.size) :
    Sim sem σ (fieldType res T) (KDt.fieldRes σ.decode res (σ.decode T)) := by
  cases res with
  | none => exact Sim.pure hI hT rfl
  | some dd =>
    simp only [fieldType]
    apply Sim.withStore
    split
    · rename_i s hv
      have e : σ.decode T = .DatatypeTypeRef s := by rw [decode_view' hI T, hv]; rfl
      rw [e]
      exact intern_DatatypeType hI
        (Ctx.cons (f := Fact.decl dd (KDecl.toDecl σ.decode dd)) ⟨hr dd rfl, rfl⟩ (Ctx.nil σ))
        (.head _)
    · rename_i hn
      exact Sim.pure hI hT (fieldRes_not_ref (not_ref_of_view hI hn)).symm

theorem dtSelReturnR_sim {σ : Store} (hI : Inv sem σ) {res : Option KDecl}
    (hr : ∀ dd, res = some dd → KDecl.valid σ dd) :
    ∀ (cs : List (List Id)) (n m : Nat), (∀ j ∈ cs.flatten, j < σ.size) →
      Sim sem σ (dtSelReturnR res cs n m)
        (__eo_typeof_dt_sel_return (KDt.toDt σ.decode ⟨cs, res⟩) n m)
  | (T :: _) :: _, 0, 0, hv => by
    simp only [dtSelReturnR, KDt.toDt_cons, KDt.consRes_cons, __eo_typeof_dt_sel_return]
    exact fieldType_sim hI hr (hv T mem_head)
  | (_ :: c) :: d, 0, m + 1, hv => by
    simp only [dtSelReturnR, KDt.toDt_cons, KDt.consRes_cons, __eo_typeof_dt_sel_return]
    have h := dtSelReturnR_sim hI hr (c :: d) 0 m fun j hj => hv j (mem_shift hj)
    rwa [KDt.toDt_cons] at h
  | _ :: d, n + 1, m, hv => by
    simp only [dtSelReturnR, KDt.toDt_cons, __eo_typeof_dt_sel_return]
    exact dtSelReturnR_sim hI hr d n m fun j hj => hv j (mem_tail hj)
  | [] :: _, 0, _, hv => by
    simp only [dtSelReturnR, KDt.toDt_cons, KDt.consRes_nil, __eo_typeof_dt_sel_return]
    exact Sim.stuck hI
  | [], _, _, hv => by
    simp only [dtSelReturnR, KDt.toDt_nil, __eo_typeof_dt_sel_return]; exact Sim.stuck hI

theorem res_valid {σ : Store} {cs : List (List Id)} {res : Option KDecl}
    (h : KDt.valid σ ⟨cs, res⟩) : ∀ dd, res = some dd → KDecl.valid σ dd := by
  intro dd e j hj
  subst e
  exact h j (by simp only [KDt.ids]; exact List.mem_append.mpr (.inr hj))

theorem cons_valid {σ : Store} {cs : List (List Id)} {res : Option KDecl}
    (h : KDt.valid σ ⟨cs, res⟩) : ∀ j ∈ cs.flatten, j < σ.size :=
  fun j hj => h j (by simp only [KDt.ids]; exact List.mem_append.mpr (.inl hj))

theorem dtSelReturn_sim {σ : Store} (hI : Inv sem σ) {d : KDt} (h : KDt.valid σ d) (n m : Nat) :
    Sim sem σ (dtSelReturn d n m) (__eo_typeof_dt_sel_return (KDt.dec σ d) n m) := by
  rcases d with ⟨cs, res⟩
  exact dtSelReturnR_sim hI (res_valid h) cs n m (cons_valid h)

theorem dtConsTypeR_sim {t : Id} {T : Term} (hT : T ≠ .Stuck) {res : Option KDecl} :
    ∀ (cs : List (List Id)) (n : Nat) {σ : Store}, Inv sem σ → KDt.valid σ ⟨cs, res⟩ →
      t < σ.size → σ.decode t = T →
      Sim sem σ (dtConsTypeR t res cs n) (__eo_typeof_dt_cons_rec T (KDt.toDt σ.decode ⟨cs, res⟩) n)
  | [] :: _, 0, σ, hI, hv, ht, hd => by
    simp only [dtConsTypeR, KDt.toDt_cons, KDt.consRes_nil, __eo_typeof_dt_cons_rec]
    exact Sim.pure hI ht hd
  | (U :: c) :: d, 0, σ, hI, hv, ht, hd => by
    simp only [dtConsTypeR, KDt.toDt_cons, KDt.consRes_cons, __eo_typeof_dt_cons_rec]
    have q : (Fact.dt ⟨c :: d, res⟩ (KDt.toDt σ.decode ⟨c :: d, res⟩)).Holds σ := by
      refine ⟨fun j hj => ?_, rfl⟩
      simp only [KDt.ids, List.mem_append] at hj
      rcases hj with hj | hj
      · exact cons_valid hv j (mem_shift hj)
      · cases res with
        | none => simp at hj
        | some dd => exact res_valid hv dd rfl j hj
    refine Sim.step (Ctx.cons q (Ctx.arg ht (Ctx.nil σ)))
      (fieldType_sim hI (res_valid hv) (cons_valid hv U mem_head)) fun u σ1 hI1 hΓ1 => ?_
    have q1 := hΓ1 _ (.tail _ (.head _))
    have e1 : KDt.toDt σ1.decode ⟨c :: d, res⟩ =
        .sum (KDt.consRes σ.decode res c) (KDt.toDt σ.decode ⟨d, res⟩) :=
      q1.2.trans KDt.toDt_cons
    have hrec := dtConsTypeR_sim hT (c :: d) 0 hI1 q1.1
      (hΓ1.valid (.tail _ (.tail _ (.head _))))
      ((hΓ1.dec (.tail _ (.tail _ (.head _)))).trans hd)
    rw [e1] at hrec
    refine Sim.step hΓ1 hrec fun r σ2 hI2 hΓ2 => ?_
    exact intern_DtcAppType hI2 hΓ2 (.tail _ (.head _)) (.head _)
  | _ :: d, n + 1, σ, hI, hv, ht, hd => by
    simp only [dtConsTypeR, KDt.toDt_cons, __eo_typeof_dt_cons_rec]
    refine dtConsTypeR_sim hT d n hI (fun j hj => hv j ?_) ht hd
    simp only [KDt.ids, List.mem_append] at hj ⊢
    rcases hj with hj | hj
    · exact .inl (mem_tail hj)
    · exact .inr hj
  | [], _, σ, hI, hv, ht, hd => by
    simp only [dtConsTypeR, KDt.toDt_nil, __eo_typeof_dt_cons_rec]; exact Sim.stuck hI

theorem dtConsType_sim {σ : Store} (hI : Inv sem σ) {t : Id} (ht : t < σ.size) {d : KDt}
    (hv : KDt.valid σ d) (n : Nat) :
    Sim sem σ (dtConsType t d n) (__eo_typeof_dt_cons_rec (σ.decode t) (KDt.dec σ d) n) := by
  rcases d with ⟨cs, res⟩
  unfold dtConsType
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte, decode_zero hI, __eo_typeof_dt_cons_rec]; exact Sim.stuck hI
  · simp only [h0, ↓reduceIte]
    exact dtConsTypeR_sim (ns hI ht h0) cs n hI hv ht rfl

theorem dtConstructorsR_sim (s : native_String) (dd : KDecl) {D : DatatypeDecl} (dfun : Id → Term) :
    ∀ (cs : List (List Id)) (res : Option KDecl) (i : Nat) {σ : Store} {Γ : List Fact},
      Inv sem σ → Ctx σ Γ → Fact.decl dd D ∈ Γ →
      Sim sem σ (dtConstructorsR s dd cs i)
        (__eo_datatype_constructors_rec s D (KDt.toDt dfun ⟨cs, res⟩) i)
  | _ :: d2, res, i, σ, Γ, hI, hΓ, p => by
    simp only [dtConstructorsR, KDt.toDt_cons, __eo_datatype_constructors_rec]
    refine Sim.step hΓ (intern_leaf hI rfl) fun k σ1 hI1 hΓ1 => ?_
    refine Sim.step hΓ1 (intern_DtCons hI1 hΓ1 (.tail _ p)) fun c σ2 hI2 hΓ2 => ?_
    refine Sim.step hΓ2 (intern_Apply hI2 hΓ2 (.tail _ (.head _)) (.head _)) fun h σ3 hI3 hΓ3 => ?_
    refine Sim.step hΓ3 (dtConstructorsR_sim s dd dfun d2 res (i + 1) hI3 hΓ3
      (.tail _ (.tail _ (.tail _ p)))) fun r σ4 hI4 hΓ4 => ?_
    have e := mkApply_sim hI4 (hΓ4.valid (.tail _ (.head _))) (hΓ4.valid (.head _))
    rwa [hΓ4.dec (.tail _ (.head _)), hΓ4.dec (.head _)] at e
  | [], res, i, σ, Γ, hI, hΓ, p => by
    simp only [dtConstructorsR, KDt.toDt_nil, __eo_datatype_constructors_rec]
    exact intern_leaf hI rfl

theorem dtConstructors_sim {σ : Store} (s : native_String) {dd : KDecl} (h1 : KDecl.valid σ dd)
    {d : KDt} (_h2 : KDt.valid σ d) (i : Nat) (hI : Inv sem σ) :
    Sim sem σ (dtConstructors s dd d i)
      (__eo_datatype_constructors_rec s (KDecl.dec σ dd) (KDt.dec σ d) i) :=
  dtConstructorsR_sim s dd σ.decode d.cons d.res i hI
    (Ctx.cons (f := Fact.decl dd (KDecl.dec σ dd)) ⟨h1, rfl⟩ (Ctx.nil σ)) (.head _)

theorem dtSelectorsR_sim (s : native_String) (dd : KDecl) {D : DatatypeDecl} (n : Nat)
    (dfun : Id → Term) :
    ∀ (cs : List (List Id)) (res : Option KDecl) (ci ai : Nat) {σ : Store} {Γ : List Fact},
      Inv sem σ → Ctx σ Γ → Fact.decl dd D ∈ Γ →
      Sim sem σ (dtSelectorsR s dd n cs ci ai)
        (__eo_datatype_cons_selectors_rec s D n (KDt.toDt dfun ⟨cs, res⟩) ci ai)
  | [] :: _, res, 0, _, σ, Γ, hI, hΓ, p => by
    simp only [dtSelectorsR, KDt.toDt_cons, KDt.consRes_nil, __eo_datatype_cons_selectors_rec]
    exact intern_leaf hI rfl
  | (_ :: c) :: d2, res, 0, ai, σ, Γ, hI, hΓ, p => by
    simp only [dtSelectorsR, KDt.toDt_cons, KDt.consRes_cons, __eo_datatype_cons_selectors_rec]
    refine Sim.step hΓ (intern_leaf hI rfl) fun k σ1 hI1 hΓ1 => ?_
    refine Sim.step hΓ1 (intern_DtSel hI1 hΓ1 (.tail _ p)) fun x σ2 hI2 hΓ2 => ?_
    refine Sim.step hΓ2 (intern_Apply hI2 hΓ2 (.tail _ (.head _)) (.head _)) fun h σ3 hI3 hΓ3 => ?_
    have hrec := dtSelectorsR_sim s dd n dfun (c :: d2) res 0 (ai + 1) hI3 hΓ3
      (.tail _ (.tail _ (.tail _ p)))
    rw [KDt.toDt_cons] at hrec
    refine Sim.step hΓ3 hrec fun r σ4 hI4 hΓ4 => ?_
    have e := mkApply_sim hI4 (hΓ4.valid (.tail _ (.head _))) (hΓ4.valid (.head _))
    rwa [hΓ4.dec (.tail _ (.head _)), hΓ4.dec (.head _)] at e
  | _ :: d2, res, ci + 1, ai, σ, Γ, hI, hΓ, p => by
    simp only [dtSelectorsR, KDt.toDt_cons, __eo_datatype_cons_selectors_rec]
    exact dtSelectorsR_sim s dd n dfun d2 res ci ai hI hΓ p
  | [], res, _, _, σ, Γ, hI, hΓ, p => by
    simp only [dtSelectorsR, KDt.toDt_nil, __eo_datatype_cons_selectors_rec]; exact Sim.stuck hI

theorem dtSelectors_sim {σ : Store} (s : native_String) {dd : KDecl} (h1 : KDecl.valid σ dd)
    (n : Nat) {d : KDt} (_h2 : KDt.valid σ d) (ci ai : Nat) (hI : Inv sem σ) :
    Sim sem σ (dtSelectors s dd n d ci ai)
      (__eo_datatype_cons_selectors_rec s (KDecl.dec σ dd) n (KDt.dec σ d) ci ai) :=
  dtSelectorsR_sim s dd n σ.decode d.cons d.res ci ai hI
    (Ctx.cons (f := Fact.decl dd (KDecl.dec σ dd)) ⟨h1, rfl⟩ (Ctx.nil σ)) (.head _)

end Kairos.Native
