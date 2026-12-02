/-
A model of Logos's list programs on lists without `Stuck`, for the linear
versions of `setof` and `diff` (`Kairos/Runtime/Lists.lean`).

A list is given by its cells, as pairs of ids `(f, x)` (the cell is
`Apply (Apply f x) rest`), and its end. `D` reads an id as a term (it will be
`σ.decode`); on a clean list (no `f` or `x` reads as `Stuck`, and the end is
neither `Stuck` nor a cell) Logos's `__eo_list_erase_all_rec`,
`__eo_list_setof_rec`, `__eo_list_erase_rec` and `__eo_list_diff_rec` are the
list functions `dedup`, `eraseFirst` and `mdiff` below, on ids. Elements are
compared by id, which is comparing their terms when `D` is injective on them.

Then `select keep cs` is the cells `keep` keeps, and `setofKeep`/`diffKeep`
compute the `keep` that gives `dedup` and `mdiff`.
-/
import KairosVerification.Runtime.Core
import Kairos.Runtime.Lists

namespace Kairos.Model
open Eo SmtEval

/-! ## Lists of cells -/
section
variable (D : Id → Term)

/-- The term of the cells `cs` ending in `e`. -/
def mkL : List (Id × Id) → Term → Term
  | [], e => e
  | (f, x) :: cs, e => .Apply (.Apply (D f) (D x)) (mkL cs e)

/-- No cell's `f` or `x` reads as `Stuck`. -/
def Clean (cs : List (Id × Id)) : Prop := ∀ p ∈ cs, D p.1 ≠ .Stuck ∧ D p.2 ≠ .Stuck

/-- An end: neither `Stuck` nor a cell. -/
def IsEnd (e : Term) : Prop := e ≠ .Stuck ∧ ∀ F X Y, e = .Apply (.Apply F X) Y → False

/-- Equal terms are equal ids, for `z` against the elements of `cs`. -/
def InjOn (cs : List (Id × Id)) (z : Id) : Prop := ∀ p ∈ cs, D p.2 = D z → p.2 = z

end

/-- Every cell but those with element `z`. -/
def eraseAll (z : Id) (cs : List (Id × Id)) : List (Id × Id) := cs.filter fun p => !(p.2 == z)

/-- The first cell with each element. -/
def dedup : List (Id × Id) → List (Id × Id)
  | [] => []
  | p :: cs => p :: eraseAll p.2 (dedup cs)

/-- Without the first cell with element `z`. -/
def eraseFirst (z : Id) : List (Id × Id) → List (Id × Id)
  | [] => []
  | p :: cs => if p.2 = z then cs else p :: eraseFirst z cs

/-- The cells of `cs` less the elements of `qs`, counted. -/
def mdiff : List (Id × Id) → List (Id × Id) → List (Id × Id)
  | [], _ => []
  | p :: cs, qs => if qs.any (·.2 == p.2) then mdiff cs (eraseFirst p.2 qs) else p :: mdiff cs (qs)

section
variable {D : Id → Term}

theorem mkL_ne_stuck {e : Term} (he : e ≠ .Stuck) : ∀ cs, mkL D cs e ≠ .Stuck
  | [], h => he h
  | (_, _) :: _, h => by simp [mkL] at h

theorem Clean.tail {p : Id × Id} {cs : List (Id × Id)} (h : Clean D (p :: cs)) : Clean D cs :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem Clean.head {p : Id × Id} {cs : List (Id × Id)} (h : Clean D (p :: cs)) :
    D p.1 ≠ .Stuck ∧ D p.2 ≠ .Stuck := h p List.mem_cons_self

theorem Clean.sub {cs ds : List (Id × Id)} (h : Clean D cs) (hs : ∀ p ∈ ds, p ∈ cs) : Clean D ds :=
  fun p hp => h p (hs p hp)

theorem eraseAll_sub (z : Id) (cs : List (Id × Id)) : ∀ p ∈ eraseAll z cs, p ∈ cs :=
  fun _ hp => (List.mem_filter.mp hp).1

theorem dedup_sub : ∀ (cs : List (Id × Id)), ∀ p ∈ dedup cs, p ∈ cs
  | [], _, h => by simp [dedup] at h
  | q :: cs, p, h => by
    simp only [dedup, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (dedup_sub cs p (eraseAll_sub _ _ p h))

theorem eraseFirst_sub (z : Id) : ∀ (cs : List (Id × Id)), ∀ p ∈ eraseFirst z cs, p ∈ cs
  | [], _, h => by simp [eraseFirst] at h
  | q :: cs, p, h => by
    simp only [eraseFirst] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (eraseFirst_sub z cs p h)

/-! ## Logos's programs on clean lists -/
@[simp] theorem ite_true'' (a b : Term) : __eo_ite (.Boolean true) a b = a := by
  simp [__eo_ite, native_ite, native_teq]
@[simp] theorem ite_false'' (a b : Term) : __eo_ite (.Boolean false) a b = b := by
  simp [__eo_ite, native_ite, native_teq]

theorem eo_eq_D {a b : Id} (ha : D a ≠ .Stuck) (hb : D b ≠ .Stuck) (hinj : D a = D b → a = b) :
    __eo_eq (D a) (D b) = .Boolean (a == b) := by
  rw [__eo_eq.eq_3 _ _ ha hb]
  simp only [native_teq, Term.Boolean.injEq]
  by_cases h : a = b
  · subst h; simp
  · have : ¬ D b = D a := fun e => h (hinj e.symm)
    simp [h, this]

theorem erase_all_mkL {e : Term} (he : IsEnd e) {z : Id} (hz : D z ≠ .Stuck) :
    ∀ cs, Clean D cs → InjOn D cs z →
      __eo_list_erase_all_rec (mkL D cs e) (D z) = mkL D (eraseAll z cs) e
  | [], _, _ => by
    simp only [mkL, eraseAll, List.filter_nil]
    exact __eo_list_erase_all_rec.eq_4 _ _ he.1 he.2 hz
  | (f, x) :: cs, hc, hj => by
    obtain ⟨hF, hX⟩ : D f ≠ .Stuck ∧ D x ≠ .Stuck := hc.head
    simp only [mkL]
    rw [__eo_list_erase_all_rec.eq_3 _ _ _ _ hz,
      erase_all_mkL he hz cs hc.tail (fun p hp => hj p (List.mem_cons_of_mem _ hp)),
      eo_eq_D hz hX (fun h => (hj (f, x) List.mem_cons_self h.symm).symm), __eo_not.eq_1]
    have hR := mkL_ne_stuck (D := D) he.1 (eraseAll z cs)
    by_cases hxz : x = z
    · subst hxz
      simp only [beq_self_eq_true, native_not, Bool.not_true]
      rw [__eo_prepend_if.eq_5 _ _ _ hF hX hR]
      simp [eraseAll]
    · have : (z == x) = false := by simp [Ne.symm hxz]
      simp only [this, native_not, Bool.not_false]
      rw [__eo_prepend_if.eq_4 _ _ _ hF hX hR]
      simp [eraseAll, hxz, mkL]

/-- Injectivity on the elements of `cs`. -/
def InjAll (D : Id → Term) (cs : List (Id × Id)) : Prop :=
  ∀ p ∈ cs, ∀ q ∈ cs, D p.2 = D q.2 → p.2 = q.2

theorem InjAll.sub {cs ds : List (Id × Id)} (h : InjAll D cs) (hs : ∀ p ∈ ds, p ∈ cs) :
    InjAll D ds := fun p hp q hq => h p (hs p hp) q (hs q hq)

theorem setof_mkL {e : Term} (he : IsEnd e) :
    ∀ cs, Clean D cs → InjAll D cs →
      __eo_list_setof_rec (mkL D cs e) = mkL D (dedup cs) e
  | [], _, _ => by
    simp only [mkL, dedup]
    exact __eo_list_setof_rec.eq_3 _ he.1 he.2
  | (f, x) :: cs, hc, hj => by
    obtain ⟨hF, hX⟩ : D f ≠ .Stuck ∧ D x ≠ .Stuck := hc.head
    have hc' := hc.tail
    have hj' := hj.sub (fun p hp => List.mem_cons_of_mem _ hp)
    simp only [mkL, dedup]
    rw [__eo_list_setof_rec.eq_2, setof_mkL he cs hc' hj',
      erase_all_mkL he hX _ (hc'.sub (dedup_sub cs))
        (fun p hp hd => hj p (List.mem_cons_of_mem _ (dedup_sub cs p hp)) (f, x)
          List.mem_cons_self hd)]
    rw [__eo_mk_apply.eq_3 _ _ (by simp) (mkL_ne_stuck (D := D) he.1 _)]

theorem erase_mkL {e : Term} (he : IsEnd e) {z : Id} (hz : D z ≠ .Stuck) :
    ∀ cs, Clean D cs → InjOn D cs z →
      __eo_list_erase_rec (mkL D cs e) (D z) = mkL D (eraseFirst z cs) e
  | [], _, _ => by
    simp only [mkL, eraseFirst]
    exact __eo_list_erase_rec.eq_4 _ _ he.1 he.2 hz
  | (f, x) :: cs, hc, hj => by
    obtain ⟨hF, hX⟩ : D f ≠ .Stuck ∧ D x ≠ .Stuck := hc.head
    simp only [mkL, eraseFirst]
    rw [__eo_list_erase_rec.eq_3 _ _ _ _ hz, eo_eq_D hX hz (hj (f, x) List.mem_cons_self)]
    by_cases hxz : x = z
    · subst hxz; simp
    · have : (x == z) = false := by simp [hxz]
      simp only [this, ite_false'', hxz, ↓reduceIte, mkL]
      rw [erase_mkL he hz cs hc.tail (fun p hp => hj p (List.mem_cons_of_mem _ hp)),
        __eo_mk_apply.eq_3 _ _ (by simp) (mkL_ne_stuck (D := D) he.1 _)]

theorem mkL_length_inj {e : Term} (he : IsEnd e) :
    ∀ (cs ds : List (Id × Id)), mkL D cs e = mkL D ds e → cs.length = ds.length
  | [], [], _ => rfl
  | [], (f, x) :: ds, h => absurd h.symm (fun h' => he.2 _ _ _ (by simp only [mkL] at h; exact h))
  | (f, x) :: cs, [], h => absurd h (fun h' => he.2 _ _ _ (by simp only [mkL] at h; exact h.symm))
  | (f, x) :: cs, (g, y) :: ds, h => by
    simp only [mkL, Term.Apply.injEq] at h
    simp [mkL_length_inj he cs ds h.2]

theorem eraseFirst_length (z : Id) :
    ∀ (cs : List (Id × Id)), (eraseFirst z cs).length + (if cs.any (·.2 == z) then 1 else 0) = cs.length
  | [] => by simp [eraseFirst]
  | p :: cs => by
    simp only [eraseFirst, List.any_cons]
    by_cases h : p.2 = z
    · simp [h]
    · have := eraseFirst_length z cs
      simp only [h, ↓reduceIte, List.length_cons]
      have hb : (p.2 == z) = false := by simp [h]
      simp only [hb, Bool.false_or]
      omega

theorem eraseFirst_of_not_any (z : Id) :
    ∀ (cs : List (Id × Id)), cs.any (·.2 == z) = false → eraseFirst z cs = cs
  | [], _ => rfl
  | p :: cs, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have hp : p.2 ≠ z := by simpa using h.1
    simp [eraseFirst, hp, eraseFirst_of_not_any z cs h.2]

theorem diff_mkL {e e' : Term} (he : IsEnd e) (he' : IsEnd e') :
    ∀ cs qs, Clean D cs → Clean D qs → InjAll D (cs ++ qs) →
      __eo_list_diff_rec (mkL D cs e) (mkL D qs e') = mkL D (mdiff cs qs) e
  | [], qs, _, _, _ => by
    simp only [mkL, mdiff]
    exact __eo_list_diff_rec.eq_4 _ _ he.1 he.2 (mkL_ne_stuck he'.1 qs)
  | (f, x) :: cs, qs, hc, hq, hj => by
    obtain ⟨hF, hX⟩ : D f ≠ .Stuck ∧ D x ≠ .Stuck := hc.head
    have hZ := mkL_ne_stuck (D := D) he'.1 qs
    simp only [mkL, mdiff]
    rw [__eo_list_diff_rec.eq_3 _ _ _ _ hZ]
    have hjx : InjOn D qs x := fun p hp hd =>
      hj p (List.mem_append_right _ hp) (f, x) (List.mem_append_left _ List.mem_cons_self) hd
    rw [erase_mkL he' hX qs hq hjx]
    have hV := mkL_ne_stuck (D := D) he'.1 (eraseFirst x qs)
    rw [__eo_eq.eq_3 _ _ hV hZ]
    have hq' := hq.sub (eraseFirst_sub x qs)
    have hjs : ∀ ds, (∀ p ∈ ds, p ∈ qs) → InjAll D (cs ++ ds) := fun ds hs =>
      hj.sub (fun p hp => by
        rcases List.mem_append.mp hp with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
        · exact List.mem_append_right _ (hs p h))
    by_cases hin : qs.any (·.2 == x)
    · -- x is in qs: the list shrinks, so the terms differ
      have hne : native_teq (mkL D qs e') (mkL D (eraseFirst x qs) e') = false := by
        simp only [native_teq, decide_eq_false_iff_not]
        intro h
        have h1 := mkL_length_inj he' _ _ h
        have h2 := eraseFirst_length x qs
        simp only [hin, ↓reduceIte] at h2
        omega
      have hb : qs.any (·.2 == x) = true := hin
      simp only [hb, ↓reduceIte]
      rw [hne, diff_mkL he he' cs _ hc.tail hq' (hjs _ (eraseFirst_sub x qs))]
      rw [__eo_prepend_if.eq_5 _ _ _ hF hX (mkL_ne_stuck (D := D) he.1 _)]
    · have heq : eraseFirst x qs = qs := eraseFirst_of_not_any x qs (Bool.eq_false_iff.mpr hin)
      have hb : qs.any (·.2 == x) = false := Bool.eq_false_iff.mpr hin
      simp only [hb, Bool.false_eq_true, ↓reduceIte, heq, native_teq, decide_true]
      rw [diff_mkL he he' cs qs hc.tail hq (hjs qs (fun _ h => h))]
      rw [__eo_prepend_if.eq_4 _ _ _ hF hX (mkL_ne_stuck (D := D) he.1 _)]
      rfl


/-! ## Which cells the linear versions keep -/
/-- The cells `keep` keeps; past its end, every cell is kept. -/
def select : List Bool → List (Id × Id) → List (Id × Id)
  | [], cs => cs
  | _ :: _, [] => []
  | b :: bs, c :: cs => if b then c :: select bs cs else select bs cs

/-- `setofKeep` on lists, from a set of elements already seen. -/
def setofKeepL : List Id → Std.HashSet Id → List Bool
  | [], _ => []
  | x :: xs, seen =>
    if seen.contains x then false :: setofKeepL xs seen else true :: setofKeepL xs (seen.insert x)

theorem setofKeep_fold : ∀ (xs : List Id) (keep : Array Bool) (seen : Std.HashSet Id),
    (xs.foldl Native.setofStep (keep, seen)).1.toList = keep.toList ++ setofKeepL xs seen
  | [], _, _ => by simp [setofKeepL]
  | x :: xs, keep, seen => by
    simp only [List.foldl_cons, setofKeepL, Native.setofStep]
    split <;> simp [setofKeep_fold xs]

theorem setofKeep_toList (xs : Array Id) :
    (Native.setofKeep xs).toList = setofKeepL xs.toList ∅ := by
  unfold Native.setofKeep
  rw [← Array.foldl_toList, setofKeep_fold]
  simp

theorem eraseAll_comm (y z : Id) (cs : List (Id × Id)) :
    eraseAll y (eraseAll z cs) = eraseAll z (eraseAll y cs) := by
  simp only [eraseAll, List.filter_filter, Bool.and_comm]

theorem eraseAll_idem (z : Id) (cs : List (Id × Id)) : eraseAll z (eraseAll z cs) = eraseAll z cs := by
  simp only [eraseAll, List.filter_filter, Bool.and_self]

theorem eraseAll_dedup (z : Id) : ∀ (cs : List (Id × Id)), eraseAll z (dedup cs) = dedup (eraseAll z cs)
  | [] => rfl
  | q :: cs => by
    by_cases h : q.2 = z
    · have hf : eraseAll z (q :: cs) = eraseAll z cs := by simp [eraseAll, h]
      rw [hf, ← eraseAll_dedup z cs]
      simp only [dedup]
      rw [show eraseAll z (q :: eraseAll q.2 (dedup cs)) = eraseAll z (eraseAll q.2 (dedup cs)) by
        simp [eraseAll, h], h, eraseAll_idem]
    · have hf : eraseAll z (q :: cs) = q :: eraseAll z cs := by simp [eraseAll, h]
      rw [hf]
      simp only [dedup]
      rw [show eraseAll z (q :: eraseAll q.2 (dedup cs)) = q :: eraseAll z (eraseAll q.2 (dedup cs)) by
        simp [eraseAll, h], eraseAll_comm, eraseAll_dedup z cs]

/-- The cells whose element is not in `seen`. -/
def unseen (seen : Std.HashSet Id) (cs : List (Id × Id)) : List (Id × Id) :=
  cs.filter fun p => !seen.contains p.2

theorem select_setofKeep : ∀ (cs : List (Id × Id)) (seen : Std.HashSet Id),
    select (setofKeepL (cs.map Prod.snd) seen) cs = dedup (unseen seen cs)
  | [], _ => by simp [setofKeepL, select, unseen, dedup]
  | p :: cs, seen => by
    simp only [List.map_cons, setofKeepL]
    by_cases h : seen.contains p.2
    · simp only [h, ↓reduceIte, select, Bool.false_eq_true]
      rw [select_setofKeep cs seen]
      simp [unseen, h]
    · simp only [h, ↓reduceIte, select, Bool.false_eq_true]
      rw [select_setofKeep cs (seen.insert p.2)]
      have hu : unseen seen (p :: cs) = p :: unseen seen cs := by
        simp [unseen, h]
      rw [hu]
      simp only [dedup]
      rw [eraseAll_dedup]
      congr 2
      simp only [unseen, eraseAll, List.filter_filter, Std.HashSet.contains_insert]
      apply List.filter_congr
      intro q _
      by_cases hpq : p.2 = q.2
      · simp [hpq]
      · have : (q.2 == p.2) = false := by simp [Ne.symm hpq]
        simp [this, hpq]

theorem select_setof (xs : Array Id) (cs : List (Id × Id)) (hx : xs.toList = cs.map Prod.snd) :
    select (Native.setofKeep xs).toList cs = dedup cs := by
  rw [setofKeep_toList, hx, select_setofKeep]
  congr 1
  simp [unseen]

/-- `diffKeep` on lists. -/
def diffKeepL : List Id → Std.HashMap Id Nat → List Bool
  | [], _ => []
  | x :: xs, m =>
    match m.getD x 0 with
    | 0 => true :: diffKeepL xs m
    | c + 1 => false :: diffKeepL xs (m.insert x c)

theorem diffKeep_fold : ∀ (xs : List Id) (keep : Array Bool) (m : Std.HashMap Id Nat),
    (xs.foldl Native.diffStep (keep, m)).1.toList = keep.toList ++ diffKeepL xs m
  | [], _, _ => by simp [diffKeepL]
  | x :: xs, keep, m => by
    simp only [List.foldl_cons, Native.diffStep]
    cases h : m.getD x 0 <;> simp [h, diffKeepL, diffKeep_fold xs]

theorem diffKeep_toList (xs : Array Id) (m : Std.HashMap Id Nat) :
    (Native.diffKeep xs m).toList = diffKeepL xs.toList m := by
  unfold Native.diffKeep
  rw [← Array.foldl_toList, diffKeep_fold]
  simp

/-- How often `x` is an element of `qs`. -/
def cnt (x : Id) (qs : List (Id × Id)) : Nat := (qs.map Prod.snd).count x

theorem any_iff_cnt (x : Id) (qs : List (Id × Id)) : qs.any (·.2 == x) = true ↔ 0 < cnt x qs := by
  simp [cnt, List.count_pos_iff, List.any_eq_true]

theorem cnt_eraseFirst (x y : Id) : ∀ (qs : List (Id × Id)),
    cnt y (eraseFirst x qs) = if y = x then cnt y qs - 1 else cnt y qs
  | [] => by simp [cnt, eraseFirst]
  | q :: qs => by
    simp only [eraseFirst]
    by_cases hq : q.2 = x
    · simp only [hq, ↓reduceIte, cnt, List.map_cons, List.count_cons]
      by_cases hy : y = x
      · subst hy; simp
      · have : (x == y) = false := by simp [Ne.symm hy]
        simp [this, hy]
    · simp only [hq, ↓reduceIte]
      have := cnt_eraseFirst x y qs
      simp only [cnt, List.map_cons, List.count_cons] at this ⊢
      split <;> split <;> simp_all <;> omega

theorem select_diffKeep : ∀ (cs qs : List (Id × Id)) (m : Std.HashMap Id Nat),
    (∀ x ∈ cs.map Prod.snd, m.getD x 0 = cnt x qs) →
    select (diffKeepL (cs.map Prod.snd) m) cs = mdiff cs qs
  | [], _, _, _ => by simp [diffKeepL, select, mdiff]
  | p :: cs, qs, m, hm => by
    simp only [List.map_cons, diffKeepL, mdiff]
    have hp := hm p.2 List.mem_cons_self
    have hrest : ∀ x ∈ cs.map Prod.snd, m.getD x 0 = cnt x qs :=
      fun x hx => hm x (List.mem_cons_of_mem _ hx)
    split
    · rename_i h0
      have : qs.any (·.2 == p.2) = false := by
        rw [Bool.eq_false_iff, ne_eq, any_iff_cnt]; omega
      simp only [select, ↓reduceIte, this, Bool.false_eq_true]
      rw [select_diffKeep cs qs m hrest]
    · rename_i c hc
      have : qs.any (·.2 == p.2) = true := by rw [any_iff_cnt]; omega
      simp only [select, Bool.false_eq_true, ↓reduceIte, this]
      apply select_diffKeep cs _ _
      intro x hx
      rw [Std.HashMap.getD_insert, cnt_eraseFirst]
      by_cases hxp : x = p.2
      · subst hxp; simp; omega
      · have : (p.2 == x) = false := by simp [Ne.symm hxp]
        simp [this, hxp, hrest x hx]

theorem select_diff (xs : Array Id) (cs qs : List (Id × Id)) (m : Std.HashMap Id Nat)
    (hx : xs.toList = cs.map Prod.snd) (hm : ∀ x ∈ cs.map Prod.snd, m.getD x 0 = cnt x qs) :
    select (Native.diffKeep xs m).toList cs = mdiff cs qs := by
  rw [diffKeep_toList, hx, select_diffKeep cs qs m hm]

end
end Kairos.Model
