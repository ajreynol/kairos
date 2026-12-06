/-
Reference checking, syntactically: if `kairos_in_reference` accepts, every
assumption of the proof is one of the assertions of its reference
(`kairos_in_reference_sound`). That the assertions are then unsatisfiable is a
statement about SMT models, which are defined in Logos's verification project,
so it is proved in KairosVerification/Soundness.lean
(`correct___kairos_check_reference`), with Logos's proofs.
-/
import Kairos.Checker.Reference
import Kairos.Translate.Check
import KairosVerification.Checker.Api

set_option linter.unusedVariables false

namespace Kairos.Checker
open Eo Kairos Store Kairos.Gen

/-! ## Membership by id -/

theorem dec_ids {σ : Store} :
    ∀ (as : KArgList) (L : List Term), as.dec σ = argsOfList L → as.ids.map σ.decode = L
  | .nil, [], _ => rfl
  | .nil, _ :: _, h => by simp [KArgList.dec, argsOfList] at h
  | .cons a r, [], h => by simp [KArgList.dec, argsOfList] at h
  | .cons a r, t :: ts, h => by
    simp only [KArgList.dec, argsOfList, CArgList.cons.injEq] at h
    simp [KArgList.ids, h.1, dec_ids r ts h.2]

/-- **Reference checking is sound, syntactically.** If `kairos_in_reference`
accepts, every assumption is one of the assertions. -/
theorem kairos_in_reference_sound (assertions assums : List Term)
    (h : kairos_in_reference assertions assums = true) :
    ∀ t ∈ assums, t ∈ assertions := by
  unfold kairos_in_reference at h
  generalize sharedArgs _ _ _ _ = S at h
  obtain ⟨as, σ, e, _⟩ := S
  have hsim := internArgs_sim (argsOfList (assertions ++ assums)) (Inv.init sem)
  unfold SimR Ok at hsim
  rw [e] at hsim
  have hmap := dec_ids as _ hsim.dec
  have hA : (as.ids.take assertions.length).map σ.decode = assertions := by
    rw [List.map_take, hmap]; simp
  have hF : (as.ids.drop assertions.length).map σ.decode = assums := by
    rw [List.map_drop, hmap]; simp
  intro t ht
  rw [← hF, List.mem_map] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  have hc := List.all_eq_true.mp h i hi
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
  rw [← hA]
  exact List.mem_map_of_mem hc

/-! ## Argument lists -/

/-- Membership in an argument list. -/
def CArgList.Mem (t : Term) : CArgList → Prop
  | .nil => False
  | .cons a r => t = a ∨ CArgList.Mem t r

theorem mem_assumption_arglist (t : Term) :
    ∀ (L : List Term) (acc : CArgList),
      CArgList.Mem t (L.foldl logos_assumption_list_step acc) ↔ t ∈ L ∨ CArgList.Mem t acc
  | [], acc => by simp
  | a :: L, acc => by
    rw [List.foldl_cons, mem_assumption_arglist t L]
    simp only [logos_assumption_list_step, CArgList.Mem, List.mem_cons, or_assoc]
    exact or_left_comm

theorem mem_logos_assumption_arglist (t : Term) (L : List Term) :
    CArgList.Mem t (logos_assumption_arglist L) ↔ t ∈ L := by
  unfold logos_assumption_arglist
  rw [mem_assumption_arglist]
  simp [CArgList.Mem]

/-- `kairos_in_reference_sound`, on the argument lists the checker and the
theorem take. -/
theorem kairos_in_reference_mem (assertions assums : List Term)
    (h : kairos_in_reference assertions assums = true) (t : Term)
    (ht : CArgList.Mem t (logos_assumption_arglist assums)) :
    CArgList.Mem t (logos_assumption_arglist assertions) :=
  (mem_logos_assumption_arglist t _).mpr
    (kairos_in_reference_sound _ _ h t ((mem_logos_assumption_arglist t _).mp ht))

end Kairos.Checker
