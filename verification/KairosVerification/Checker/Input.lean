import Kairos.Checker.Input
import KairosVerification.Checker.Reference
import KairosVerification.Translate.Store

/-!
A parser can choose any sequence of calls to the builder. The resulting store
is valid by construction, including its caches. The command and assumption IDs
are checked separately. The grammar and its interpretation are outside the
theorem, just as for the checker on Logos's parsed values.
-/

namespace Kairos
open Eo Gen Checker Store

theorem Built.inv {σ : Store} (h : Built σ) : Inv sem σ := by
  induction h with
  | init => exact Inv.init sem
  | node _ hc e ih =>
    have h := intern_sim ih hc
    unfold Sim Ok at h
    rw [e] at h
    exact h.inv
  | typeOf _ ht e ih =>
    have h := allS__eo_typeof defaultFuel ih ht
    unfold Sim Ok at h
    rw [e] at h
    exact h.inv
  | nil _ ho ht e ih =>
    have h := allS__eo_nil defaultFuel ih ho ht
    unfold Sim Ok at h
    rw [e] at h
    exact h.inv

namespace Input

/-- The array readback computes the specification, including for missing IDs. -/
theorem terms_decode (σ : Store) :
    (fun i => (terms σ.nodes)[i]?.getD .Stuck) = σ.decode := by
  let P := fun (n : Nat) (ts : Array Term) =>
    ts.size = n ∧ ∀ i, ts[i]?.getD .Stuck = if i < n then σ.decode i else .Stuck
  have h : P σ.nodes.size (terms σ.nodes) := by
    apply Array.foldl_induction P
    · simp [P]
    · rintro ⟨k, hk⟩ a ⟨hs, ih⟩
      dsimp only at ih
      refine ⟨by simp [hs], fun i => ?_⟩
      simp only [Array.getElem?_push, hs]
      by_cases hi : i = k
      · subst i
        simp only [Option.getD_some, Nat.lt_succ_self, ite_true]
        rw [decode_unfold, Array.getElem?_eq_getElem hk]
        exact Node.toTerm_congr _ fun j _ => ih j
      · rw [ite_eq_right hi, ih]
        split <;> split <;> first | rfl | omega
  funext i
  rw [h.2]
  split
  · rfl
  · rename_i hi
    rw [decode_unfold, Array.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem readArgs_dec (σ : Store) (a : KArgList) : readArgs σ.decode a = a.dec σ := by
  suffices ∀ acc, readArgs.go σ.decode a acc =
      acc.foldl (fun r t => .cons t r) (a.dec σ) from this []
  induction a <;> intro acc <;> simp [readArgs.go, KArgList.dec, *]

theorem readCmds_dec (σ : Store) (cs : KCmdList) : readCmds σ.decode cs = cs.dec σ := by
  suffices ∀ acc, readCmds.go σ.decode cs acc =
      acc.foldl (fun r c => .cons c r) (cs.dec σ) from this []
  induction cs with
  | nil => intro acc; rfl
  | cons c cs ih =>
    intro acc
    cases c <;> simp [readCmds.go, ih, readCmd, KCmdList.dec, KCmd.dec, readArgs_dec]

theorem args_dec (σ : Store) (ids : List Id) (a : KArgList) :
    KArgList.dec σ (ids.foldl (fun rest i => .cons i rest) a) =
      (ids.map σ.decode).foldl logos_assumption_list_step (a.dec σ) := by
  induction ids generalizing a with
  | nil => rfl
  | cons i ids ih => simp [ih, KArgList.dec, logos_assumption_list_step]

theorem args_valid {σ : Store} (a : KArgList) : a.inBounds σ.size = true ↔ a.valid σ := by
  induction a <;> simp [KArgList.inBounds, KArgList.valid, *]

theorem cmds_valid {σ : Store} (cs : KCmdList) : cs.inBounds σ.size = true ↔ cs.valid σ := by
  induction cs with
  | nil => simp [KCmdList.inBounds, KCmdList.valid]
  | cons c cs ih =>
    cases c <;> simp [KCmdList.inBounds, KCmdList.valid, KCmd.inBounds, KCmd.valid, args_valid, ih]

/-- Every verdict on a directly built input agrees with Logos on its shared
readback. No assumption about the parser or the store is needed. -/
theorem agrees (p : Input) (b : Bool) (hv : p.verdict = some b) :
    __eo_checker_is_refutation (logos_assumption_arglist p.toLogos.assums) p.toLogos.cmds = b := by
  simp only [toLogos, terms_decode, readCmds_dec]
  unfold logos_assumption_arglist
  rw [← KArgList.dec.eq_1 p.store, ← args_dec]
  unfold verdict at hv
  dsimp only at hv
  split at hv
  · rename_i h
    simp only [Bool.and_eq_true, args_valid, cmds_valid] at h
    have hs := k_checker_is_refutation_sim defaultFuel p.built.inv h.1 h.2
    unfold SimR Ok at hs
    split at hv
    · rename_i e
      rw [e] at hs
      cases hv
      exact hs.dec.symm
    · contradiction
  · contradiction

/-- Both the direct check and the fallback decide the same conditions. -/
theorem translation_eq (p : Input) :
    p.translation = Translate.kairos_check_reference_translation
      p.toLogos.assertions p.toLogos.assums p.toLogos.cmds := by
  unfold translation
  split
  · rename_i b hb
    simp only [toLogos, terms_decode, readCmds_dec]
    exact Translate.Direct.check_ok p.built.inv (p.assertions.getD []) p.assums p.cmds b hb
  · rfl

/-- ID membership implies membership of the decoded terms. -/
theorem reference_mem (p : Input) (h : p.inReference = true) (hr : p.assertions.isSome)
    (t : Term) (ht : t ∈ p.toLogos.assums) : t ∈ p.toLogos.assertions := by
  obtain ⟨refs, he⟩ := Option.isSome_iff_exists.mp hr
  simp only [inReference, he] at h
  simp only [toLogos, he, Option.getD_some, List.mem_map] at ht ⊢
  obtain ⟨i, hi, rfl⟩ := ht
  have hc := List.all_eq_true.mp h i hi
  simp only [Std.HashSet.contains_ofList, List.contains_iff_mem] at hc
  exact ⟨i, hc, rfl⟩

end Input
end Kairos
