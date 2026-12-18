import KairosVerification.Translate.Node
import KairosVerification.Translate.Rules
import KairosVerification.Checker.Types

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval Store

/-- At a prefix of length k, missing children have precisely the semantics
of Stuck. This is also how decode treats forward and out-of-bounds IDs. -/
theorem table_eq (σ : Store) (i : Id) : get (table σ) i = spec (σ.decode i) := by
  let P := fun (k : Nat) (ts : Table) =>
    ts.size = k ∧ ∀ j, get ts j = spec (if j < k then σ.decode j else .Stuck)
  have h : P σ.nodes.size (table σ) := by
    apply Array.foldl_induction P
    · refine ⟨rfl, fun j => ?_⟩
      simp [get]
      rfl
    · rintro ⟨k, hk⟩ ts ⟨hs, ih⟩
      dsimp only at hs ih ⊢
      refine ⟨by simp [hs], fun j => ?_⟩
      simp only [get, Array.getElem?_push, hs]
      by_cases hj : j = k
      · subst j
        simp only [ite_true, Option.getD_some, Nat.lt_succ_self]
        rw [funext ih, node_eq, decode_unfold σ k, Array.getElem?_eq_getElem hk]
        rfl
      · rw [ite_eq_right hj]
        change get ts j = _
        rw [ih]
        simp only [Nat.lt_succ_iff_lt_or_eq, hj, or_false]
  rw [h.2]
  split
  · rfl
  · rename_i hi
    rw [decode_unfold, Array.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem has_eq (σ : Store) (i) : has (table σ) i = hasB {} (σ.decode i) := by
  simp only [has, table_eq, spec, info_type, ty, hasB, (tyOf _ _).2]

theorem test_eq (σ : Store) (i k) : test (table σ) i k = testB (σ.decode i) k := by
  cases k <;> simp only [test, testB, has_eq, table_eq, spec, info_type, info_list, listB_eq,
    ← hasB_eq {}, ← wfTermB_eq {}, ← wfElemB_eq {}, hasB, wfTermB, wfElemB, (tyOf _ _).2, ty]
  all_goals rfl

theorem args_eq (σ : Store) (a) : args (table σ) a = __eo_translatable_args (a.dec σ) := by
  rw [← argsB_eq {}]
  induction a <;> simp only [args, argsB, KArgList.dec, has_eq, *]

theorem fixed_eq (σ : Store) (ks a) : fixed (table σ) ks a = fixedB ks (a.dec σ) := by
  induction ks generalizing a <;> cases a <;> simp only [fixed, fixedB, KArgList.dec, test_eq, *]

theorem cmd_eq (σ : Store) (c) : cmd (table σ) c = cmdB {} (c.dec σ) := by
  cases c with
  | assume_push i => exact has_eq σ i
  | step r a p =>
    simp only [cmd, KCmd.dec, cmdB, hasB_eq, listB_eq, wfTermB_eq, wfElemB_eq, argsB_eq,
      ruleArgsOpen.eq, ← rule_eq, ruleB]
    cases kinds r
    · exact args_eq σ a
    · exact fixed_eq σ _ a
  | step_pop | check_proven => rfl

theorem cmds_eq (σ : Store) (cs) : cmds (table σ) cs = cmdsB {} (cs.dec σ) := by
  induction cs <;> simp only [cmds, cmdsB, KCmdList.dec, cmd_eq, *]

/-- No well-formedness premise is needed, even for invalid root IDs. -/
theorem check_eq (σ : Store) (refs assums : List Id) (cs : KCmdList) :
    check σ refs assums cs =
      kairos_check_reference_translation (refs.map σ.decode) (assums.map σ.decode) (cs.dec σ) := by
  rw [kairos_check_reference_translation_eq]
  have ht : hasB {} = fun t => decide (eoHasSmtTranslation t) :=
    funext fun t => Bool.eq_iff_iff.mpr ((hasB_iff {} t).trans decide_eq_true_iff.symm)
  unfold logos_check_translatableAssumptionList logos_check_cmdListTranslationOk
  rw [← ht, ← cmdsB_eq {}]
  simp only [check, List.all_map, Function.comp_def, table_eq, spec, info_type, ty, cmds_eq,
    show has (table σ) = fun i => hasB {} (σ.decode i) from funext (has_eq σ)]

end Kairos.Translate.Direct
