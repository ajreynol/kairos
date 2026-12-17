/-
When the checker accepts and the translation checks pass, the parsed
assumptions are unsatisfiable. With a reference, the conclusion concerns
its assertions. `correct___kairos_input` covers the executable's checks on
the parser's store. `correct___kairos_check` and `correct___kairos_check_reference`
cover the API on Logos values. Both paths use Logos's soundness theorem
(`correct___eo_is_refutation`) and translation lemmas (`Cpc/ApiChecks.lean`).

This is the only module here that needs Logos's proofs and Mathlib.
Build it against Logos's published proof build (scripts/get-logos-proofs.sh).
-/
import KairosVerification.Checker.Api
import KairosVerification.Checker.Reference
import KairosVerification.Checker.Input
import Kairos.Translate.Check
import Cpc.Proofs.Checker
import Cpc.Proofs.Common
import Cpc.Proofs.ModelEval
import Cpc.ApiChecks

namespace Kairos.Soundness
open Eo Kairos Kairos.Checker SmtEval Smtm

/-- **Kairos is sound.** If Kairos's checker accepts the assumptions `F` and
the commands `C`, the assumptions are unsatisfiable, provided they are in the
fragment Logos's theorem covers (its two translation hypotheses). This is
Logos's `correct___eo_is_refutation`, with Kairos's checker in place of
Logos's. -/
theorem correct___kairos_is_refutation (F : CArgList) (C : CCmdList) :
    TranslatableAssumptionList F ->
    CmdListTranslationOk C ->
    kairos_checker_is_refutation F C = true ->
    eo_satisfiability (argListAssumes F) false :=
  fun htr hok h =>
    correct___eo_is_refutation F C htr hok (eo_is_refutation.intro F C (kairos_refines_logos F C h))

/-- On Logos inputs, Kairos's verdict `some true` is acceptance. -/
theorem accepts_of_verdict {F : CArgList} {C : CCmdList}
    (h : kairos_checker_verdict F C = some true) : kairos_checker_is_refutation F C = true := by
  simp [kairos_checker_is_refutation_eq_verdict, h]

/-- **Soundness on parsed Logos terms.** The assumptions are unsatisfiable
when the checker accepts and the translation checks pass. -/
theorem correct___kairos_check (assums : List Term) (cmds : CCmdList)
    (hK : kairos_checker_verdict (logos_assumption_arglist assums) cmds = some true)
    (hT : Kairos.Translate.kairos_check_translation assums cmds = true) :
    eo_satisfiability (argListAssumes (logos_assumption_arglist assums)) false := by
  rw [Kairos.Translate.kairos_check_translation_eq, Bool.and_eq_true] at hT
  exact correct___kairos_is_refutation _ _
    (translatableAssumptionList_of_check _ hT.1) (cmdListTranslationOk_of_check _ hT.2)
    (accepts_of_verdict hK)

/-! ## Checking against a reference input

With `--reference`, the conclusion is about the reference's assertions. If the
proof's assumptions are unsatisfiable, every assumption is an assertion
(`Input.reference_mem` or `kairos_in_reference_sound`), and every assertion is Boolean,
then the assertions are unsatisfiable: in a model where the conjunction of the
assumptions is `false`, one assumption is `false`, so the conjunction of the
assertions, a conjunction of Booleans with that conjunct, is `false` too. -/

/-- The conjunction of an argument list, evaluated. -/
noncomputable abbrev evalConj (M : SmtModel) (X : CArgList) : SmtValue :=
  __smtx_model_eval M (__eo_to_smt (argListAssumes X))

theorem evalConj_nil (M : SmtModel) : evalConj M .nil = SmtValue.Boolean true := by
  show __smtx_model_eval M (SmtTerm.Boolean true) = _
  exact RuleProofs.model_eval_boolean_eq M true

theorem evalConj_cons (M : SmtModel) (a : Term) (r : CArgList) :
    evalConj M (.cons a r) =
      __smtx_model_eval_and (__smtx_model_eval M (__eo_to_smt a)) (evalConj M r) := by
  show __smtx_model_eval M (SmtTerm.and (__eo_to_smt a) (__eo_to_smt (argListAssumes r))) = _
  exact RuleProofs.model_eval_and_eq M _ _

theorem and_eq_false {v w : SmtValue} (h : __smtx_model_eval_and v w = SmtValue.Boolean false) :
    ∃ x y, v = SmtValue.Boolean x ∧ w = SmtValue.Boolean y ∧ native_and x y = false := by
  unfold __smtx_model_eval_and at h
  split at h
  · refine ⟨_, _, rfl, rfl, ?_⟩
    injection h
  · cases h

/-- A conjunction that is `false` has a conjunct that is `false`. -/
theorem false_conjunct (M : SmtModel) :
    ∀ X : CArgList, evalConj M X = SmtValue.Boolean false →
      ∃ a, CArgList.Mem a X ∧ __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean false
  | .nil, h => by rw [evalConj_nil] at h; cases h
  | .cons a r, h => by
    rw [evalConj_cons] at h
    obtain ⟨x, y, hx, hy, hxy⟩ := and_eq_false h
    cases x with
    | false => exact ⟨a, Or.inl rfl, hx⟩
    | true =>
      cases y with
      | false =>
        obtain ⟨b, hb, he⟩ := false_conjunct M r hy
        exact ⟨b, Or.inr hb, he⟩
      | true => exact absurd hxy (by decide)

/-- A conjunction of Booleans is a Boolean. -/
theorem conj_bool (M : SmtModel) :
    ∀ X : CArgList,
      (∀ a, CArgList.Mem a X → ∃ b, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean b) →
      ∃ b, evalConj M X = SmtValue.Boolean b
  | .nil, _ => ⟨true, evalConj_nil M⟩
  | .cons a r, hB => by
    obtain ⟨b1, hb1⟩ := hB a (Or.inl rfl)
    obtain ⟨b2, hb2⟩ := conj_bool M r (fun x hx => hB x (Or.inr hx))
    exact ⟨native_and b1 b2, by rw [evalConj_cons, hb1, hb2]; rfl⟩

/-- A conjunction of Booleans with a conjunct that is `false` is `false`. -/
theorem conj_false (M : SmtModel) :
    ∀ X : CArgList,
      (∀ a, CArgList.Mem a X → ∃ b, __smtx_model_eval M (__eo_to_smt a) = SmtValue.Boolean b) →
      ∀ c, CArgList.Mem c X → __smtx_model_eval M (__eo_to_smt c) = SmtValue.Boolean false →
      evalConj M X = SmtValue.Boolean false
  | .nil, _, c, hc, _ => (hc : False).elim
  | .cons a r, hB, c, hc, hf => by
    rw [evalConj_cons]
    obtain ⟨b, hb⟩ := hB a (Or.inl rfl)
    obtain ⟨b', hb'⟩ := conj_bool M r (fun x hx => hB x (Or.inr hx))
    rw [hb, hb']
    rcases (hc : c = a ∨ CArgList.Mem c r) with h | h
    · subst h
      rw [hf] at hb
      cases hb
      rfl
    · have hr := conj_false M r (fun x hx => hB x (Or.inr hx)) c h hf
      rw [hb'] at hr
      cases hr
      cases b <;> rfl

private theorem unsat_of_subset (assertions assums : List Term)
    (hA : assertions.all (fun a => __smtx_typeof (__eo_to_smt a) == SmtType.Bool) = true)
    (hR : ∀ t ∈ assums, t ∈ assertions)
    (hUnsat : eo_satisfiability (argListAssumes (logos_assumption_arglist assums)) false) :
    eo_satisfiability (argListAssumes (logos_assumption_arglist assertions)) false := by
  unfold eo_satisfiability at hUnsat ⊢
  cases hUnsat with
  | intro_false hAll =>
    refine smt_satisfiability.intro_false _ fun M hM => ?_
    obtain ⟨c, hc, hf⟩ := false_conjunct M _ (hAll M hM)
    have hc' := (mem_logos_assumption_arglist c _).mpr
      (hR c ((mem_logos_assumption_arglist c _).mp hc))
    refine conj_false M _ (fun a ha => ?_) c hc' hf
    have ha' := (mem_logos_assumption_arglist a _).mp ha
    exact RuleProofs.eo_eval_is_boolean_of_has_bool_type M hM a
      (by unfold RuleProofs.eo_has_bool_type; simpa using List.all_eq_true.mp hA a ha')

/-- Soundness on parsed Logos terms with a reference input. -/
theorem correct___kairos_check_reference (assertions assums : List Term) (cmds : CCmdList)
    (hR : kairos_in_reference assertions assums = true)
    (hK : kairos_checker_verdict (logos_assumption_arglist assums) cmds = some true)
    (hT : Kairos.Translate.kairos_check_reference_translation assertions assums cmds = true) :
    eo_satisfiability (argListAssumes (logos_assumption_arglist assertions)) false := by
  rw [Kairos.Translate.kairos_check_reference_translation_eq, Bool.and_eq_true,
    Bool.and_eq_true] at hT
  obtain ⟨⟨hA, hF⟩, hC⟩ := hT
  have hUnsat := correct___kairos_is_refutation _ _
    (translatableAssumptionList_of_check _ hF) (cmdListTranslationOk_of_check _ hC)
    (accepts_of_verdict hK)
  exact unsat_of_subset assertions assums hA (kairos_in_reference_sound _ _ hR) hUnsat

/-- The executable's checks on an input built directly in the store. For
`--reference` the conclusion concerns the assertions, otherwise the assumptions.
The parser need not be trusted to establish the store invariant. -/
theorem correct___kairos_input (p : Input) (hR : p.inReference = true)
    (hK : p.verdict = some true) (hT : p.translation = true) :
    eo_satisfiability (logos_assumption_term
      (if p.assertions.isSome then p.toLogos.assertions else p.toLogos.assums)) false := by
  unfold Input.translation at hT
  rw [Translate.kairos_check_reference_translation_eq, Bool.and_eq_true, Bool.and_eq_true] at hT
  obtain ⟨⟨hA, hF⟩, hC⟩ := hT
  have hUnsat := correct___eo_is_refutation _ _
    (translatableAssumptionList_of_check _ hF) (cmdListTranslationOk_of_check _ hC)
    (eo_is_refutation.intro _ _ (p.agrees true hK))
  split
  · rename_i hr
    exact unsat_of_subset _ _ hA (p.reference_mem hR hr) hUnsat
  · exact hUnsat

end Kairos.Soundness
