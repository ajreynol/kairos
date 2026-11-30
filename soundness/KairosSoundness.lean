/-
Kairos is sound: if its checker accepts a refutation, the assumptions are
unsatisfiable. This composes Kairos's refinement theorem
(`Kairos.Checker.kairos_refines_logos`, in ../verification) with Logos's
soundness theorem (`correct___eo_is_refutation`, in Logos's verification
project), and, for what the `kairos` executable checks, Kairos's translation
check (`Kairos.Translate.kairos_check_translation_eq`) with Logos's lemmas on
its two translation checks (`Cpc/ApiChecks.lean`). Nothing else is proved here.

Not built by CI: it needs Logos's verification project and Mathlib.
-/
import KairosVerification
import Kairos.Translate.Check
import Cpc.Proofs.Checker
import Cpc.ApiChecks

namespace Kairos.Soundness
open Eo Kairos Kairos.Checker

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

/-- **What the `kairos` executable reports as `correct` is unsatisfiable.** It
reports `correct` when Kairos's checker accepts the parsed assumptions `assums`
and commands `cmds`, and Kairos's translation check accepts them
(`KairosMain.lean`); then the assumptions are unsatisfiable. -/
theorem correct___kairos_check (assums : List Term) (cmds : CCmdList)
    (hK : kairos_checker_is_refutation (logos_assumption_arglist assums) cmds = true)
    (hT : Kairos.Translate.kairos_check_translation assums cmds = true) :
    eo_satisfiability (argListAssumes (logos_assumption_arglist assums)) false := by
  rw [Kairos.Translate.kairos_check_translation_eq, Bool.and_eq_true] at hT
  exact correct___kairos_is_refutation _ _
    (translatableAssumptionList_of_check _ hT.1) (cmdListTranslationOk_of_check _ hT.2) hK

end Kairos.Soundness
