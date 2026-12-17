/-
Logos definitions that CPC has dropped but whose natives Kairos keeps, so that
the natives, their proofs and their kairos-eoc entries are ready if CPC uses the
programs again. Each is copied verbatim from the last Logos that had it, under
the same name, so the proofs in `Lists.lean` are stated as they would be
against Logos.

If CPC uses one again, Logos defines it, and this file no longer compiles
(the name is already declared). Delete the copy: the proof is then checked
against Logos's own definition, and goes through unchanged if Logos's is the
same. Nothing in the soundness theorems depends on a copy: the generated code
calls a native only for a program of the signature.
-/
import Cpc.Logos

namespace Eo

open SmtEval

set_option linter.unusedVariables false in
/-- `__eo_list_inter_rec`, multiset intersection, as Logos 7d6ace3c defined it.
CPC dropped `$eo_list_inter` in Logos 84912200. Its native is
`Kairos.Native.inter`. Logos's file sets the option too. -/
def __eo_list_inter_rec : Term -> Term -> Term
  | Term.Stuck , _  => Term.Stuck
  | _ , Term.Stuck  => Term.Stuck
  | (Term.Apply (Term.Apply f x) y), z =>
    let _v0 := (__eo_list_erase_rec z x)
    (__eo_prepend_if (__eo_not (__eo_eq _v0 z)) f x (__eo_list_inter_rec y _v0))
  | nil, z => nil

end Eo
