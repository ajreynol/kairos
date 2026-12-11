/-
One-level copies of Logos's translation to SMT-LIB (`__eo_to_smt`) and its
typing (`__smtx_typeof`), and of the helpers through which they call each
other, with every such call made a parameter (`derive_open`,
`Kairos/Translate/Open.lean`). Each copy `X` comes with `X.eq`: given Logos's
own functions for the parameters, it is Logos's function.

`derive_open` also checks that nothing else in a copy reaches `__eo_to_smt` or
`__smtx_typeof`, so `Kairos/Translate/Check.lean`, which passes memoized
versions for the parameters, never walks a term as a tree.

Unfolding `__eo_to_smt` takes Lean a while, beyond the default heartbeat limit;
the lakefile raises it.
-/
module

public meta import Kairos.Translate.Open
public import Cpc.CmdTranslation

@[expose] public section

namespace Kairos.Translate
open Eo Smtm

/-! ## Typing -/

derive_open typeofOpen := __smtx_typeof with __smtx_typeof, __smtx_typeof_bindings
derive_open bindingsOpen := __smtx_typeof_bindings with __smtx_typeof, __smtx_typeof_bindings

/-! ## Translation -/

derive_open toSmtOpen := __eo_to_smt with
  __eo_to_smt, __smtx_typeof, __eo_to_smt_distinct, __eo_to_smt_typed_list_elem_type,
  __eo_to_smt_tuple_prepend
derive_open distinctOpen := __eo_to_smt_distinct with
  __eo_to_smt, __eo_to_smt_distinct_pairs, __eo_to_smt_distinct
derive_open pairsOpen := __eo_to_smt_distinct_pairs with
  __eo_to_smt, __eo_to_smt_distinct_pairs
derive_open elemTypeOpen := __eo_to_smt_typed_list_elem_type with
  __eo_to_smt, __smtx_typeof, __eo_to_smt_typed_list_elem_type
derive_open prependOpen := __eo_to_smt_tuple_prepend with __smtx_typeof

/-! ## The per-rule side conditions

What a step asks of its arguments (`Cpc/CmdTranslation.lean`), with each check
of an argument that translates or types it made a parameter, for the memo. -/

derive_open ruleArgsOpen := __eo_translatable_rule_args with
  __eo_translatable_term, __eo_translatable_list, __eo_translatable_wf_term,
  __eo_translatable_wf_elem, __eo_translatable_args

end Kairos.Translate
