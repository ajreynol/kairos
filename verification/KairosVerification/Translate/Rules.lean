import Kairos.Translate.Rules

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

def testB (x : Term) : Kind → Bool
  | .term => __eo_translatable_term x
  | .sort => __eo_translatable_type x
  | .wfTerm => __eo_translatable_wf_term x
  | .wfElem => __eo_translatable_wf_elem x
  | .list => __eo_translatable_list x

def fixedB : List Kind → CArgList → Bool
  | [], .nil => true
  | k :: ks, .cons x xs => testB x k && fixedB ks xs
  | _, _ => false

def ruleB (r : CRule) (as : CArgList) : Bool :=
  match kinds r with
  | none => __eo_translatable_args as
  | some ks => fixedB ks as

/-- Check the complete table, including malformed arities, against the CPC
signature. The ordinary cases hold for a symbolic list. -/
theorem rule_eq (r : CRule) (as : CArgList) :
    ruleB r as = __eo_translatable_rule_args r as := by
  cases r <;> try rfl
  all_goals
    cases as <;> try rfl
    repeat' first
      | rfl
      | (simp only [ruleB, kinds, fixedB, testB, Bool.and_true, Bool.and_false] <;> rfl)
      | (rename_i _ rest; guard_hyp rest : CArgList; cases rest)

end Kairos.Translate.Direct
