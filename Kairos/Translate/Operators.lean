module

public import Kairos.Translate.Copies
import all Kairos.Translate.Copies
public meta import Kairos.Translate.Derive
import all Cpc.SmtTranslate
import all Cpc.SmtTyping

public section

namespace Kairos.Translate.Direct
open Eo Smtm

@[expose] noncomputable def ty (t : Term) : SmtType := __smtx_typeof (__eo_to_smt t)

theorem folded (t : Term) :
    typeofOpen __smtx_typeof __smtx_typeof_bindings
      (toSmtOpen __eo_to_smt __smtx_typeof __eo_to_smt_distinct
        __eo_to_smt_typed_list_elem_type __eo_to_smt_tuple_prepend t) = ty t := by
  rw [typeofOpen.eq, toSmtOpen.eq]
  rfl

def unary (op : UserOp) :
    Option { f : SmtType → SmtType // ∀ x, f (ty x) = ty (.Apply (.UOp op) x) } := by
  cases op <;> derive_type folded

def binary (op : UserOp) :
    Option { f : SmtType → SmtType → SmtType //
      ∀ x y, f (ty x) (ty y) = ty (.Apply (.Apply (.UOp op) x) y) } := by
  cases op <;> derive_type folded

def ternary (op : UserOp) :
    Option { f : SmtType → SmtType → SmtType → SmtType //
      ∀ x y z, f (ty x) (ty y) (ty z) = ty (.Apply (.Apply (.Apply (.UOp op) x) y) z) } := by
  cases op <;> derive_type folded

/-- Indexed operators may inspect the value of an index. -/
def indexed (op : UserOp1) :
    Option { f : SmtTerm → SmtType → SmtType //
      ∀ i x, f (__eo_to_smt i) (ty x) = ty (.Apply (.UOp1 op i) x) } := by
  cases op <;> derive_type folded

def indexed₂ (op : UserOp2) :
    Option { f : SmtTerm → SmtTerm → SmtType → SmtType //
      ∀ i j x, f (__eo_to_smt i) (__eo_to_smt j) (ty x) = ty (.Apply (.UOp2 op i j) x) } := by
  cases op <;> derive_type folded

/-- Check at build time which rules simply require all arguments to translate.
The rule table itself stays in the pinned Logos signature. -/
def ordinary (r : CRule) :
    {b : Bool // b = true → ∀ as, __eo_translatable_rule_args r as = __eo_translatable_args as} := by
  cases r <;> first | exact ⟨true, fun _ _ => rfl⟩ | exact ⟨false, by simp⟩

#guard (ordinary .refl).val
#guard !(ordinary .instantiate).val
#guard (indexed .int_to_bv).isSome
#guard (indexed₂ .extract).isSome
#guard (unary .not).isSome
#guard (binary .plus).isSome
#guard (ternary .ite).isSome

end Kairos.Translate.Direct
