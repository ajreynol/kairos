module

public import Kairos.Translate.Value
import all Cpc.SmtEval
import all Cpc.SmtTyping
import all Cpc.SmtTranslate

@[expose] public section

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

def tupleName := native_string_lit "@Tuple"

/-- Prepending to a tuple translates to a constructor applied to the head
and then to each projection of the tail. Track the type after each field. -/
def prependFields (dd : SmtDatatypeDecl) (tail init : SmtType) : Nat → SmtType
  | 0 => init
  | n + 1 => __smtx_typeof_apply (prependFields dd tail init n)
      ((Value.sel tupleName dd 0 n).apply tail)

def prepend (h : SmtType) : SmtType → SmtType
  | .Datatype s (.cons s' (.sum c .null) .nil) =>
    let dd := __eo_to_smt_tuple_decl (.sum (.cons h c) .null)
    let d := SmtDatatype.sum c .null
    native_ite (native_and (native_and (native_streq s tupleName) (native_streq s' tupleName))
        (__smtx_type_wf (.Datatype tupleName dd)))
      (prependFields (__eo_to_smt_tuple_decl d) (.Datatype s (.cons s' d .nil))
        (__smtx_typeof_apply (ctorType tupleName dd 0) h) (__smtx_dt_num_sels d 0)) .None
  | _ => .None

theorem prepend_fields_eq (dd d tail f x n) :
    Value.plain (prependFields dd (__smtx_typeof tail) (__smtx_typeof (.Apply f x)) n) =
      summary (__eo_to_smt_tuple_prepend_rec dd d tail n (.Apply f x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [__eo_to_smt_tuple_prepend_rec, ← apply_summary, ← ih]
    rfl

theorem guarded (b : Bool) {T : SmtType} {s : SmtTerm}
    (h : Value.plain T = summary s) :
    Value.plain (native_ite b T .None) = summary (native_ite b s .None) := by
  cases b
  · rfl
  · exact h

theorem prepend_eq (h tail : SmtTerm) :
    Value.plain (prepend (__smtx_typeof h) (__smtx_typeof tail)) =
      summary (__eo_to_smt_tuple_prepend h (__smtx_typeof h) tail) := by
  unfold __eo_to_smt_tuple_prepend
  generalize he : __smtx_typeof tail = T
  unfold prepend
  split
  · rename_i s s' c
    rw [__eo_to_smt_tuple_prepend_of_type]
    apply guarded
    have e := prepend_fields_eq (__eo_to_smt_tuple_decl (.sum c .null)) (.sum c .null) tail
        (.DtCons tupleName (__eo_to_smt_tuple_decl (.sum (.cons (__smtx_typeof h) c) .null)) 0) h
        (__smtx_dt_num_sels (.sum c .null) 0)
    rw [he] at e
    exact e
  · rw [__eo_to_smt_tuple_prepend_of_type] <;> first | rfl | assumption

def updateFields (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat)
    (t u : SmtType) : Nat → SmtType
  | 0 => ctorType s dd i
  | k+1 => __smtx_typeof_apply (updateFields s dd i j t u k)
      (native_ite (native_nateq j k) u ((Value.sel s dd i k).apply t))

def update (sel : Value) (t u : SmtType) : SmtType :=
  match sel with
  | .sel s dd i j =>
    let n := __smtx_dt_num_sels (__smtx_dd_lookup s dd) i
    if j < n then
      __smtx_typeof_ite ((Value.tester s dd i).apply t) (updateFields s dd i j t u n) t
    else .None
  | _ => .None

def tupleSelect (T : SmtType) (idx : Option Int) : SmtType :=
  match T, idx with
  | .Datatype s (.cons s' d .nil), some n =>
    native_ite (native_and (native_and (native_streq s tupleName) (native_streq s' tupleName))
      (native_zleq 0 n)) ((Value.sel tupleName (__eo_to_smt_tuple_decl d) 0 n.toNat).apply T) .None
  | _, _ => .None

def tupleUpdate (T : SmtType) (idx : Option Int) (U : SmtType) : SmtType :=
  match T, idx with
  | .Datatype s (.cons s' d .nil), some n =>
    native_ite (native_and (native_and (native_streq s tupleName) (native_streq s' tupleName))
      (native_zleq 0 n)) (update (.sel tupleName (__eo_to_smt_tuple_decl d) 0 n.toNat) T U) .None
  | _, _ => .None

end Kairos.Translate.Direct
