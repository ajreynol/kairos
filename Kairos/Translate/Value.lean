module

public import Kairos.Translate.Copies
import all Cpc.SmtTranslate
import all Cpc.SmtTyping

@[expose] public section

/-!
What SMT translation and typing can observe about a translated argument.
Most operators need only its type. Indexed operations can inspect a literal
index, datatype operations inspect constructors and selectors, and regexp
unfolding follows the right spine of a concatenation.
-/

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

inductive Value where
  | plain (T : SmtType)
  | num (n : Int)
  | ctor (s : native_String) (dd : SmtDatatypeDecl) (i : Nat)
  | sel (s : native_String) (dd : SmtDatatypeDecl) (i j : Nat)
  | tester (s : native_String) (dd : SmtDatatypeDecl) (i : Nat)
  | concat (T left : SmtType) (right : Value)

def ctorType (s : native_String) (dd : SmtDatatypeDecl) (i : Nat) : SmtType :=
  let T := SmtType.Datatype s dd
  __smtx_typeof_guard_wf T (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) i)

@[inline] def Value.type : Value → SmtType
  | .plain T | .concat T .. => T
  | .num _ => .Int
  | .ctor s dd i => ctorType s dd i
  | .sel .. | .tester .. => .None

def Value.index : Value → Option Int
  | .num n => some n
  | _ => none

def Value.apply (f : Value) (x : SmtType) : SmtType :=
  match f with
  | .sel s dd i j =>
    let U := __smtx_ret_typeof_sel s dd i j
    __smtx_typeof_guard_wf U (__smtx_typeof_apply (.FunType (.Datatype s dd) U) x)
  | .tester s dd i =>
    let T := SmtType.Datatype s dd
    __smtx_typeof_guard (__smtx_typeof_dt_cons_rec T (__smtx_dt_resolve (__smtx_dd_lookup s dd) dd) i)
      (__smtx_typeof_apply (.FunType T .Bool) x)
  | _ => __smtx_typeof_apply f.type x

/-- Specification only. In particular even an embedded distinct or a skolem
with many bindings needs no SMT expression at runtime. -/
noncomputable def summary : SmtTerm → Value
  | .Numeral n => .num n
  | .DtCons s dd i => .ctor s dd i
  | .DtSel s dd i j => .sel s dd i j
  | .DtTester s dd i => .tester s dd i
  | s@(.re_concat a b) => .concat (__smtx_typeof s) (__smtx_typeof a) (summary b)
  | s => .plain (__smtx_typeof s)

noncomputable def val (x : Term) := summary (__eo_to_smt x)
noncomputable def ty (x : Term) := __smtx_typeof (__eo_to_smt x)

theorem type_summary (s : SmtTerm) : (summary s).type = __smtx_typeof s := by
  cases s <;> rfl

theorem apply_summary (f x : SmtTerm) :
    Value.plain ((summary f).apply (__smtx_typeof x)) = summary (.Apply f x) := by
  cases f <;> rfl

theorem type_val (x : Term) : (val x).type = ty x := type_summary _

theorem generic (f x : Term)
    (h : __eo_to_smt (.Apply f x) = .Apply (__eo_to_smt f) (__eo_to_smt x)) :
    Value.plain ((val f).apply (ty x)) = val (.Apply f x) := by
  unfold val
  rw [h]
  exact apply_summary _ _

end Kairos.Translate.Direct
