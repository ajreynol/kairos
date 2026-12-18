module

public import Kairos.Translate.Datatypes
import all Cpc.SmtEval
import all Cpc.SmtTyping

@[expose] public section

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

/-- Only numeral translations are legal indices. Work with their payloads. -/
def extract : Option Int → Option Int → SmtType → SmtType
  | some hi, some lo, .BitVec w =>
    let len := hi + 1 + -lo
    native_ite (native_zleq 0 lo) (native_ite (native_zlt hi w)
      (native_ite (native_zlt 0 len) (.BitVec len.toNat) .None) .None) .None
  | _, _, _ => .None

def indexed (op : UserOp1) (f i : Value) (t : SmtType) : Value := .plain <|
  match op with
  | .is => match i with
    | .ctor s dd k => (Value.tester s dd k).apply t
    | _ => .None
  | .tuple_select => tupleSelect t i.index
  | .repeat => match i.index, t with
    | some n, .BitVec w => native_ite (native_zleq 1 n) (.BitVec (n * w).toNat) .None
    | _, _ => .None
  | .zero_extend | .sign_extend => match i.index, t with
    | some n, .BitVec w => native_ite (native_zleq 0 n) (.BitVec (n + w).toNat) .None
    | _, _ => .None
  | .rotate_left | .rotate_right => match i.index, t with
    | some n, .BitVec w => native_ite (native_zleq 0 n) (.BitVec w) .None
    | _, _ => .None
  | ._at_bit => __smtx_typeof_eq (extract i.index i.index t) (.BitVec 1)
  | .re_exp => match i.index, t with
    | some n, .RegLan => native_ite (native_zleq 0 n) .RegLan .None
    | _, _ => .None
  | .int_to_bv => match i.index, t with
    | some n, .Int => native_ite (native_zleq 0 n) (.BitVec n.toNat) .None
    | _, _ => .None
  | _ => f.apply t

def indexed₂ (op : UserOp2) (f i j : Value) (t : SmtType) : Value := .plain <|
  match op with
  | .extract => extract i.index j.index t
  | .re_loop => match i.index, j.index, t with
    | some n, some m, .RegLan =>
      native_ite (native_zleq 0 n) (native_ite (native_zleq 0 m) .RegLan .None) .None
    | _, _, _ => .None
  | _ => f.apply t

def indexedBinary (op : UserOp1) (f i : Value) (t u : SmtType) : Value := .plain <|
  match op with
  | .update => update i t u
  | .tuple_update => tupleUpdate t i.index u
  | _ => f.apply u

def reComponent (s : SmtType) : Value → Nat → SmtType
  | .concat _ a b, n =>
    let split := native_ite (native_Teq s (.Seq .Char))
      (native_ite (native_Teq a .RegLan) (native_ite (native_Teq b.type .RegLan) .Int .None) .None) .None
    match n with
    | 0 => __smtx_typeof_str_substr s .Int split
    | k+1 => reComponent (__smtx_typeof_str_substr s split
        (__smtx_typeof_arith_overload_op_2 (__smtx_typeof_seq_op_1_ret s .Int) split)) b k
  | _, _ => .None

def witnessType (T : SmtType) : SmtType :=
  let len := __smtx_typeof_seq_op_1_ret (__smtx_typeof_guard_wf T T) .Int
  native_ite (native_Teq (__smtx_typeof_eq len .Int) .Bool) (__smtx_typeof_guard_wf T T) .None

end Kairos.Translate.Direct
