module

public import Kairos.Translate.Operators
public import Kairos.Translate.Indexed
public import Kairos.Checker.Types

@[expose] public section

/-!
A single pass in store order. In addition to typing the translated value and
sort, remember just the syntactic information consumed by parent nodes. A
partial application can become a builtin even when it has no SMT type itself.
-/

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

inductive Extra where
  | other
  | string
  | numeral (n : Int)
  | var (T : SmtType)
  | list (ok : Bool) (vs : Binders)
  | elements (T : SmtType)

structure Info where
  value : Value := .plain .None
  sort : SmtType := .None
  extra : Extra := .other

namespace Info

def type (a : Info) := a.value.type

def variableSort (a : Info) : Option SmtType := match a.extra with
  | .var t => some t
  | _ => none

def vars (a : Info) : Binders := match a.extra with
  | .list _ vs => vs
  | _ => .invalid

def list (a : Info) : Bool := match a.extra with
  | .list b _ => b
  | _ => false

def elements (a : Info) : SmtType := match a.extra with
  | .elements t => t
  | _ => .None

def nat (a : Info) : Option Nat := match a.extra with
  | .numeral n => if native_zleq 0 n then some n.toNat else none
  | _ => none

end Info

/-- The longest builtin in the translation has four arguments. -/
inductive Head where
  | other
  | op (o : UserOp)
  | idx (o : UserOp1) (i : Value)
  | idx₂ (o : UserOp2) (i j : Value)
  | funType
  | cons
  | one (o : UserOp) (x : Info)
  | idxArg (o : UserOp1) (i : Value) (x : SmtType)
  | domain (t : SmtType)
  | first (x : Info)
  | two (o : UserOp) (x y : SmtType) (vs : Binders)
  | three (o : UserOp) (x y z : SmtType)

structure Entry extends Info where
  head : Head := .other

def oneSort (op : UserOp) (a : Info) : SmtType :=
  match op with
  | .BitVec => match a.nat with
    | some n => .BitVec n
    | none => .None
  | .Seq => __smtx_typeof_guard a.sort (.Seq a.sort)
  | .Set => __smtx_typeof_guard a.sort (.Set a.sort)
  | _ => .None

def twoSort (op : UserOp) (t u : SmtType) : SmtType :=
  match op with
  | .Array => __smtx_typeof_guard t (__smtx_typeof_guard u (.Map t u))
  | .Tuple =>
    let v := __eo_to_smt_type_tuple t u
    native_ite (__smtx_type_wf v) v .None
  | _ => .None

def app (f : Entry) (a : Info) : Entry :=
  match f.head with
  | .op op =>
    { head := .one op a
      value := (unary op).val f.value a.type a.elements
      sort := oneSort op a
      extra := if op == ._at__at_TypedList_nil then
        .elements (native_ite (__smtx_type_wf a.sort) a.sort .None) else .other }
  | .one op x =>
    { head := .two op x.type a.type x.vars
      value := (binary op).val f.value x.type a.type a.value x.vars
      sort := twoSort op x.sort a.sort
      extra := if op == ._at__at_TypedList_cons then
        .elements (native_ite (native_Teq x.type a.elements) x.type .None) else .other }
  | .two op x y _ => { head := .three op x y a.type, value := (ternary op).val f.value x y a.type }
  | .three op w x y => { value := (quaternary op).val f.value w x y a.type }
  | .idx op i => { head := .idxArg op i a.type, value := indexed op f.value i a.type }
  | .idx₂ op i j => { value := indexed₂ op f.value i j a.type }
  | .idxArg op i t => { value := indexedBinary op f.value i t a.type }
  | .funType => { head := .domain a.sort }
  | .domain t => { sort := __smtx_typeof_guard t (__smtx_typeof_guard a.sort (.FunType t a.sort)) }
  | .cons => { head := .first a }
  | .first x => { extra := .list (x.type != .None && a.list) (.add x.variableSort a.vars) }
  | .other => { value := .plain (f.value.apply a.type) }

def consSort (get : Id → SmtType) : List Id → SmtDatatypeCons
  | [] => .unit
  | t :: c => .cons (get t) (consSort get c)

def datatype (get : Id → SmtType) : List (List Id) → SmtDatatype
  | [] => .null
  | c :: d => .sum (consSort get c) (datatype get d)

def declaration (get : Id → SmtType) : KDecl → SmtDatatypeDecl
  | [] => .nil
  | (s, d) :: dd => .cons s (datatype get d) (declaration get dd)

def opSort : UserOp → SmtType
  | .Int => .Int
  | .Real => .Real
  | .Char => .Char
  | .RegLan => .RegLan
  | .UnitTuple => .Datatype tupleName (__eo_to_smt_tuple_decl (.sum .unit .null))
  | _ => .None

def opValue : UserOp → Value
  | .re_allchar | .re_none | .re_all => .plain .RegLan
  | .tuple_unit => .ctor tupleName (__eo_to_smt_tuple_decl (.sum .unit .null)) 0
  | _ => .plain .None

def op₁ : UserOp1 → SmtType → SmtType
  | .seq_empty, .Seq t => __smtx_typeof_guard_wf (.Seq t) (.Seq t)
  | .set_empty, .Set t => __smtx_typeof_guard_wf (.Set t) (.Set t)
  | _, _ => .None

def op₂ (o : UserOp2) (i j : Entry) : SmtType :=
  match o with
  | ._at_const => if i.nat.isSome then __smtx_typeof_guard_wf j.sort j.sort else .None
  | ._at_quantifiers_skolemize => match i.head, j.nat with
    | .two .forall _ body vs, some n => vs.skolem (negType body) n
    | _, _ => .None
  | _ => .None

def op₃ (o : UserOp3) (i j k : Info) : SmtType :=
  match o, k.nat with
  | ._at_re_unfold_pos_component, some n => reComponent i.type j.value n
  | ._at_witness_string_length, some _ => if j.nat.isSome then witnessType i.sort else .None
  | _, none => .None

def node (get : Id → Entry) : Node → Entry
  | .Apply f x => app (get f) (get x).toInfo
  | .Boolean _ => { value := .plain .Bool }
  | .Numeral n => { value := .num n, extra := .numeral n }
  | .Rational _ => { value := .plain .Real }
  | .String s => { value := .plain (native_ite (native_string_valid s) (.Seq .Char) .None), extra := .string }
  | .Binary w v => { value := .plain (native_ite
      (native_and (native_zleq 0 w) (native_zeq v (native_mod_total v (native_int_pow2 w))))
      (.BitVec (native_int_to_nat w)) .None) }
  | .Bool => { sort := .Bool }
  | .UOp o => { head := .op o, value := opValue o, sort := opSort o }
  | .UOp1 o i => { head := .idx o (get i).value, value := .plain (op₁ o (get i).sort) }
  | .UOp2 o i j => { head := .idx₂ o (get i).value (get j).value, value := .plain (op₂ o (get i) (get j)) }
  | .UOp3 o i j k => { value := .plain (op₃ o (get i).toInfo (get j).toInfo (get k).toInfo) }
  | .USort i => { sort := .USort i }
  | .FunType => { head := .funType }
  | .__eo_List_cons => { head := .cons }
  | .__eo_List_nil => { extra := .list true .nil }
  | .UConst _ i => { value := .plain (__smtx_typeof_guard_wf (get i).sort (get i).sort) }
  | .Var s i => match (get s).extra with
    | .string => { value := .plain (__smtx_typeof_guard_wf (get i).sort (get i).sort), extra := .var (get i).sort }
    | _ => {}
  | .DtcAppType i j =>
    let t := (get i).sort
    let u := (get j).sort
    { sort := __smtx_typeof_guard t (__smtx_typeof_guard u (.DtcAppType t u)) }
  | .DatatypeType s dd => if __eo_to_smt_reserved_datatype_name s then {} else
      { sort := .Datatype s (declaration (fun id => (get id).sort) dd) }
  | .DatatypeTypeRef s => if __eo_to_smt_reserved_datatype_name s then {} else { sort := .TypeRef s }
  | .DtCons s dd i => if __eo_to_smt_reserved_datatype_name s then {} else
      { value := .ctor s (declaration (fun id => (get id).sort) dd) i }
  | .DtSel s dd i j => if __eo_to_smt_reserved_datatype_name s then {} else
      { value := .sel s (declaration (fun id => (get id).sort) dd) i j }
  | _ => {}

abbrev Table := Array Entry

@[inline] def get (ts : Table) (i : Id) : Entry := ts[i]?.getD {}

def table (σ : Store) : Table :=
  σ.nodes.foldl (fun ts n => ts.push (node (get ts) n)) (Array.emptyWithCapacity σ.size)

end Kairos.Translate.Direct
