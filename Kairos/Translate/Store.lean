module

public import Kairos.Translate.Operators
public import Kairos.Checker.Types

@[expose] public section

/-!
Check translation conditions using one entry per parser ID. Entries describe
the type of a translated value, a sort, or a list. An unknown entry matters
only if a check needs it. In particular, partially applied operators and
intermediate results of parser programs need no translation.
-/

namespace Kairos.Translate.Direct
open Eo Smtm SmtEval

/-- A known `SmtType.None` is a definite translation failure. `unknown`
requests the full translation procedure if this node is needed. -/
inductive Entry where
  | unknown
  | value (T : SmtType)
  /-- A declared constant, variable or an application headed by one. -/
  | symbol (T : SmtType)
  | sort (T : SmtType)
  | list (ok : Bool)
  | elements (T : SmtType)

abbrev Table := Array Entry

@[inline] def raw (ts : Table) (i : Id) : Entry := ts[i]?.getD .unknown

@[inline] def get (ts : Table) (i : Id) : Entry :=
  match raw ts i with
  | .symbol t => .value t
  | v => v

def one (op : UserOp) (x : Entry) : Entry :=
  match op, x with
  | .Seq, .sort t => .sort (__smtx_typeof_guard t (.Seq t))
  | .Set, .sort t => .sort (__smtx_typeof_guard t (.Set t))
  | ._at__at_TypedList_nil, .sort t => .elements (native_ite (__smtx_type_wf t) t .None)
  | .distinct, .elements t => .value (native_ite (native_Teq t .None) .None .Bool)
  | op, .value t => match unary op with
    | some f => .value (f.val t)
    | none => .unknown
  | _, _ => .unknown

def two (op : UserOp) (x y : Entry) : Entry :=
  match op, x, y with
  | .Array, .sort t, .sort u => .sort (__smtx_typeof_guard t (__smtx_typeof_guard u (.Map t u)))
  | ._at__at_TypedList_cons, .value t, .elements u =>
    .elements (native_ite (native_Teq t u) t .None)
  | op, .value t, .value u => match binary op with
    | some f => .value (f.val t u)
    | none => .unknown
  | _, _, _ => .unknown

def three (op : UserOp) (x y z : Entry) : Entry :=
  match ternary op, x, y, z with
  | some f, .value t, .value u, .value v => .value (f.val t u v)
  | _, _, _, _ => .unknown

def builtin (σ : Store) (ts : Table) (f x : Id) : Entry :=
  match σ.view f with
  | .UOp .BitVec =>
    match σ.view x with
    | .Numeral w => .sort (native_ite (native_zleq 0 w) (.BitVec (native_int_to_nat w)) .None)
    | _ => .unknown
  | .UOp op => one op (get ts x)
  | .UOp1 op i =>
    match indexed op, σ.view i, get ts x with
    | some k, .Numeral n, .value t => .value (k.val (.Numeral n) t)
    | _, _, _ => .unknown
  | .UOp2 op i j =>
    match indexed₂ op, σ.view i, σ.view j, get ts x with
    | some k, .Numeral n, .Numeral m, .value t => .value (k.val (.Numeral n) (.Numeral m) t)
    | _, _, _, _ => .unknown
  | .Apply g y =>
    match σ.view g with
    | .UOp op => two op (get ts y) (get ts x)
    | .Apply h z =>
      match σ.view h with
      | .UOp op => three op (get ts z) (get ts y) (get ts x)
      | _ => .unknown
    | .FunType =>
      match get ts y, get ts x with
      | .sort t, .sort u => .sort (__smtx_typeof_guard t (__smtx_typeof_guard u (.FunType t u)))
      | _, _ => .unknown
    | .__eo_List_cons =>
      match get ts y, get ts x with
      | .value t, .list b => .list (t != SmtType.None && b)
      | _, _ => .unknown
    | _ => .unknown
  | _ => .unknown

def app (σ : Store) (ts : Table) (f x : Id) : Entry :=
  match raw ts f with
  | .symbol t =>
    match get ts x with
    | .value u => .symbol (__smtx_typeof_apply t u)
    | _ => .unknown
  | _ => builtin σ ts f x

def node (σ : Store) (ts : Table) : Node → Entry
  | .Apply f x => app σ ts f x
  | .Boolean _ => .value .Bool
  | .Numeral _ => .value .Int
  | .Rational _ => .value .Real
  | .String s => .value (native_ite (native_string_valid s) (.Seq .Char) .None)
  | .Binary w v => .value (native_ite
      (native_and (native_zleq 0 w) (native_zeq v (native_mod_total v (native_int_pow2 w))))
      (.BitVec (native_int_to_nat w)) .None)
  | .Bool => .sort .Bool
  | .UOp .Int => .sort .Int
  | .UOp .Real => .sort .Real
  | .UOp .Char => .sort .Char
  | .UOp .RegLan => .sort .RegLan
  | .USort i => .sort (.USort i)
  | .__eo_List_nil => .list true
  | .UConst _ i =>
    match get ts i with
    | .sort t => .symbol (__smtx_typeof_guard_wf t t)
    | _ => .unknown
  | .Var s i =>
    match σ.view s, get ts i with
    | .String _, .sort t => .symbol (__smtx_typeof_guard_wf t t)
    | _, _ => .unknown
  | _ => .unknown

def table (σ : Store) : Table :=
  σ.nodes.foldl (fun ts n => ts.push (node σ ts n)) (Array.emptyWithCapacity σ.size)

def has (ts : Table) (i : Id) : Option Bool :=
  match get ts i with
  | .value t => some (t != SmtType.None)
  | _ => none

def isBool (ts : Table) (i : Id) : Option Bool :=
  match get ts i with
  | .value t => some (t == SmtType.Bool)
  | _ => none

def list (ts : Table) (i : Id) : Option Bool :=
  match get ts i with
  | .list b => some b
  | _ => none

/-- Short circuit a failed check, propagating an unknown result. -/
@[inline] def both (a : Option Bool) (b : Unit → Option Bool) : Option Bool :=
  match a with
  | some true => b ()
  | r => r

def args (ts : Table) : KArgList → Option Bool
  | .nil => some true
  | .cons i rest => both (has ts i) fun _ => args ts rest

def step (ts : Table) (r : CRule) (as : KArgList) : Option Bool :=
  if (ordinary r).val then args ts as else
  match r, as with
  | .chain_resolution, .cons i (.cons j .nil) => both (list ts i) fun _ => list ts j
  | .chain_m_resolution, .cons i (.cons j (.cons k .nil))
  | .alpha_equiv, .cons i (.cons j (.cons k .nil)) =>
    both (has ts i) fun _ => both (list ts j) fun _ => list ts k
  | .instantiate, .cons i .nil => list ts i
  | _, _ => none

def cmd (ts : Table) : KCmd → Option Bool
  | .assume_push i => has ts i
  | .step r a _ => step ts r a
  | _ => some true

def cmds (ts : Table) : KCmdList → Option Bool
  | .nil => some true
  | .cons c cs => both (cmd ts c) fun _ => cmds ts cs

def all (p : Id → Option Bool) : List Id → Option Bool
  | [] => some true
  | i :: is => both (p i) fun _ => all p is

def check (σ : Store) (refs assums : List Id) (cs : KCmdList) : Option Bool :=
  let ts := table σ
  both (all (isBool ts) refs) fun _ =>
    both (all (has ts) assums) fun _ => cmds ts cs

end Kairos.Translate.Direct
