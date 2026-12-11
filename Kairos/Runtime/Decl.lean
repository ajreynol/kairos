/-
Datatype declarations in the store.

Logos's datatype declarations (`DatatypeDecl`, `Datatype`, `DatatypeCons`)
hold the types of the constructors' fields as Logos terms. Kairos holds them
as store ids instead, so a declaration is interned with the rest of a term,
and nothing in the checker holds a Logos term:

* `KDecl`: the datatypes of a declaration, each a name and its constructors,
  each constructor the list of its field types.
* `KDt`: one datatype, a list of constructors, possibly to be read resolved
  against a declaration (`__eo_dt_resolve`): a field type `DatatypeTypeRef s`
  then reads as `DatatypeType s dd`. Resolution builds terms, which a pure
  function cannot intern, so it is done where a field type is read
  (`Kairos/Runtime/Datatypes.lean`).

`KDecl.toDecl d` and `KDt.toDt d` read them as Logos's values, given how to
read an id (`d`); they are specifications, never run.
-/
module

public import Cpc.Logos

@[expose] public section

namespace Kairos
open Eo SmtEval

/-- A store id. -/
abbrev Id := Nat

/-- The datatypes of a declaration: each its name and its constructors, each
constructor the list of its field types. -/
abbrev KDecl := List (native_String × List (List Id))

/-- One datatype: its constructors, each the list of its field types; with
`res = some dd`, read resolved against `dd`. -/
structure KDt where
  cons : List (List Id)
  res : Option KDecl
  deriving DecidableEq, Inhabited

namespace KDecl

/-- The ids a declaration holds. -/
def ids (dd : KDecl) : List Id := (dd.map fun e => e.2.flatten).flatten

/-- `__eo_dd_lookup`: the constructors of the datatype named `s`. -/
def lookup (s : native_String) : KDecl → List (List Id)
  | [] => []
  | (s2, d) :: dd => if s = s2 then d else lookup s dd

/-- `__eo_dd_lookup`, as a datatype. -/
def lookupDt (s : native_String) (dd : KDecl) : KDt := ⟨dd.lookup s, none⟩

/-- `__eo_dd_resolve`. -/
def resolve (s : native_String) (dd : KDecl) : KDt := ⟨dd.lookup s, some dd⟩

/-- Rename the ids of one datatype, unless `f` fails on one of them. -/
def mapEntry (f : Id → Option Id) (e : native_String × List (List Id)) :
    Option (native_String × List (List Id)) := do
  pure (e.1, ← e.2.mapM fun c => c.mapM f)

/-- Rename the ids, unless `f` fails on one of them. -/
def mapIds? (f : Id → Option Id) (dd : KDecl) : Option KDecl :=
  dd.mapM (mapEntry f)

/-! ## Reading as Logos's values -/

def consToLogos (d : Id → Term) : List Id → DatatypeCons
  | [] => .unit
  | T :: c => .cons (d T) (consToLogos d c)

def dtToLogos (d : Id → Term) : List (List Id) → Datatype
  | [] => .null
  | c :: r => .sum (consToLogos d c) (dtToLogos d r)

/-- The Logos declaration `dd` stands for. -/
def toDecl (d : Id → Term) : KDecl → DatatypeDecl
  | [] => .nil
  | (s, dt) :: r => .cons s (dtToLogos d dt) (toDecl d r)

end KDecl

/-- The lexicographic order on lists, as Logos orders its datatype values
(the empty list first). -/
def lexCmp {α : Type} (c : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: r, b :: s =>
    match c a b with
    | .eq => lexCmp c r s
    | o => o

/-- `datatypeDeclCmp`, with `c` comparing field types. -/
def KDecl.cmp (c : Id → Id → Ordering) : KDecl → KDecl → Ordering :=
  lexCmp fun (s, d) (s', d') =>
    match stringCmp s s' with
    | .eq => lexCmp (lexCmp c) d d'
    | o => o

namespace KDt

/-- The ids a datatype holds, those of the declaration it is resolved against
included. -/
def ids (t : KDt) : List Id :=
  t.cons.flatten ++ match t.res with
    | some dd => dd.ids
    | none => []

/-- The Logos datatype `t` stands for. -/
def toDt (d : Id → Term) (t : KDt) : Datatype :=
  match t.res with
  | none => KDecl.dtToLogos d t.cons
  | some dd => __eo_dt_resolve (KDecl.dtToLogos d t.cons) (dd.toDecl d)

end KDt

end Kairos
