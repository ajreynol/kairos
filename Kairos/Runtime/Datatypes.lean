/-
Native versions of Eunoia's datatype helpers (`__eo_typeof_dt_cons_rec` and
the others), over declarations in the store (`Kairos/Runtime/Decl.lean`): they
walk a declaration's constructors, as Logos does, and read a field type
resolved where the datatype is (`fieldType`, `__eo_dtc_resolve`). Their proofs
against Logos's definitions are in
`verification/KairosVerification/Runtime/Datatypes.lean`.
-/
module

public import Kairos.Runtime.Lists

@[expose] public section

namespace Kairos.Native
open Eo SmtEval

/-- The field type `T`, read resolved against `res`: `DatatypeTypeRef s` is
then `DatatypeType s dd` (`__eo_dtc_resolve`). -/
def fieldType (res : Option KDecl) (T : Id) : K Id :=
  match res with
  | none => pure T
  | some dd => withStore fun σ =>
    match σ.view T with
    | .DatatypeTypeRef s => intern (.DatatypeType s dd)
    | _ => pure T

/-- `__eo_typeof_dt_sel_return`, on the constructors `cs`. -/
def dtSelReturnR (res : Option KDecl) : List (List Id) → Nat → Nat → K Id
  | (T :: _) :: _, 0, 0 => fieldType res T
  | (_ :: c) :: d, 0, m + 1 => dtSelReturnR res (c :: d) 0 m
  | _ :: d, n + 1, m => dtSelReturnR res d n m
  | _, _, _ => pure 0

/-- `__eo_typeof_dt_sel_return d n m`: the type of field `m` of constructor `n`. -/
def dtSelReturn (d : KDt) (n m : Nat) : K Id := dtSelReturnR d.res d.cons n m

/-- `__eo_typeof_dt_cons_rec T d n`, for `T` not `Stuck`: the type of
constructor `n`, with `t` its datatype. -/
def dtConsTypeR (t : Id) (res : Option KDecl) : List (List Id) → Nat → K Id
  | [] :: _, 0 => pure t
  | (U :: c) :: d, 0 => do
    let u ← fieldType res U
    let r ← dtConsTypeR t res (c :: d) 0
    intern (.DtcAppType u r)
  | _ :: d, n + 1 => dtConsTypeR t res d n
  | [], _ => pure 0

/-- `__eo_typeof_dt_cons_rec T d n`. -/
def dtConsType (t : Id) (d : KDt) (n : Nat) : K Id :=
  if t = 0 then pure 0 else dtConsTypeR t d.res d.cons n

/-- `__eo_datatype_constructors_rec s dd d i`, on the constructors `cs`. -/
def dtConstructorsR (s : native_String) (dd : KDecl) : List (List Id) → Nat → K Id
  | _ :: d2, i => do
    let k ← intern .__eo_List_cons
    let c ← intern (.DtCons s dd i)
    let h ← intern (.Apply k c)
    let r ← dtConstructorsR s dd d2 (i + 1)
    mkApply h r
  | [], _ => intern .__eo_List_nil

/-- `__eo_datatype_constructors_rec s dd d i`: the constructors from index `i`. -/
def dtConstructors (s : native_String) (dd : KDecl) (d : KDt) (i : Nat) : K Id :=
  dtConstructorsR s dd d.cons i

/-- `__eo_datatype_cons_selectors_rec s dd n d ci ai`, on the constructors `cs`. -/
def dtSelectorsR (s : native_String) (dd : KDecl) (n : Nat) :
    List (List Id) → Nat → Nat → K Id
  | [] :: _, 0, _ => intern .__eo_List_nil
  | (_ :: c) :: d2, 0, ai => do
    let k ← intern .__eo_List_cons
    let x ← intern (.DtSel s dd n ai)
    let h ← intern (.Apply k x)
    let r ← dtSelectorsR s dd n (c :: d2) 0 (ai + 1)
    mkApply h r
  | _ :: d2, ci + 1, ai => dtSelectorsR s dd n d2 ci ai
  | [], _, _ => pure 0

/-- `__eo_datatype_cons_selectors_rec s dd n d ci ai`: the selectors of
constructor `ci`, from field `ai`. -/
def dtSelectors (s : native_String) (dd : KDecl) (n : Nat) (d : KDt) (ci ai : Nat) : K Id :=
  dtSelectorsR s dd n d.cons ci ai

end Kairos.Native
