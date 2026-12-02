/-
Native versions of Eunoia's datatype helpers (`__eo_typeof_dt_cons_rec` and
the others): they walk a datatype declaration, a native value, as Logos does,
interning only the nodes they build and the types the declaration holds. Their
proofs against Logos's definitions are in
`verification/KairosVerification/Runtime/Datatypes.lean`.
-/
import Kairos.Runtime.Lists

namespace Kairos.Native
open Eo SmtEval

/-- `__eo_typeof_dt_sel_return d n m`: the type of field `m` of constructor `n`. -/
def dtSelReturn : Datatype → Nat → Nat → K Id
  | .sum (.cons T _) _, 0, 0 => internTerm T
  | .sum (.cons _ c) d, 0, m + 1 => dtSelReturn (.sum c d) 0 m
  | .sum _ d, n + 1, m => dtSelReturn d n m
  | _, _, _ => pure 0

/-- `__eo_typeof_dt_cons_rec T d n`, for `T` not `Stuck`: the type of
constructor `n`, with `t` its datatype. -/
def dtConsTypeR (t : Id) : Datatype → Nat → K Id
  | .sum .unit _, 0 => pure t
  | .sum (.cons U c) d, 0 => do
    let u ← internTerm U
    let r ← dtConsTypeR t (.sum c d) 0
    intern (.DtcAppType u r)
  | .sum _ d, n + 1 => dtConsTypeR t d n
  | _, _ => pure 0

/-- `__eo_typeof_dt_cons_rec T d n`. -/
def dtConsType (t : Id) (d : Datatype) (n : Nat) : K Id :=
  if t = 0 then pure 0 else dtConsTypeR t d n

/-- `__eo_datatype_constructors_rec s dd d i`: the constructors from index `i`. -/
def dtConstructors (s : native_String) (dd : DatatypeDecl) : Datatype → Nat → K Id
  | .sum _ d2, i => do
    let k ← intern .__eo_List_cons
    let c ← intern (.DtCons s dd i)
    let h ← intern (.Apply k c)
    let r ← dtConstructors s dd d2 (i + 1)
    mkApply h r
  | _, _ => intern .__eo_List_nil

/-- `__eo_datatype_cons_selectors_rec s dd n d ci ai`: the selectors of
constructor `ci`, from field `ai`. -/
def dtSelectors (s : native_String) (dd : DatatypeDecl) (n : Nat) :
    Datatype → Nat → Nat → K Id
  | .sum .unit _, 0, _ => intern .__eo_List_nil
  | .sum (.cons _ c) d2, 0, ai => do
    let k ← intern .__eo_List_cons
    let x ← intern (.DtSel s dd n ai)
    let h ← intern (.Apply k x)
    let r ← dtSelectors s dd n (.sum c d2) 0 (ai + 1)
    mkApply h r
  | .sum _ d2, ci + 1, ai => dtSelectors s dd n d2 ci ai
  | _, _, _ => pure 0

end Kairos.Native
