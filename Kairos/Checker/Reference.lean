/-
Reference checking: each assumption of a proof is one of the assertions of
its reference input (`Kairos/Reference.lean` reads both).

The terms are DAGs whose trees can be exponentially large, so they are not
compared as trees: the assertions and the assumptions are interned into one
store, with sharing (`sharedArgs`), and compared by id, which interning makes
equal exactly for equal terms. `kairos_in_reference_sound`
(verification/KairosVerification/Checker/Reference.lean) proves that an
accepted assumption is an assertion.
-/
module

public import Kairos.Checker.Api

@[expose] public section

namespace Kairos.Checker
open Eo Kairos

/-- The terms of a list as an argument list, in order. -/
def argsOfList : List Term → CArgList
  | [] => .nil
  | t :: ts => .cons t (argsOfList ts)

/-- The ids of an interned argument list, in order. -/
def _root_.Kairos.KArgList.ids : KArgList → List Id
  | .nil => []
  | .cons a r => a :: r.ids

/-- Whether every term of `assums` is one of `assertions`. -/
def kairos_in_reference (assertions assums : List Term) : Bool :=
  match sharedArgs (argsOfList (assertions ++ assums)) Store.init TInv.init
      (Squash.mk ⟨∅, by simp⟩) with
  | ⟨as, _, _, _⟩ =>
    let ids := as.ids
    let ref : Std.HashSet Id := .ofList (ids.take assertions.length)
    (ids.drop assertions.length).all ref.contains

/-- For the error message only: the position (from 0) of the first assumption
that is not an assertion. -/
def firstNotInReference (assertions assums : List Term) : Option Nat :=
  match sharedArgs (argsOfList (assertions ++ assums)) Store.init TInv.init
      (Squash.mk ⟨∅, by simp⟩) with
  | ⟨as, _, _, _⟩ =>
    let ids := as.ids
    let ref : Std.HashSet Id := .ofList (ids.take assertions.length)
    (ids.drop assertions.length).findIdx? (!ref.contains ·)

end Kairos.Checker
