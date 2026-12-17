module

public import Kairos.Checker.Api
public import Kairos.Reference
public import Kairos.Translate.Check
public import Kairos.Translate.Store

@[expose] public section

/-!
The checker can start from the parser's store, including cached type results.
`Built` records in Prop how that store was obtained. The proof is erased, and
`KairosVerification.Checker.Input` shows by induction that every such store
satisfies the checker invariant. The parser itself can supply arbitrary IDs,
so operations check their inputs before extending the store or using the
checker.
-/

namespace Kairos
open Eo Gen Checker

inductive Built : Store → Prop where
  | init : Built Store.init
  | node {σ σ' : Store} {n : Node} {i : Id} :
      Built σ → (∀ j ∈ n.children, j < σ.size) →
      intern n σ = .ok i σ' → Built σ'
  | typeOf {σ σ' : Store} {t i : Id} :
      Built σ → t < σ.size →
      k__eo_typeof defaultFuel t σ = .ok i σ' → Built σ'
  | nil {σ σ' : Store} {op ty i : Id} :
      Built σ → op < σ.size → ty < σ.size →
      k__eo_nil defaultFuel op ty σ = .ok i σ' → Built σ'

def KArgList.inBounds (size : Nat) : KArgList → Bool
  | .nil => true
  | .cons i rest => i < size && rest.inBounds size

def KCmd.inBounds (size : Nat) : KCmd → Bool
  | .assume_push i | .check_proven i => i < size
  | .step _ args _ | .step_pop _ args _ => args.inBounds size

def KCmdList.inBounds (size : Nat) : KCmdList → Bool
  | .nil => true
  | .cons c cs => c.inBounds size && cs.inBounds size

/-- Parsed assumptions are in file order. `none` distinguishes an absent
reference from a reference with no assertions. -/
structure Input where
  store : Store
  built : Built store
  assertions : Option (List Id)
  assums : List Id
  cmds : KCmdList

namespace Input

/-- Like `logos_assumption_arglist`, push the last assumption last. -/
def args (p : Input) : KArgList :=
  p.assums.foldl (fun rest i => .cons i rest) .nil

def inReference (p : Input) : Bool :=
  match p.assertions with
  | none => true
  | some refs =>
    let ids : Std.HashSet Id := .ofList refs
    p.assums.all ids.contains

def firstMissing (p : Input) : Option Nat := do
  let ids : Std.HashSet Id := .ofList (← p.assertions)
  p.assums.findIdx? (!ids.contains ·)

/-- Run directly on the populated store. Invalid root IDs cannot give a verdict. -/
def verdict (p : Input) : Option Bool :=
  let as := p.args
  if as.inBounds p.store.size && p.cmds.inBounds p.store.size then
    match k_checker_is_refutation defaultFuel as p.cmds p.store with
    | .ok b _ => some b
    | .error .. => none
  else none

/-! Shared readback for the specification, Lean clients and the fallback
for checks that cannot be decided from the store's type table. -/

def terms (nodes : Array Node) : Array Term :=
  nodes.foldl (fun a n => a.push (n.toTerm fun i => a[i]?.getD .Stuck))
    (Array.emptyWithCapacity nodes.size)

def readArgs (d : Id → Term) (args : KArgList) : CArgList :=
  go args []
where
  go : KArgList → List Term → CArgList
    | .nil, acc => acc.foldl (fun r t => .cons t r) .nil
    | .cons i rest, acc => go rest (d i :: acc)

def readCmd (d : Id → Term) : KCmd → CCmd
  | .assume_push i => .assume_push (d i)
  | .check_proven i => .check_proven (d i)
  | .step r a p => .step r (readArgs d a) p
  | .step_pop r a p => .step_pop r (readArgs d a) p

/-- Use constant stack space even for proofs with millions of commands. -/
def readCmds (d : Id → Term) (cmds : KCmdList) : CCmdList :=
  go cmds []
where
  go : KCmdList → List CCmd → CCmdList
    | .nil, acc => acc.foldl (fun r c => .cons c r) .nil
    | .cons c cs, acc => go cs (readCmd d c :: acc)

def toLogos (p : Input) : Reference.Parsed :=
  let ts := terms p.store.nodes
  let d := fun i => ts[i]?.getD .Stuck
  ⟨(p.assertions.getD []).map d, p.assums.map d, readCmds d p.cmds⟩

/-- A definite answer checks both translation conditions on IDs alone. -/
def directTranslation (p : Input) : Option Bool :=
  Translate.Direct.check p.store (p.assertions.getD []) p.assums p.cmds

def translation (p : Input) : Bool :=
  match p.directTranslation with
  | some b => b
  | none =>
    let q := p.toLogos
    Translate.kairos_check_reference_translation q.assertions q.assums q.cmds

end Input
end Kairos
