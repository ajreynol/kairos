/-
Compaction: dropping the nodes nothing refers to any more.

The store never forgets a node, so the intermediate terms of a long proof
(normalized polynomials, partial clauses) pile up: on some proofs, hundreds of
millions of nodes, of which a few thousand are used again. Logos's terms are
freed by reference counting when they die; Kairos's ids are plain numbers, so
the checker finds what is alive itself, between two commands
(`Kairos/Checker/Main.lean`).

The store's first `n0` ids are the input: every argument of every command is
one of them, so they are kept as they are, and the commands need no renaming.
Above them, the live ids are those the checker state refers to, and their
descendants. `compact n0 roots`:

1. marks the live ids above `n0` (`markLive`: one pass down, since children
   precede parents);
2. collects their nodes (`collectLive`);
3. cuts the store back to `n0` ids, rebuilding the interning table, and keeps
   the cache entries that mention only those ids (`truncate`);
4. interns the live nodes again, in increasing order, with their children
   renamed (`copyLive`), and returns the renaming, as an array indexed by
   `id - n0` (0: not copied).

Nothing here has to be right for the checker to be: a child or a root that was
not copied makes `copyLive` or the caller fail (`Err.fuel`: Kairos gives up),
and what is copied is interned like any node, so it reads as the term it was.
-/
module

public import Kairos.Runtime.Table

@[expose] public section

namespace Kairos
open Eo Store

namespace Node

/-- `n` with its children renamed by `f`, unless `f` fails on one of them. -/
@[inline] def mapIds? (f : Id → Option Id) : Node → Option Node
  | .UOp1 o a => do pure (.UOp1 o (← f a))
  | .UOp2 o a b => do pure (.UOp2 o (← f a) (← f b))
  | .UOp3 o a b c => do pure (.UOp3 o (← f a) (← f b) (← f c))
  | .Apply a b => do pure (.Apply (← f a) (← f b))
  | .Var a b => do pure (.Var (← f a) (← f b))
  | .DtcAppType a b => do pure (.DtcAppType (← f a) (← f b))
  | .UConst i a => do pure (.UConst i (← f a))
  | .DatatypeType s dd => do pure (.DatatypeType s (← dd.mapIds? f))
  | .DtCons s dd i => do pure (.DtCons s (← dd.mapIds? f) i)
  | .DtSel s dd i j => do pure (.DtSel s (← dd.mapIds? f) i j)
  | n => some n

end Node

/-- The ids of a cache key. -/
def CKey.ids : CKey → List Id
  | .k1 _ a => [a]
  | .k2 _ a b => [a, b]
  | .k3 _ a b c => [a, b, c]
  | .kn _ l => l

/-- Mark the live ids from `i - 1` down to `n0`: an id is live if it is a root
or a child of a live id. -/
def markDown (nodes : @& Array Node) (n0 : Nat) : (i : Nat) → Array Bool → Array Bool
  | 0, live => live
  | i + 1, live =>
    if i < n0 then live
    else
      let live :=
        if live[i - n0]! then
          nodes[i]!.children.foldl (fun l c => if n0 ≤ c ∧ c < i then l.set! (c - n0) true else l) live
        else live
      markDown nodes n0 i live

def markLive (nodes : @& Array Node) (n0 : Nat) (roots : Array Id) : Array Bool :=
  let live := Array.replicate (nodes.size - n0) false
  let live := roots.foldl (fun l r => if n0 ≤ r ∧ r < nodes.size then l.set! (r - n0) true else l) live
  markDown nodes n0 nodes.size live

/-- The live ids and their nodes, in increasing order: those of `k < i`, then
`acc`. -/
def collectLive (nodes : @& Array Node) (n0 : Nat) (live : @& Array Bool) :
    Nat → List (Id × Node) → List (Id × Node)
  | 0, acc => acc
  | k + 1, acc =>
    collectLive nodes n0 live k
      (match live[k]!, nodes[n0 + k]? with
       | true, some n => (n0 + k, n) :: acc
       | _, _ => acc)

/-- A bucket count for `n` ids: a power of two, at least `n`. -/
def bucketsFor (n : Nat) : Nat := Nat.max 1024 (2 ^ (Nat.log2 n + 1))

/-- The store cut back to its first `n0` ids, with the interning table rebuilt
and the cache entries on those ids only. -/
def truncate (n0 : Nat) (σ : Store) : Store :=
  let ⟨nodes, _, next, cache, lists⟩ := σ
  let nodes := nodes.shrink n0
  let t := rehash nodes 3 (Array.replicate (bucketsFor n0) 0) (next.shrink n0)
  ⟨nodes, t.1, t.2, cache.filter fun k r => r < n0 && k.ids.all (· < n0),
    (lists.shrink n0).map fun g => if g ≤ n0 then g else 0⟩

/-- The renaming so far: ids below `n0` are themselves; a copied id is in `map`. -/
@[inline] def rename (n0 : Nat) (map : @& Array Id) (c : Id) : Option Id :=
  if c < n0 then some c
  else
    let j := map[c - n0]!
    if j = 0 then none else some j

/-- Intern the live nodes again, children renamed, recording each new id. -/
def copyLive (n0 : Nat) : List (Id × Node) → Array Id → K (Array Id)
  | [], map => pure map
  | (i, n) :: todo, map =>
    match n.mapIds? (rename n0 map) with
    | none => throw .fuel
    | some n' => do
      let j ← intern n'
      copyLive n0 todo (map.set! (i - n0) j)

/-- Keep the first `n0` ids and what `roots` refers to above them, and return
the renaming (see `rename`). -/
def compact (n0 : Nat) (roots : Array Id) : K (Array Id) := fun σ =>
  let live := markLive σ.nodes n0 roots
  let todo := collectLive σ.nodes n0 live live.size []
  copyLive n0 todo (Array.replicate live.size 0) (truncate n0 σ)

end Kairos
