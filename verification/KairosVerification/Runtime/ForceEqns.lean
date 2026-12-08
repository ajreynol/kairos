import Lean

/-!
# Generating equation lemmas ahead of their use

Lean generates a function's equation lemmas (`f.eq_N`), and its matchers', in
the first module that uses them; a module that imports that one reuses them.
For Logos's functions they are large (for `match`es of hundreds of
alternatives), so `install/split-programs.py` generates them in modules of
their own, `KairosVerification.Gen.Programs.Eqns*`, which build in parallel
with the rest and are imported by the pieces of the proofs that use them.
-/

open Lean Meta

/-- Generate and keep the equation lemmas of the functions `fs`, each looked up
in the namespaces `nss` (those the generated proofs open) and then at the root. -/
def Kairos.forceEqns (nss : List Name) (fs : List String) : MetaM Unit := do
  let env ← getEnv
  for f in fs do
    let cands := (nss ++ [Name.anonymous]).map (· ++ f.toName) |>.filter env.contains
    match cands with
    | [c] => discard <| getEqnsFor? c
    | [] => throwError "forceEqns: no function {f} in {nss}"
    | cs => throwError "forceEqns: {f} is ambiguous: {cs}"
