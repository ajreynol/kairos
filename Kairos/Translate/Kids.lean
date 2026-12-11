/-
The children of a node of an inductive type, read off its constructors.

`derive_kids N for T` defines

    N : T → Array T

which maps each constructor application to its arguments of type `T`, in
order, and every other constructor to `#[]`. The match is generated from `T`'s
constructors, so it follows `T` when the Logos pin changes it.

Only `fillY` (`Check.lean`) uses it, to visit each node of a translation once,
children first. Nothing is proven about it, and nothing needs to be: `fillY`
only decides which nodes are typed in advance, and each memo entry carries
its own proof. A missing child would cost time, not soundness.
-/
module

public meta import Lean

public meta section

namespace Kairos.Translate
open Lean Meta Elab Command

syntax (name := deriveKids) "derive_kids " ident " for " ident : command

@[command_elab deriveKids] def elabDeriveKids : CommandElab := fun stx => do
  let newName := stx[1].getId
  let ty ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[3])
  let some (.inductInfo info) := (← getEnv).find? ty
    | throwError "derive_kids: {ty} is not an inductive type"
  let alts ← info.ctors.toArray.mapM fun c => do
    let cinfo ← getConstInfoCtor c
    -- which arguments of the constructor are of type `ty`
    let isKid ← liftTermElabM <| forallTelescope cinfo.type fun xs _ =>
      xs.mapM fun x => do
        let t ← whnf (← inferType x)
        pure (t.isConstOf ty)
    let names := (List.range isKid.size).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
    let pats : Array (TSyntax `term) := (names.zip isKid).map fun (n, k) =>
      if k then n else ⟨mkHole stx⟩
    let kids : Array (TSyntax `term) := ((names.zip isKid).filter (·.2)).map (·.1)
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent c):ident $pats:term* => #[$kids,*])
  let tyId := mkIdent ty
  elabCommand (← `(def $(mkIdent newName) : $tyId → Array $tyId := fun s => match s with $alts:matchAlt*))

end Kairos.Translate
