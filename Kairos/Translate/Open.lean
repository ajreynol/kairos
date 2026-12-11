/-
One level of a Logos function, with its recursive calls as parameters.

`derive_open N := f with c₁, …, cₙ` defines

    N (c₁ : τ₁) … (cₙ : τₙ) := fun xs => rhs

where `f xs = rhs` is Lean's unfolding equation of `f` (`f.eq_def`), with every
occurrence of the constants `cᵢ` (`f` itself among them, usually) replaced by
the parameter of the same name. It also proves

    N.eq : ∀ xs, N c₁ … cₙ xs = f xs

as `(f.eq_def xs).symm`: instantiating the parameters with the constants they
abstract gives back the unfolding equation's right-hand side exactly. So the
copy is never restated by hand, and agrees with Logos by construction: it uses
Logos's own matcher, case for case.

The command also checks that nothing left in the body can reach one of the
`cᵢ`: it follows the unfolding equations (or values) of the remaining
constants of Logos (modules `Cpc.*`), transitively, and fails if one of the
`cᵢ` is reached. So, once the `cᵢ` are instantiated with memoized versions, a
call of `N` does a bounded amount of work beside the calls it makes through
them: it cannot walk a term as a tree behind their back.

This module and `Kids.lean` need Lean itself, but only while Kairos is being
compiled, so they import it, and are imported, with `meta import`. Imported
plainly, Lean would be linked into the `kairos` executable and initialized on
every run (30 ms, where a small proof is checked in a few).
-/
module

public meta import Lean

public meta section

namespace Kairos.Translate
open Lean Meta Elab Command

/-- The constants the definition of `c` refers to, read off its unfolding
equation if it has one (so a mutual block's auxiliary does not count as a
reference to every member). The equation is generated in a scratch
environment: kept, it would bring compiled splitters along (see
`unfoldEqnNoCompile`). -/
private def refsOf (c : Name) : MetaM (Array Name) := withoutModifyingEnv do
  let env ← getEnv
  let some ci := env.find? c | return #[]
  match ci with
  | .defnInfo d =>
    if (← isMatcher c) then return d.value.getUsedConstants
    let eqn? ← try getUnfoldEqnFor? c (nonRec := true) catch _ => pure none
    match eqn? with
    | some eqn =>
      let ty ← inferType (mkConst eqn (d.levelParams.map mkLevelParam))
      forallTelescope ty fun _ e => return e.getUsedConstants
    | none => return d.value.getUsedConstants
  | _ => return #[]

private def fromLogos (c : Name) : MetaM Bool := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? c | return false
  return (`Cpc).isPrefixOf env.header.moduleNames[idx.toNat]!

/-- Fail if some constant of Logos in `roots` reaches one of `bad`. -/
private def checkNoReach (roots : Array Name) (bad : NameSet) : MetaM Unit := do
  let mut todo : Array (Name × List Name) := roots.map (·, [])
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let (c, path) := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if bad.contains c then
      throwError "derive_open: the body still reaches {c}, through {(c :: path).reverse}"
    unless (← fromLogos c) do continue
    for d in (← refsOf c) do
      unless seen.contains d do todo := todo.push (d, c :: path)

/-- The unfolding equation of `f`, added to the environment without compiling
anything. Generating it adds auxiliary declarations, the matchers' splitters
among them, and Lean compiles each splitter as it adds it, though nothing here
runs one: they become dead code in the module's C, large enough (the matchers
of `__eo_to_smt` and `__smtx_typeof` have about 150 cases) to dominate its
compilation. So the equation is generated in a scratch environment and only
the declarations it depends on are added back, checked by the kernel but not
compiled. -/
private def unfoldEqnNoCompile (f : Name) : MetaM (Option Name) := do
  let pre ← getEnv
  let some (eqn, order) ← withoutModifyingEnv do
      let some eqn ← getUnfoldEqnFor? f (nonRec := true) | return none
      -- the new declarations `eqn` depends on, dependencies first
      let mut order : Array ConstantInfo := #[]
      let mut seen : NameSet := {}
      let mut stack : Array (Name × Bool) := #[(eqn, false)]
      while h : stack.size > 0 do
        let (c, done) := stack.back
        stack := stack.pop
        if done then
          order := order.push (← getConstInfo c)
          continue
        if seen.contains c then continue
        seen := seen.insert c
        if pre.constants.contains c then continue
        stack := stack.push (c, true)
        let ci ← getConstInfo c
        let value? := match ci with
          | .thmInfo t => some t.value
          | _ => ci.value? (allowOpaque := true)
        let deps := ci.type.getUsedConstants ++ (value?.map (·.getUsedConstants)).getD #[]
        for d in deps do
          unless seen.contains d do stack := stack.push (d, false)
      pure (some (eqn, order))
    | return none
  for ci in order do
    match ci with
    | .defnInfo d => addDecl (.defnDecl d)
    | .thmInfo t => addDecl (.thmDecl t)
    | .opaqueInfo o => addDecl (.opaqueDecl o)
    | _ => throwError "derive_open: unexpected auxiliary declaration {ci.name}"
  return some eqn

syntax (name := deriveOpen) "derive_open " ident " := " ident " with " ident,+ : command

@[command_elab deriveOpen] def elabDeriveOpen : CommandElab := fun stx => do
  let newName := stx[1].getId
  let src ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[3])
  let absts ← (stx[5].getSepArgs).mapM fun a => liftCoreM (realizeGlobalConstNoOverloadWithInfo a)
  let ns ← getCurrNamespace
  let declName := ns ++ newName
  liftTermElabM do
    let some eqn ← unfoldEqnNoCompile src
      | throwError "derive_open: {src} has no unfolding equation"
    let eqTy ← inferType (mkConst eqn)
    forallTelescope eqTy fun xs eq => do
      let some (_, _, rhs) := eq.eq? | throwError "derive_open: unexpected equation {eq}"
      let decls ← absts.mapM fun c => do pure (Name.mkSimple c.getString!, (← getConstInfo c).type)
      withLocalDeclsDND decls fun ps => do
        let rhs' := rhs.replace fun e =>
          match e with
          | .const c _ => (absts.findIdx? (· == c)).map (ps[·]!)
          | _ => none
        let bad := absts.foldl (·.insert ·) {}
        let rest := rhs'.getUsedConstants.filter (!bad.contains ·)
        checkNoReach rest bad
        let value ← mkLambdaFVars (ps ++ xs) rhs'
        let type ← inferType value
        addDecl (.defnDecl {
          name := declName, levelParams := [], type, value,
          hints := .regular 0, safety := .safe })
        compileDecls #[declName]
        -- N c₁ … cₙ xs = f xs
        let lhs := mkAppN (mkConst declName) (absts.map mkConst ++ xs)
        let stmt ← mkForallFVars xs (← mkEq lhs (mkAppN (mkConst src) xs))
        let prf ← mkLambdaFVars xs (← mkEqSymm (mkAppN (mkConst eqn) xs))
        addDecl (.thmDecl {
          name := declName ++ `eq, levelParams := [], type := stmt, value := prf })

end Kairos.Translate
