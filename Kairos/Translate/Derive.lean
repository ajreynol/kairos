module

public meta import Lean
public import Kairos.Translate.Value

public meta section

/-!
Derive a total dispatch table from the translation and typing equations.
Specialize the typing of every intermediate SMT constructor introduced by
the translation, stopping at the types of the original arguments. Lean
checks each resulting function against the original equations.
-/

namespace Kairos.Translate
open Lean Meta Elab Tactic Smtm Direct

private def oneCase (e : Expr) : MetaM Expr := do
  let some val := (← getConstInfo e.getAppFn.constName!).value? | throwError "hidden body of {e.getAppFn}"
  let m := (mkAppN val e.getAppArgs).headBeta
  let .reduced body ← reduceMatcher? m | throwError "cannot specialize {e}"
  zetaReduce body

/-- Expand only types of freshly constructed SMT expressions. -/
private def types (s : Expr) : MetaM Expr := do
  Meta.transform (mkApp (mkConst ``__smtx_typeof) s) (pre := fun e => do
    if e.isAppOfArity ``__smtx_typeof 1 && !e.appArg!.isAppOf ``__eo_to_smt then
      let t ← oneCase (mkApp3 (mkConst ``typeofOpen) (mkConst ``__smtx_typeof)
        (mkConst ``__smtx_typeof_bindings) e.appArg!)
      return .visit t
    return .continue)

/-- The first parameter is the function's summary for an ordinary application.
The remaining parameters include the argument types. Cases that need more
information have explicit proofs in Operators.lean. -/
elab "derive_type" eq:ident : tactic => withMainContext <| withoutExporting do
  let goal ← getMainGoal
  let sub ← goal.getType
  let pred := sub.appArg!
  let lemmaName ← realizeGlobalConstNoOverloadWithInfo eq
  let result ← withLocalDeclD `fn sub.appFn!.appArg! fun fn =>
    forallTelescope (mkApp pred fn).headBeta fun xs e => do
      let some (_, _, rhs) := e.eq? | throwError "expected an equality, got {e}"
      let term := rhs.appArg!
      let s ← oneCase (mkAppN (mkConst ``toSmtOpen)
        #[mkConst ``__eo_to_smt, mkConst ``__smtx_typeof, mkConst ``__eo_to_smt_distinct,
          mkConst ``__eo_to_smt_typed_list_elem_type, mkConst ``__eo_to_smt_tuple_prepend, term])
      forallTelescope (← inferType fn) fun args _ => do
        let (body, prf) ← if s.isAppOf ``SmtTerm.Apply then do
          let h ← mkEqSymm (mkApp (mkConst ``toSmtOpen.eq) term)
          let prf := mkApp3 (mkConst ``generic) term.appFn!.appArg! term.appArg! h
          pure (mkApp2 (mkConst ``Value.apply) args[0]! args[xs.size]!, prf)
        else do
          let actuals := xs.map fun x => mkApp (mkConst ``__smtx_typeof) (mkApp (mkConst ``__eo_to_smt) x)
          let t ← types s
          let body := t.replace fun e => (actuals.idxOf? e).map (fun i => args[i + 1]!)
          pure (body, mkApp (mkConst lemmaName) term)
        let value ← mkLambdaFVars args (mkApp (mkConst ``Value.plain) body)
        if value.hasFVar then throwError "unabstracted arguments in {value}"
        let proof ← mkLambdaFVars xs prf
        return mkApp4 (mkConst ``Subtype.mk [.succ .zero]) sub.appFn!.appArg! pred value proof
  goal.assign result
  replaceMainGoal []

/-- Specialize the pinned rule matcher on lists of increasing length. The
matcher inspects the spine only. The verification project checks the inferred
roles on arbitrary arguments, including lists of the wrong length. -/
private def ruleKinds (r : Name) (maxArity : Nat) : MetaM (Array Name) := withoutExporting do
  let mut args := mkConst ``Eo.CArgList.nil
  for _ in [:maxArity + 1] do
    let b ← oneCase (mkAppN (mkConst ``ruleArgsOpen) #[
      mkConst ``__eo_translatable_term, mkConst ``__eo_translatable_list,
      mkConst ``__eo_translatable_wf_term, mkConst ``__eo_translatable_wf_elem,
      mkConst ``__eo_translatable_args, mkConst r, args])
    if b.isAppOf ``__eo_translatable_args then return #[]
    unless b.isConstOf ``Bool.false do
      let mut tests := #[]
      let mut e := b
      while e.isAppOf ``SmtEval.native_and do
        tests := tests.push e.appFn!.appArg!
        e := e.appArg!
      return ← (tests.push e).mapM fun test => do
        if test.isAppOf ``__eo_translatable_term then return `term
        if test.isAppOf ``__eo_translatable_list then return `list
        if test.isAppOf ``__eo_translatable_type then return `sort
        if test.isAppOf ``__eo_translatable_wf_term then return `wfTerm
        if test.isAppOf ``__eo_translatable_wf_elem then return `wfElem
        throwError "unexpected argument check for {r}: {test}"
    args := mkApp2 (mkConst ``Eo.CArgList.cons) (mkConst ``Eo.Term.Stuck) args
  throwError "no matching arity through {maxArity} for {r}"

open Lean.Elab.Command in
elab "derive_rules " id:ident " for " kind:ident " through " n:num : command => do
  let k ← liftCoreM (realizeGlobalConstNoOverloadWithInfo kind)
  let mut alts := #[]
  for r in (← getConstInfoInduct ``Eo.CRule).ctors do
    let ks ← liftTermElabM (ruleKinds r n.getNat)
    unless ks.isEmpty do
      let names := ks.map fun name => mkIdent (k ++ name)
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $(mkIdent r):ident => some [$names,*]))
  alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | _ => none))
  elabCommand (← `(def $id : Eo.CRule → Option (List $kind) := fun r => match r with $alts:matchAlt*))

end Kairos.Translate
