module

public meta import Lean
public import Kairos.Translate.Copies

public meta section

/-!
Derive SMT typing functions on the types of an operator's arguments.
Reduce one case of Logos's translation followed by one case of its typing
function. When only the types of the arguments remain, abstract them out.
Lean checks the resulting function with a proof for arbitrary input terms.
-/

namespace Kairos.Translate
open Lean Meta Elab Tactic Smtm

/-- Reduce just the matcher, leaving calls on subterms untouched. -/
private def oneCase (e : Expr) : MetaM (Option Expr) := do
  let some val := (← getConstInfo e.getAppFn.constName!).value? | throwError "hidden body of {e.getAppFn}"
  let m := (mkAppN val e.getAppArgs).headBeta
  let .reduced body ← reduceMatcher? m | return none
  return some body

private def specialize (t : Expr) : MetaM (Option Expr) := do
  let some s ← oneCase (mkAppN (mkConst ``toSmtOpen)
      #[mkConst ``__eo_to_smt, mkConst ``__smtx_typeof, mkConst ``__eo_to_smt_distinct,
        mkConst ``__eo_to_smt_typed_list_elem_type, mkConst ``__eo_to_smt_tuple_prepend, t])
    | return none
  -- An unsaturated operator takes the generic function application branch.
  if s.isAppOf ``SmtTerm.Apply then return none
  oneCase (mkApp3 (mkConst ``typeofOpen) (mkConst ``__smtx_typeof)
    (mkConst ``__smtx_typeof_bindings) s)

/-- The goal has the shape `Option { f // ∀ xs, f (ty xs) = ty (op xs) }`.
An unsupported case has no entry. A wrong entry fails kernel checking. -/
elab "derive_type" eq:ident : tactic => withMainContext <| withoutExporting do
  let goal ← getMainGoal
  let ty ← goal.getType
  let sub := ty.appArg!
  let pred := sub.appArg!
  let lemmaName ← realizeGlobalConstNoOverloadWithInfo eq
  let result ← withLocalDeclD `fn sub.appFn!.appArg! fun fn =>
    forallTelescope (mkApp pred fn).headBeta fun xs e => do
      let some (_, lhs, rhs) := e.eq? | throwError "expected an equality, got {e}"
      let term := rhs.appArg!
      let some body ← specialize term | return none
      forallBoundedTelescope (← inferType fn) xs.size fun args _ => do
        let actuals ← lhs.getAppArgs.mapM fun a => do
          if a.isAppOf ``__eo_to_smt then return a
          let some v := (← getConstInfo a.getAppFn.constName!).value? | return a
          return (mkAppN v a.getAppArgs).headBeta
        let expr := body.replace fun e => (actuals.idxOf? e).map (args[·]!)
        let value ← mkLambdaFVars args expr
        if value.hasFVar then return none
        let proof ← mkLambdaFVars xs (mkApp (mkConst lemmaName) term)
        let entry := mkApp4 (mkConst ``Subtype.mk [.succ .zero]) sub.appFn!.appArg! pred value proof
        return some (mkApp2 (mkConst ``Option.some [.zero]) sub entry)
  goal.assign (result.getD (mkApp (mkConst ``Option.none [.zero]) sub))
  replaceMainGoal []

end Kairos.Translate
