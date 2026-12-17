import Kairos.Parser
import Kairos.Checker.Reference

/-!
Run with `lake env lean --run test/Parser.lean`. Compare parsed inputs as well
as verdicts. A changed argument in an unused step need not change the verdict.
-/

open Eo Kairos

deriving instance BEq for CIndexList, CArgList, CRule, CCmd, CCmdList

/-- Check the generated definition numbers, arities, index order and binder
heads against the pinned CPC table, including entries the proofs never use. -/
def checkHead (h : ParserHead) (arity : Nat) : Bool :=
  let args := (List.range arity).map Int.ofNat
  let build : Kairos.Parser.M _ := do
    let ids ← args.mapM fun i => Kairos.Parser.node (.Numeral i)
    Kairos.Parser.head h ids
  match build Kairos.Parser.initial with
  | .ok (some i) σ =>
    some (σ.val.decode i) == parserHeadTerm h (args.map fun i => .Numeral i)
  | _ => false

def checkProof (name proof : String) (reference : Option String := none) : IO Unit := do
  let expected : Except String Reference.Parsed := match reference with
    | none => (Eo.parseProof proof).map fun (ts, cs) => ⟨[], ts, cs⟩
    | some r => Reference.parseProof r proof
  match expected, Kairos.Parser.parseProof proof reference with
  | .error a, .error b =>
    unless a == b do throw <| IO.userError s!"{name}: different parse errors: {a} / {b}"
  | .ok a, .ok (some p) =>
    let b := p.toLogos
    unless p.assertions.isSome == reference.isSome && a.assertions == b.assertions &&
        a.assums == b.assums && a.cmds == b.cmds do
      throw <| IO.userError s!"{name}: different assertions, assumptions or commands"
    let expected := Translate.kairos_check_reference_translation a.assertions a.assums a.cmds
    unless p.translation == expected do
      throw <| IO.userError s!"{name}: different translation result"
    if ["test-simple.cpc", "test-ho-apply.cpc", "test-indexed-op.cpc",
        "test-distinct-elim-simple.cpc", "one-query.cpc", "set-fun.cpc"].contains name then
      unless p.directTranslation == some expected do
        throw <| IO.userError s!"{name}: expected a direct translation answer"
    if reference.isSome then
      unless p.inReference == Checker.kairos_in_reference a.assertions a.assums do
        throw <| IO.userError s!"{name}: different reference membership"
  | .error e, _ => throw <| IO.userError s!"{name}: only Logos rejected the input: {e}"
  | .ok _, .error e => throw <| IO.userError s!"{name}: only Kairos rejected the input: {e}"
  | _, .ok none => throw <| IO.userError s!"{name}: builder gave up"

/-- A shared term with an exponentially large tree. Avoid structural equality
and printing here. Both would expand the tree. -/
def checkSharing : IO Unit := do
  let mut proof := "(define t0 () true)\n"
  for i in [:50] do
    proof := proof ++ s!"(define t{i+1} () (and t{i} t{i}))\n"
  proof := proof ++ "(assume p t50)(assume q (not t50))(step s false :rule contra :premises (p q))"
  let .ok (some p) := Kairos.Parser.parseProof proof
    | throw <| IO.userError "shared proof failed to parse"
  unless p.store.size < 500 && p.verdict == some true && p.directTranslation == some true do
    throw <| IO.userError "sharing lost in parsing, checking or translation"
  let invalid := p.store.size
  unless { p with assums := [invalid] }.verdict.isNone &&
      { p with cmds := .cons (.check_proven invalid) .nil }.verdict.isNone do
    throw <| IO.userError "out-of-bounds root accepted"

def main : IO Unit := do
  for op in parserOps do
    unless checkHead op.head op.indexArity do
      throw <| IO.userError s!"operator head disagrees with Logos: {op.name}"
    if let some b := op.binder then
      unless checkHead b.cons 0 && checkHead b.nil 0 do
        throw <| IO.userError s!"binder disagrees with Logos: {op.name}"
  for dir in [".lake/packages/Cpc/test/regress/sexp", "test/reference", "test/no-translation"] do
    for entry in ← (System.FilePath.mk dir).readDir do
      if entry.path.extension == some "cpc" then
        let ref ← if dir == "test/reference" then
            some <$> IO.FS.readFile (entry.path.withExtension "smt2")
          else pure none
        checkProof entry.fileName (← IO.FS.readFile entry.path) ref
  checkProof "literal and macro arguments"
    "(assume a (= (@bv 3 4) #b0011))(assume b (= (@var \"x\" Int) 0))(assume c (= 1/2 0.5))"
  checkProof "unknown identifier" "(assume a unknown)"
  checkProof "missing premise" "(step s :rule refl :premises (bad))"
  checkSharing
  IO.println "Parser, translation and sharing checks passed."
