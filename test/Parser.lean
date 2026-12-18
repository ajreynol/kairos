import Kairos.Parser
import Kairos.Translate.Check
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

/-- Compare individual entries, including partially applied operators. A
single invalid assumption could otherwise hide errors later in a proof. Only
use the tree-based specification on these small inputs. -/
def checkEntries (name : String) (σ : Store) : IO Unit := do
  let table := Translate.Direct.table σ
  let terms := Input.terms σ.nodes
  for i in [:σ.size] do
    let x := terms[i]?.getD .Stuck
    let a := Translate.Direct.get table i
    unless a.type == Smtm.__smtx_typeof (__eo_to_smt x) &&
        a.sort == __eo_to_smt_type x && a.list == __eo_translatable_list x &&
        a.elements == __eo_to_smt_typed_list_elem_type x do
      throw <| IO.userError s!"{name}: different translation at node {i}: {repr x}"

/-- The parser regressions do not exercise all of the special translation
cases or malformed inputs to the rule checks. -/
def checkSpecial : IO Unit := do
  let zero := Term.Numeral 0
  let one := Term.Numeral 1
  let str := Term.Apply (.UOp .Seq) (.UOp .Char)
  let xs := [Term.Var (.String [120]) (.UOp .Int), .Var (.String [121]) .Bool].foldr
    (fun t r => .Apply (.Apply .__eo_List_cons t) r) Term.__eo_List_nil
  let q := Term.Apply (.Apply (.UOp .forall) xs) (.Boolean true)
  let pair := Term.Apply (.Apply (.UOp .tuple) zero)
    (.Apply (.Apply (.UOp .tuple) (.Boolean false)) (.UOp .tuple_unit))
  let re := Term.Apply (.Apply (.UOp .re_concat) (.UOp .re_all))
    (.Apply (.Apply (.UOp .re_concat) (.UOp .re_none)) (.UOp .re_allchar))
  let dd := DatatypeDecl.cons [68] (.sum (.cons (.UOp .Int) .unit) .null) .nil
  let cons := Term.DtCons [68] dd 0
  let sel := Term.DtSel [68] dd 0 0
  let terms : List Term := [
    .UOp2 ._at_quantifiers_skolemize q one, .UOp2 ._at_quantifiers_skolemize q (.Numeral 2),
    .Apply (.Apply (.UOp .exists) .__eo_List_nil) q, .Apply (.Apply (.UOp .lambda) xs) one,
    .Apply (.UOp1 .tuple_select one) pair, .Apply (.Apply (.UOp1 .tuple_update zero) pair) one,
    .Apply sel (.Apply cons zero), .Apply (.Apply (.UOp1 .update sel) (.Apply cons one)) zero,
    .Apply (.UOp1 .is cons) (.Apply cons zero), .Apply (.UOp1 .is sel) (.Apply cons zero),
    .UOp3 ._at_re_unfold_pos_component (.String []) re one, .UOp3 ._at_witness_string_length str one zero,
    .Apply (.UOp1 ._at_bit one) (.Binary 2 3), .Apply (.UOp2 .extract zero one) (.Binary 2 3),
    .UOp1 .set_empty (.Apply (.UOp .Set) .Bool), .UOp1 .seq_empty str,
    .Apply (.Apply (.Apply (.Apply (.UOp ._at_strings_replace_all_result) (.String []))
      (.String [])) (.String [])) zero]
  let .ok _ σ := (terms.mapM internTerm) Store.init
    | throw <| IO.userError "could not intern translation examples"
  checkEntries "special operators" σ
  let .ok t σ := internTerm str σ | throw <| IO.userError "missing sort"
  let table := Translate.Direct.table σ
  let step := fun r (args : List Id) =>
    Translate.Direct.cmd table (.step r (args.foldr .cons .nil) .nil)
  unless step .exists_string_length [t, 1, 2] && !step .exists_string_length [1, t, 2] &&
      step .seq_len_unit [1] && !step .seq_len_unit [t] && !step .seq_len_unit [1, 2] &&
      step .distinct_binary_elim [1, 2] && !step .distinct_binary_elim [t, 2] &&
      !step .instantiate [σ.size] && !step .chain_resolution [] do
    throw <| IO.userError "wrong argument roles or arity"

def checkProof (name proof : String) (reference : Option String := none) : IO Unit := do
  let expected : Except String Reference.Parsed := match reference with
    | none => (Eo.parseProof proof).map fun (ts, cs) => ⟨[], ts, cs⟩
    | some r => Reference.parseProof r proof
  match expected, Kairos.Parser.parseProof proof reference with
  | .error a, .error b =>
    unless a == b do throw <| IO.userError s!"{name}: different parse errors: {a} / {b}"
  | .ok a, .ok (some p) =>
    checkEntries name p.store
    let b := p.toLogos
    unless p.assertions.isSome == reference.isSome && a.assertions == b.assertions &&
        a.assums == b.assums && a.cmds == b.cmds do
      throw <| IO.userError s!"{name}: different assertions, assumptions or commands"
    let expected := Translate.kairos_check_reference_translation a.assertions a.assums a.cmds
    unless p.translation == expected && p.directTranslation == some expected do
      throw <| IO.userError s!"{name}: different translation result"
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
  proof := proof ++ "(define x () (forall ((a Int)) t50))(assume p x)(assume q (not x))(step s false :rule contra :premises (p q))"
  let .ok (some p) := Kairos.Parser.parseProof proof
    | throw <| IO.userError "shared proof failed to parse"
  unless p.store.size < 500 && p.verdict == some true && p.translation do
    throw <| IO.userError "sharing lost in parsing, checking or translation"
  let invalid := p.store.size
  unless !{ p with assums := [invalid] }.translation &&
      !{ p with assertions := some [invalid] }.translation &&
      { p with assums := [invalid] }.verdict.isNone &&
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
  checkSpecial
  checkSharing
  IO.println "Parser, translation and sharing checks passed."
