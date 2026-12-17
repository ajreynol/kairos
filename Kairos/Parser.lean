module

public import Kairos.Checker.Input
-- Specialize the generic parser to the store monad.
import all Logos.Parser

@[expose] public section

/-!
Logos supplies the grammar, CPC tables, scoping and datatype elaboration.
The builder returns Kairos IDs. All operations that can change the store go
through `runOp`, including the generated CPC programs used during elaboration.
-/

namespace Kairos.Parser

open Eo SmtEval Kairos.Gen Kairos.Checker

abbrev State := { σ : Store // Built σ }
abbrev M := EStateM Err State

def initial : State := ⟨Store.init, .init⟩

/-- Only successful calls need a new store. In particular, there is no need
to keep another reference to its arrays for error recovery. -/
@[inline] def runOp (op : K Id) (ok : Nat → Bool)
    (step : ∀ {σ σ' : Store} {i : Id}, Built σ → ok σ.size = true →
      op σ = .ok i σ' → Built σ') : M Id := fun ⟨σ, h⟩ =>
  if hv : ok σ.size then
    match e : op σ with
    | .ok i σ' => .ok i ⟨σ', step h hv e⟩
    | .error err _ => .error err initial
  else .error .fuel initial

@[inline] def node (n : Node) : M Id :=
  runOp (intern n) (fun size => n.children.all (· < size))
    fun h hv => Built.node h (fun j hj => of_decide_eq_true (List.all_eq_true.mp hv j hj))

@[inline] def app (f a : Id) : M Id :=
  runOp (intern (.Apply f a)) (fun size => f < size && a < size) fun h hv =>
    Built.node h (by simpa [Node.children] using hv)

def typeOf (t : Id) : M Id :=
  runOp (k__eo_typeof defaultFuel t) (fun size => t < size)
    fun h ht => Built.typeOf h (of_decide_eq_true ht)

def typedNil (op ty : Id) : M Id :=
  runOp (k__eo_nil defaultFuel op ty) (fun size => op < size && ty < size)
    fun h hv => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact Built.nil h hv.1 hv.2

/-- The defined heads of `Eo.parserDefn`. Definitions are indexed by the
generated CPC table, including the list constructor and nil of binders. -/
def defn : Nat → List Id → M (Option Id)
  | 0, [] => some <$> node .__eo_List_cons
  | 1, [] | 3, [] => some <$> node .__eo_List_nil
  | 2, [] => some <$> node .__eo_List
  | 4, [] => some <$> node (.Binary 0 0)
  | 5, [] => do return some (← app (← node (.UOp .Seq)) (← node (.UOp .Char)))
  | 6, [] => do return some (← app (← node (.UOp .str_to_re)) (← node (.String [])))
  | 7, [value, w] => do return some (← app (← node (.UOp1 .int_to_bv w)) value)
  | 8, [s, ty] => some <$> node (.Var s ty)
  | _, _ => pure none

def head : ParserHead → List Id → M (Option Id)
  | .bool, [] => some <$> node .Bool
  | .boolFalse, [] => pure (some 2)
  | .boolTrue, [] => pure (some 1)
  | .funType, [] => some <$> node .FunType
  | .listCons, [] => some <$> node .__eo_List_cons
  | .listNil, [] => some <$> node .__eo_List_nil
  | .uop op, [] => some <$> node (.UOp op)
  | .uop1 op, [i] => some <$> node (.UOp1 op i)
  | .uop2 op, [i, j] => some <$> node (.UOp2 op i j)
  | .uop3 op, [i, j, k] => some <$> node (.UOp3 op i j k)
  | .defn i, idxs => defn i idxs
  | _, _ => pure none

def literal : Logos.Parser.Literal → Node
  | .numeral n => .Numeral n
  | .rational n d => .Rational (native_mk_rational n d)
  | .string codes => .String codes
  | .binary w v => .Binary w v

/-- Intern the sort of sorts once, so the parser's pure `isType` can compare IDs. -/
def builder (typeId : Id) : Logos.Parser.Builder M ParserHead Id where
  head := head
  nil op seed := do
    let ty ← match seed with
      | none => pure typeId
      | some t => typeOf t
    typedNil op ty
  app f args := args.foldlM app f
  literal l := some <$> node (literal l)
  type := pure typeId
  isType t := t == typeId
  usort i := node (.USort i)
  uconst _ i ty := node (.UConst i ty)
  var := some fun name ty => do node (.Var (← node (.String (native_string_lit name))) ty)

/-- A Kairos datatype declaration already has the shape of a parser block. -/
def datatypeTerms : Logos.Parser.DatatypeTerms M Id where
  Name := native_String
  nameBEq := inferInstance
  name := native_string_lit
  view i := do
    match (← get).val.view i with
    | .Apply f a => return .apply f a
    | .DatatypeTypeRef p => return .ref p
    | .DatatypeType s dd => return .datatype s dd
    | .DtcAppType t u => return .constructorType t u
    | .DtCons s dd k => return .constructor s dd k
    | .DtSel s dd k j => return .selector s dd k j
    | .UOp1 op index => return .indexed (fun j => node (.UOp1 op j)) index
    | _ => return .atom i
  build
    | .apply f a => app f a
    | .ref p => node (.DatatypeTypeRef p)
    | .datatype s dd => node (.DatatypeType s dd)
    | .constructorType t u => node (.DtcAppType t u)
    | .constructor s dd k => node (.DtCons s dd k)
    | .selector s dd k j => node (.DtSel s dd k j)
    | .indexed rebuild index => rebuild index
    | .atom i => pure i
  typeOf := typeOf
  stuck := 0

def premises (ps : List Nat) : CIndexList :=
  ps.foldr (fun i rest => .cons (Int.ofNat i) rest) .nil

def commands : Logos.Parser.Commands Id CRule KCmd KCmdList where
  rule := Eo.parserCommands.rule
  assumePush := .assume_push
  step r args ps := .step r (args.foldr .cons .nil) (premises ps)
  stepPop r args ps := .step_pop r (args.foldr .cons .nil) (premises ps)
  checkProven := some .check_proven
  cmdList := (·.foldr .cons .nil)

def config (typeId : Id) : Logos.Parser.Config M ParserHead Id CRule KCmd KCmdList where
  ops := parserOps
  macros := parserMacros
  builder := builder typeId
  commands := commands
  datatypeTerms := some datatypeTerms

/-- Parse the reference and proof in one state. The outer error is a syntax
or elaboration error. `none` means that a store computation gave up. -/
def parseProof (proof : String) (reference : Option String := none) :
    Except String (Option Input) := do
  let refs ← match reference with
    | none => pure []
    | some r => do
      let tr ← (Reference.translate r).mapError (s!"Error in the reference: {·}")
      pure tr.cmds.toList
  let parse : M _ := do
    let typeId ← node .Type
    (Logos.Parser.parseProofWithReference (config typeId) refs proof).run
  match parse initial with
  | .error .. => return none
  | .ok (.error e) _ => throw e
  | .ok (.ok (assertions, assums, cmds)) ⟨σ, h⟩ =>
    return some ⟨σ, h, reference.map (fun _ => assertions), assums, cmds⟩

end Kairos.Parser
