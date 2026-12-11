module

-- the compiler specializes `parseProof` through private definitions of the parser
import all Logos.Parser.Core
public import Std.Data.TreeMap
public import Cpc.Parser

@[expose] public section

/-!
# Reading a reference input

A reference input is the SMT-LIB 2.6 problem (`*.smt2`) a proof is meant to
refute. When one is given, each assumption of the proof must be one of its
assertions. This file reads one, following Ethos (`reference` in its user
manual), so that Kairos accepts the references Ethos accepts.

It does not parse terms itself. It translates the reference into the Eunoia
commands that Logos's parser reads, and parses that translation and then the
proof in one parser state (`Logos.Parser.parseProofWithReference`), with
SMT-LIB's `let` in the translation only, as Ethos lexes `let` in a reference
file and not in a proof. So the
reference's declarations are the symbols the proof uses, and its assertions
are terms built exactly as the proof's are. The proof must therefore not
declare the reference's symbols again: a second declaration is a new symbol,
as in Ethos, and assumptions that use it match no assertion.

The translation, command by command:

* `declare-const`, `declare-fun`, `declare-sort`, `declare-datatype` and
  `declare-datatypes` are kept as they are, after the term rewriting below.
* `(assert F)` and each `Fᵢ` of `(check-sat-assuming (F₁ … Fₙ))` become the
  assumption `F`: these are the reference assertions.
* A reference must have exactly one query, `check-sat` or
  `check-sat-assuming`, as in Ethos: one with none, or with more than one, is
  refused, since a proof refutes one query, and two satisfiable queries can
  have an unsatisfiable union. The assertions are those in scope at the query
  (with a `check-sat-assuming`'s own formulas). The commands after it are not
  read, except to refuse a second query; Ethos parses them, so it also
  refuses an unsupported command there, such as `push`, which Kairos ignores.
  Neither lets them change the assertions.
* `(define-fun f ((x₁ T₁) … (xₙ Tₙ)) T t)` declares `f` and asserts
  `(forall ((x₁ T₁) … (xₙ Tₙ)) (= (f x₁ … xₙ) t))`, and with no parameters (also
  `define-const`) asserts `(= f t)`. This is Ethos's default; it does not
  expand `f` where it is used.
* `(define-sort S (X₁ … Xₙ) T)` binds `S` to the sort `T`, a function of
  `X₁ … Xₙ` if `n > 0`, as in Ethos. It is expanded during translation: a
  later use of `S`, or `(S T₁ … Tₙ)`, is replaced by `T` (with each `Xᵢ`
  replaced by `Tᵢ`). Logos's parser never sees it. A name that is a sort
  definition may not also be declared, or bound by a binder, a `let` or a
  `match` case, which Ethos would read as shadowing.
* A `let` is read by Logos's parser, as in SMT-LIB, except that its values
  are substituted as terms, without renaming. So, as in Ethos, a binder in the
  body of a `let` may not bind a variable that is free in one of its values
  (`letFree`): the binder would capture it.
* `(reset-assertions)` drops the assertions read so far.
* `set-logic`, `set-info`, `set-option`, `echo` and any `get-…` command are
  ignored, and `exit` ends the reference (an `exit` before the query leaves it
  with none, so it is refused).
* Anything else is refused: in particular `push`, `pop`, `define-fun-rec` and
  `define-funs-rec`, as in Ethos, and `reset`. Ethos accepts a `reset` before
  the query (and ignores one after it), but its `reset` also restores the
  symbol table to Ethos's builtins, dropping the CPC signature, so a
  reference that uses a CPC symbol such as `not` after a `reset` does not
  parse in Ethos either.

And the rewriting of terms and sorts, which is where SMT-LIB and Eunoia differ:

* `(! t attr …)` is `t`: attributes are ignored, as in Ethos, `:named`
  included. A label is therefore not a symbol, and a reference that uses one
  is refused, as Ethos refuses it.
* A string literal must consist of printable ASCII characters (space to
  `~`), as in Ethos and cvc5: any other character, such as a tab, a newline
  or a non-ASCII one, must be written as an escape sequence, such as
  `\u{9}`. Logos's parser reads such a character as its code point, but cvc5
  refuses the input, so it is not a problem cvc5 can have been given.
* `|s|` is `s` when `s` is a simple symbol, as SMT-LIB says, unless Logos and
  Ethos read `s` differently: a word their lexer reads as syntax, such as
  `Bool` or `let`, or a literal such as `-1` (`symbol`, which is Logos's
  `canonicalAtom`). So `|Bool|` is a symbol of its own, as in Ethos.
* `(_ bvN w)` is the binary literal of width `w` and value `N`, unless the
  reference declares a symbol `bvN`.
* `(_ f i₁ … iₙ)` is the application `(f i₁ … iₙ)`, and
  `((_ f i₁ … iₙ) a₁ … aₘ)` is `(f i₁ … iₙ a₁ … aₘ)`: in SMT-LIB `_` makes an
  indexed identifier, while in Eunoia it is higher-order application.
* In a logic whose arithmetic is over the reals only (its name contains `LRA`,
  `NRA` or `RDL`), a numeral `n` is the rational `n/1`, as SMT-LIB says for
  those logics. This is Ethos's `--normalize-num`, applied to the reference
  only: the proof's numerals, such as a rule's index arguments, are left
  alone. Indices of `_` are never rewritten.

Nothing here needs to be trusted for the proof part of the input: whatever
the proof says, the conclusion is about the reference's assertions. What is
trusted is that this file and Logos's parser read the reference faithfully.
-/

namespace Kairos.Reference

open Logos

/-- The name of the assumption that stands for the `i`-th reference assertion.
Nothing stops a proof from using such a name too. A step it names so only
renames the proof's own step; a premise naming an assertion resolves to a
position below the proof's own stack, so the checker, which runs on the proof's
assumptions alone, fails to find it. Neither can change the assertions. -/
def assertionName (i : Nat) : String := s!"|kairos.reference.{i}|"

/-- The reference, translated into Eunoia commands. -/
structure Translation where
  /-- The commands, in order: declarations, and one `assume` per assertion. -/
  cmds : Array Sexp := #[]
  /-- The number of `assume` commands in `cmds`. -/
  numAssertions : Nat := 0
  /-- Whether numerals are read as rationals (see `realLogic`). -/
  real : Bool := false
  /-- The names the reference declared or defined, for `(_ bvN w)`. -/
  declared : Std.HashSet String := {}
  /-- The sort definitions (`define-sort`), by name: the parameters, and the
  sort, already translated, in which they occur. -/
  sorts : Std.HashMap String (List String × Sexp) := {}
  /-- Whether the reference's query (`check-sat` or `check-sat-assuming`) has
  been read; the assertions are then those of the query. -/
  queried : Bool := false
  /-- Whether an `exit` ended the reference. -/
  exited : Bool := false

/-- Whether the arithmetic of an SMT-LIB logic is over the reals only. -/
def realLogic (logic : String) : Bool :=
  ["LRA", "NRA", "RDL"].any fun s => (logic.splitOn s).length > 1

/-- The value of an SMT-LIB numeral: `0`, or digits not starting with `0`. -/
def numeral? (a : String) : Option Nat :=
  if a.isEmpty || !a.all Char.isDigit || (a.length > 1 && a.startsWith "0") then none
  else a.toNat?

/-- `n` as a binary literal of width `w`, most significant bit first. -/
def binaryLiteral (w n : Nat) : String :=
  "#b" ++ String.ofList ((List.range w).reverse.map fun i =>
    if n.testBit i then '1' else '0')

/-- `|s|` is `s` when Logos reads both as one symbol in a reference input
(`Logos.Parser.canonicalAtom`, with `let` as syntax): when `s` is a simple
symbol, and neither a literal nor one of the words Ethos's lexer reads as syntax,
such as `Bool` or `let`. The translation looks names up in this spelling, so it
agrees with Logos on which names are the same. -/
def symbol (a : String) : String :=
  Logos.Parser.canonicalAtom a (lexLet := true)

/-- Replace the parameters of a sort definition by its arguments. A sort has
no binders, so this is plain substitution. -/
partial def substSort (σ : List (String × Sexp)) : Sexp → Sexp
  | .atom a => (σ.lookup a).getD (.atom a)
  | .expr ss => .expr (ss.map (substSort σ))

/-- Refuse a name a binder, a `let` or a `match` case binds when it is a sort
definition: Ethos would read it as shadowing the definition, and the
expansion would not. -/
def checkNotSort (tr : Translation) (n : Sexp) : Except String Unit :=
  match n with
  | .atom a =>
    if tr.sorts.contains (symbol a) then
      throw s!"Error: {a} is bound, but is also a sort definition (define-sort), \
        which is not supported"
    else pure ()
  | _ => pure ()

/-- All atoms of a `match` pattern. -/
partial def patternAtoms : Sexp → List Sexp
  | .atom a => [.atom a]
  | .expr ss => ss.flatMap patternAtoms

/-- The constructor and selector names a datatype declaration's body
introduces: `((C (s T) …) …)`, possibly under `(par (X …) …)`. -/
def datatypeNames : Sexp → List Sexp
  | .expr [.atom "par", _, .expr ctors] | .expr ctors =>
    ctors.flatMap fun
      | .expr (c :: sels) => c :: sels.filterMap fun | .expr (s :: _) => some s | _ => none
      | c => [c]
  | _ => []

/-- Rewrite a term or a sort of the reference into Eunoia syntax (see the
module documentation). -/
partial def term (tr : Translation) : Sexp → Except String Sexp
  | .atom a =>
    if a.startsWith "\"" then
      if a.all fun c => ' ' ≤ c && c ≤ '~' then pure (.atom a)
      else throw s!"Error: a string literal may contain only printable ASCII \
        characters; write others as escape sequences, such as \\u\{9} for tab: {a}"
    else if tr.real && (numeral? a).isSome then pure (.atom (a ++ "/1"))
    else
      let a := symbol a
      match tr.sorts[a]? with
      | some ([], body) => pure body
      | some (ps, _) => throw s!"Error: the sort {a} takes {ps.length} parameters"
      | none => pure (.atom a)
  | .expr (.atom "!" :: t :: _) => term tr t
  | .expr (.atom "_" :: rest) => indexed tr rest []
  | .expr (.expr (.atom "_" :: rest) :: args) => do
    indexed tr rest (← args.mapM (term tr))
  | .expr (.atom f :: args) => do
    match f, args with
    | "let", .expr bs :: _ =>
      bs.forM fun | .expr (x :: _) => checkNotSort tr x | _ => pure ()
    | "match", _ :: cases =>
      cases.forM fun | .expr (p :: _) => (patternAtoms p).forM (checkNotSort tr) | _ => pure ()
    | _, .expr vs :: _ =>
      if ["forall", "exists", "lambda"].contains f then
        vs.forM fun | .expr (x :: _) => checkNotSort tr x | _ => pure ()
    | _, _ => pure ()
    match tr.sorts[symbol f]? with
    | some (ps@(_ :: _), body) =>
      if ps.length != args.length then
        throw s!"Error: the sort {f} takes {ps.length} parameters, but is given {args.length}"
      return substSort (ps.zip (← args.mapM (term tr))) body
    | _ => return .expr ((← term tr (.atom f)) :: (← args.mapM (term tr)))
  | .expr ss => .expr <$> ss.mapM (term tr)
where
  /-- `((_ f i₁ … iₙ) args)`, with the arguments already rewritten. -/
  indexed (tr : Translation) (rest : List Sexp) (args : List Sexp) : Except String Sexp :=
    match rest with
    | [.atom f, .atom w] =>
      let f := symbol f
      match (if f.startsWith "bv" && !tr.declared.contains f then
          numeral? (String.ofList (f.toList.drop 2)) else none), numeral? w with
      | some n, some w =>
        if w == 0 then throw s!"Error: bit-vector literals must have positive width: (_ {f} 0)"
        else if n ≥ 2 ^ w then throw s!"Error: (_ {f} {w}) does not fit in {w} bits"
        else if args.isEmpty then pure (.atom (binaryLiteral w n))
        else throw s!"Error: the constant (_ {f} {w}) is applied to arguments"
      | _, _ => pure (.expr (.atom f :: .atom w :: args))
    | .atom f :: idxs@(_ :: _) => pure (.expr (.atom (symbol f) :: idxs ++ args))
    | _ => throw s!"Error: expected an indexed identifier (_ f i₁ … iₙ), got {Sexp.expr (.atom "_" :: rest)}"

/-- A datatype declaration's body. The parameters of `(par (X …) …)` shadow the
sort definitions of the same name. -/
def datatypeBody (tr : Translation) : Sexp → Except String Sexp
  | .expr [.atom "par", .expr ps, b] => do
    let names ← ps.mapM fun
      | .atom x => pure (symbol x)
      | p => throw s!"Error: expected a sort parameter, got {p}"
    let b ← term { tr with sorts := names.foldl (·.erase ·) tr.sorts } b
    return .expr [.atom "par", .expr (names.map .atom), b]
  | b => term tr b

/-- The name a declaration introduces. -/
def symbolName : Sexp → Except String String
  | .atom a => pure (symbol a)
  | s => throw s!"Error: expected a symbol, got {s}"

/-- `((x₁ T₁ attr…) …)`: the parameters of a `define-fun`, without attributes. -/
def params (tr : Translation) : List Sexp → Except String (List (String × Sexp))
  | [] => pure []
  | .expr (x :: ty :: _) :: rest => do
    return (← symbolName x, ← term tr ty) :: (← params tr rest)
  | s :: _ => throw s!"Error: expected a parameter and its sort, got {s}"

/-- A bound variable: its name and its sort, as the translation writes them.
Ethos and Logos identify variables by both. -/
abbrev Var := String × Sexp

/-- The binders of the translated terms: CPC's `:binder` operators. -/
def binders : List String := ["forall", "exists", "lambda"]

/--
Refuse a `let` that could capture a variable, as Ethos does (cvc5/ethos#313):
a binder, in the body of a `let`, that binds a variable free in one of that
`let`'s values. Logos's parser substitutes a `let` value as a term, so the
binder would capture the variable, where SMT-LIB renames it; the assertion
read would not be the reference's. Like Ethos, this is conservative: it does
not ask whether the `let` is used under the binder.

`env` maps a name in scope to the variables it stands for: a bound variable to
itself, a `let` name to the free variables of its value. `active` holds the
free variables of the values of the `let`s whose body the term is in. Returns
the free variables of the term.
-/
partial def letFree (env : Std.TreeMap String (List Var) compare) (active : List Var) :
    Sexp → Except String (List Var)
  | .atom a => pure (env.getD a [])
  | .expr [.atom "let", .expr bs, body] => do
    let bs ← bs.mapM fun
      | .expr [.atom x, v] => return (x, ← letFree env active v)
      | b => throw s!"Error: expected a let binding, got {b}"
    let env := bs.foldl (fun env (x, fv) => env.insert x fv) env
    let active := (bs.flatMap (·.2) ++ active).eraseDups
    letFree env active body
  | .expr [.atom q, .expr vs, body] =>
    if binders.contains q then do
      let xs : List Var ← vs.mapM fun
        | .expr [.atom x, ty] => pure (x, ty)
        | v => throw s!"Error: expected a variable and its sort, got {v}"
      if let some (x, ty) := xs.find? active.contains then
        throw s!"Error: the variable {x} of sort {ty} is bound in the scope of a let \
          whose term has it as a free variable, so the let would capture it; \
          as in Ethos, rename the bound variable"
      let fv ← letFree (xs.foldl (fun env v => env.insert v.1 [v]) env) active body
      return fv.filter (!xs.contains ·)
    else children env active [.atom q, .expr vs, body]
  | .expr ss => children env active ss
where
  children (env : Std.TreeMap String (List Var) compare) (active : List Var)
      (ss : List Sexp) : Except String (List Var) := do
    return (← ss.mapM (letFree env active)).flatten.eraseDups

namespace Translation

def push (tr : Translation) (s : Sexp) : Translation :=
  { tr with cmds := tr.cmds.push s }

def declare (tr : Translation) (name : String) (s : Sexp) : Translation :=
  { tr with cmds := tr.cmds.push s, declared := tr.declared.insert name }

/-- Assert `f`, which must not have a `let` that captures a variable
(`letFree`). -/
def assert (tr : Translation) (f : Sexp) : Except String Translation := do
  discard <| letFree {} [] f
  let name := .atom (assertionName tr.numAssertions)
  return { tr with cmds := tr.cmds.push (.expr [.atom "assume", name, f]),
                   numAssertions := tr.numAssertions + 1 }

/-- `(reset-assertions)`: drop the assertions, keep the declarations. -/
def resetAssertions (tr : Translation) : Translation :=
  { tr with
    cmds := tr.cmds.filter fun
      | .expr (.atom "assume" :: _) => false
      | _ => true
    numAssertions := 0 }

end Translation

/-- The name a declaration introduces, which must not be a sort definition:
the definition is expanded wherever the name occurs. -/
def newName (tr : Translation) (s : Sexp) : Except String String := do
  let n ← symbolName s
  if tr.sorts.contains n then
    throw s!"Error: {n} is defined as a sort (define-sort), and then declared, \
      which is not supported"
  return n

/-- `(define-fun f ((x₁ T₁) …) T t)`, or `define-const` when there are no
parameters: declare `f` and assert its definition. -/
def defineFun (tr : Translation) (f : String) (ps : List Sexp) (ty body : Sexp) :
    Except String Translation := do
  let ps ← params tr ps
  ps.forM fun (x, _) => checkNotSort tr (.atom x)
  let (ty, body) := (← term tr ty, ← term tr body)
  if ps.any (·.1 == f) then
    throw s!"Error: a parameter of the definition of {f} has the name {f}, which is not supported"
  let tr := tr.declare f (.expr [.atom "declare-fun", .atom f, .expr (ps.map (·.2)), ty])
  if ps.isEmpty then
    return ← tr.assert (.expr [.atom "=", .atom f, body])
  let vars := .expr (ps.map fun (x, t) => .expr [.atom x, t])
  let app := .expr (.atom f :: ps.map (.atom ·.1))
  tr.assert (.expr [.atom "forall", vars, .expr [.atom "=", app, body]])

/-- Translate one command. An `exit` ends the reference (`Translation.exited`). -/
def command (tr : Translation) (s : Sexp) : Except String Translation := do
  match s with
  | .expr [.atom "set-logic", .atom logic] =>
    return { tr with real := realLogic logic }
  | .expr (.atom "set-info" :: _) | .expr (.atom "set-option" :: _)
  | .expr (.atom "echo" :: _) =>
    return tr
  | .expr [.atom "check-sat"] => return { tr with queried := true }
  | .expr [.atom "exit"] => return { tr with exited := true }
  | .expr (.atom c :: _) =>
    if c.startsWith "get-" then return tr
    match s with
    | .expr [.atom "declare-const", name, ty] =>
      let n ← newName tr name
      return tr.declare n (.expr [.atom "declare-const", .atom n, ← term tr ty])
    | .expr [.atom "declare-fun", name, .expr args, ty] =>
      let n ← newName tr name
      let (args, ty) := (← args.mapM (term tr), ← term tr ty)
      return tr.declare n (.expr [.atom "declare-fun", .atom n, .expr args, ty])
    | .expr [.atom "declare-sort", name, arity] =>
      let n ← newName tr name
      return tr.declare n (.expr [.atom "declare-sort", .atom n, arity])
    | .expr [.atom "declare-datatype", name, body] =>
      let n ← newName tr name
      (datatypeNames body).forM (checkNotSort tr)
      return tr.push (.expr [.atom "declare-datatype", .atom n, ← datatypeBody tr body])
    | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] =>
      let sorts ← sorts.mapM fun
        | .expr [n, k] => do return Sexp.expr [.atom (← newName tr n), k]
        | s => throw s!"Error: expected a sort name and its arity, got {s}"
      bodies.forM fun b => (datatypeNames b).forM (checkNotSort tr)
      let bodies ← bodies.mapM (datatypeBody tr)
      return tr.push (.expr [.atom "declare-datatypes", .expr sorts, .expr bodies])
    | .expr [.atom "define-fun", name, .expr ps, ty, body] =>
      return ← defineFun tr (← newName tr name) ps ty body
    | .expr [.atom "define-const", name, ty, body] =>
      return ← defineFun tr (← newName tr name) [] ty body
    | .expr [.atom "define-sort", name, .expr vars, ty] =>
      let n ← symbolName name
      if tr.declared.contains n then
        throw s!"Error: {n} is declared, and then defined as a sort, which is not supported"
      let vars ← vars.mapM symbolName
      -- The parameters shadow the sort definitions of the same name.
      let ty ← term { tr with sorts := vars.foldl (·.erase ·) tr.sorts } ty
      return { tr with sorts := tr.sorts.insert n (vars, ty) }
    | .expr [.atom "assert", f] =>
      return ← tr.assert (← term tr f)
    | .expr [.atom "check-sat-assuming", .expr fs] =>
      let fs ← fs.mapM (term tr)
      return { ← fs.foldlM Translation.assert tr with queried := true }
    | .expr [.atom "reset-assertions"] =>
      return tr.resetAssertions
    | _ => throw s!"Error: unsupported command in a reference file: {s}"
  | _ => throw s!"Error: unsupported command in a reference file: {s}"

/-- Whether a command is a query: `check-sat` or `check-sat-assuming`. -/
def isQuery : Sexp → Bool
  | .expr (.atom "check-sat" :: _) | .expr (.atom "check-sat-assuming" :: _) => true
  | _ => false

/-- Translate a reference input into Eunoia commands. The reference must have
exactly one query, and ends at it, so that the assertions are those the query
is about; what follows it is not read, except that a second query is refused,
since a proof refutes one query and not the union of several. -/
def translate (input : String) : Except String Translation := do
  let ss ← Sexp.Parser.manySexps!.run input
  let mut tr : Translation := {}
  for s in ss do
    if tr.queried then
      if isQuery s then
        throw "Error: more than one check-sat or check-sat-assuming; \
          a reference must have exactly one query"
      if s matches .expr [.atom "exit"] then break
      continue
    -- `tr` is not used again, so the translation is updated in place: keeping
    -- it alive across the call would copy `cmds` and `declared` per command.
    tr ← command tr s
    if tr.exited then break
  if !tr.queried then
    throw "Error: expected check-sat or check-sat-assuming in a reference file"
  return tr

/-- A proof read against its reference input. -/
structure Parsed where
  /-- The reference assertions. -/
  assertions : List Eo.Term
  /-- The proof's assumptions. -/
  assums : List Eo.Term
  /-- The proof's commands. -/
  cmds : Eo.CCmdList

/--
Read `proof` against the reference input `reference`: the reference is read
first, with SMT-LIB's `let` (`Logos.Parser.parseProofWithReference`), and the
proof is read in the state it leaves, so the proof uses the reference's symbols
and must not declare them again.
-/
def parseProof (reference proof : String) : Except String Parsed := do
  let tr ← translate reference |>.mapError (s!"Error in the reference: {·}")
  let (assertions, assums, cmds) ←
    Logos.Parser.parseProofWithReference Eo.parserConfig tr.cmds.toList proof
  return { assertions, assums, cmds }

end Kairos.Reference
