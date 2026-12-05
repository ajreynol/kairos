import Cpc.Parser

/-!
# Reading a reference input

A reference input is the SMT-LIB 2.6 problem (`*.smt2`) a proof is meant to
refute. When one is given, each assumption of the proof must be one of its
assertions. This file reads one, following Ethos (`reference` in its user
manual), so that Kairos accepts the references Ethos accepts.

It does not parse terms itself. It translates the reference into the Eunoia
commands that Logos's parser reads (`Eo.parseProof`), and parses that
translation and the proof together, in one parser state. So the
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
* `(define-sort S (X₁ … Xₙ) T)` is a `define` of `S`, a macro if `n > 0`.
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

* `(! t attr …)` is `t`. If an attribute is `:named n`, then `n` is defined as
  `t` (a `define`, read where it is given, so `n` means that term wherever it is
  used later). Ethos ignores `:named`, so it refuses a reference that uses a
  label; other attributes, such as `:pattern`, are ignored by both. A label
  in the scope of a bound variable (under `let`, `forall`, `exists`, `lambda`
  or a `match` case, or in the body of a `define-fun` with parameters) is
  refused: SMT-LIB requires named terms to be closed, and a label is a global
  definition, in which the bound variables would be read as global symbols.
* A string literal must consist of printable ASCII characters (space to
  `~`), as in Ethos and cvc5: any other character, such as a tab, a newline
  or a non-ASCII one, must be written as an escape sequence, such as
  `\u{9}`. Logos's parser reads such a character as its code point, but cvc5
  refuses the input, so it is not a problem cvc5 can have been given.
* `|s|` is `s` when `s` is a simple symbol, as SMT-LIB says, unless Logos would
  read `s` differently: a reserved word such as `let`, or a literal such as
  `-1`. Logos keeps the bars of a declared name, and cvc5 prints `s`.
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
  /-- The names the reference declared, defined or labelled, for `(_ bvN w)`. -/
  declared : Std.HashSet String := {}
  /-- Whether the reference's query (`check-sat` or `check-sat-assuming`) has
  been read; the assertions are then those of the query. -/
  queried : Bool := false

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

/-- The words that Logos's parser gives a meaning of its own, which a quoted
symbol must keep its bars to avoid. -/
def reserved : List String :=
  ["_", "!", "as", "let", "exists", "forall", "match", "par", "lambda"]

/-- `|s|` is `s` when `s` is an SMT-LIB simple symbol that Logos reads as a
symbol: not a reserved word, and not starting with a digit or with `-` and a
digit (a literal). -/
def symbol (a : String) : String :=
  let cs := a.toList
  if cs.length < 3 || cs.head? != some '|' || cs.getLast? != some '|' then a else
  let s := (cs.drop 1).dropLast
  let simple (c : Char) := c.isAlphanum || "~!@$%^&*_-+=<>.?/".toList.contains c
  match s with
  | [] => a
  | c :: rest =>
    if !s.all simple || c.isDigit || reserved.contains (String.ofList s) then a
    else if c == '-' && (rest.head?.map Char.isDigit).getD false then a
    else String.ofList s

/-- Rewriting a term collects the labels it defines (`:named`), innermost
first, each with the term it names. -/
abbrev M := StateT (Array (String × Sexp)) (Except String)

/-- Rewrite a term or a sort of the reference into Eunoia syntax (see the
module documentation).

`bound` says whether the term is in the scope of a variable: under a binder,
or in the body of a `define-fun` with parameters. A `:named` term there may be
open, so it is refused, as SMT-LIB requires (and cvc5 does): a label is a
global definition, and its bound variables would otherwise be read as the
global symbols of the same name. -/
partial def termIn (tr : Translation) (bound : Bool) : Sexp → M Sexp
  | .atom a =>
    if a.startsWith "\"" then
      if a.all fun c => ' ' ≤ c && c ≤ '~' then pure (.atom a)
      else throw s!"Error: a string literal may contain only printable ASCII \
        characters; write others as escape sequences, such as \\u\{9} for tab: {a}"
    else if tr.real && (numeral? a).isSome then pure (.atom (a ++ "/1"))
    else pure (.atom (symbol a))
  | .expr (.atom "!" :: t :: attrs) => do
    let t ← termIn tr bound t
    labels bound t attrs
    return t
  | .expr (.atom "_" :: rest) => indexed tr rest []
  | .expr (.expr (.atom "_" :: rest) :: args) => do
    indexed tr rest (← args.mapM (termIn tr bound))
  -- The bindings of a `let`, and the term a `match` inspects, are outside the
  -- scope of the variables these introduce; their bodies are inside it.
  | .expr [.atom "let", .expr bs, body] => do
    let bs ← bs.mapM fun
      | .expr [x, t] => do return Sexp.expr [← termIn tr bound x, ← termIn tr bound t]
      | b => termIn tr bound b
    return .expr [.atom "let", .expr bs, ← termIn tr true body]
  | .expr (.atom "match" :: t :: cases) => do
    return .expr (.atom "match" :: (← termIn tr bound t) :: (← cases.mapM (termIn tr true)))
  | .expr (.atom b :: rest) =>
    let bound := bound || ["forall", "exists", "lambda"].contains b
    return .expr ((← termIn tr bound (.atom b)) :: (← rest.mapM (termIn tr bound)))
  | .expr ss => .expr <$> ss.mapM (termIn tr bound)
where
  /-- Record the `:named` attributes among `attrs`, labels of `t`. -/
  labels (bound : Bool) (t : Sexp) : List Sexp → M Unit
    | .atom ":named" :: .atom n :: rest => do
      if bound then
        throw s!"Error: the term named {n} is in the scope of a bound variable, \
          which SMT-LIB does not allow"
      modify (·.push (symbol n, t))
      labels bound t rest
    | .atom ":named" :: s :: _ => throw s!"Error: expected a symbol after :named, got {s}"
    | _ :: rest => labels bound t rest
    | [] => pure ()
  /-- `((_ f i₁ … iₙ) args)`, with the arguments already rewritten. -/
  indexed (tr : Translation) (rest : List Sexp) (args : List Sexp) : M Sexp :=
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

/-- Rewrite a term or a sort outside the scope of any bound variable. -/
def term (tr : Translation) : Sexp → M Sexp := termIn tr false

/-- The name a declaration introduces. -/
def symbolName : Sexp → Except String String
  | .atom a => pure (symbol a)
  | s => throw s!"Error: expected a symbol, got {s}"

/-- `((x₁ T₁ attr…) …)`: the parameters of a `define-fun`, without attributes. -/
def params (tr : Translation) : List Sexp → M (List (String × Sexp))
  | [] => pure []
  | .expr (x :: ty :: _) :: rest => do
    return (← symbolName x, ← term tr ty) :: (← params tr rest)
  | s :: _ => throw s!"Error: expected a parameter and its sort, got {s}"

namespace Translation

def push (tr : Translation) (s : Sexp) : Translation :=
  { tr with cmds := tr.cmds.push s }

def declare (tr : Translation) (name : String) (s : Sexp) : Translation :=
  { tr with cmds := tr.cmds.push s, declared := tr.declared.insert name }

def assert (tr : Translation) (f : Sexp) : Translation :=
  let name := .atom (assertionName tr.numAssertions)
  { tr with cmds := tr.cmds.push (.expr [.atom "assume", name, f]),
            numAssertions := tr.numAssertions + 1 }

/-- `(reset-assertions)`: drop the assertions, keep the declarations. -/
def resetAssertions (tr : Translation) : Translation :=
  { tr with
    cmds := tr.cmds.filter fun
      | .expr (.atom "assume" :: _) => false
      | _ => true
    numAssertions := 0 }

/-- Run a rewriting, and define the labels it collected, so that they come
before the command that uses its result. -/
def rewrite (tr : Translation) (f : Translation → M α) : Except String (α × Translation) := do
  let (a, labels) ← (f tr).run #[]
  return (a, labels.foldl (fun tr (n, t) =>
    tr.declare n (.expr [.atom "define", .atom n, .expr [], t])) tr)

end Translation

/-- `(define-fun f ((x₁ T₁) …) T t)`, or `define-const` when there are no
parameters: declare `f` and assert its definition. -/
def defineFun (tr : Translation) (f : String) (ps : List Sexp) (ty body : Sexp) :
    Except String Translation := do
  let ((ps, ty, body), tr) ← tr.rewrite fun tr => do
    return (← params tr ps, ← term tr ty, ← termIn tr (!ps.isEmpty) body)
  if ps.any (·.1 == f) then
    throw s!"Error: a parameter of the definition of {f} has the name {f}, which is not supported"
  let tr := tr.declare f (.expr [.atom "declare-fun", .atom f, .expr (ps.map (·.2)), ty])
  if ps.isEmpty then
    return tr.assert (.expr [.atom "=", .atom f, body])
  let vars := .expr (ps.map fun (x, t) => .expr [.atom x, t])
  let app := .expr (.atom f :: ps.map (.atom ·.1))
  return tr.assert (.expr [.atom "forall", vars, .expr [.atom "=", app, body]])

/-- Translate one command. `none` means the reference ends here (`exit`). -/
def command (tr : Translation) (s : Sexp) : Except String (Option Translation) := do
  match s with
  | .expr [.atom "set-logic", .atom logic] =>
    return some { tr with real := realLogic logic }
  | .expr (.atom "set-info" :: _) | .expr (.atom "set-option" :: _)
  | .expr (.atom "echo" :: _) =>
    return some tr
  | .expr [.atom "check-sat"] => return some { tr with queried := true }
  | .expr [.atom "exit"] => return none
  | .expr (.atom c :: _) =>
    if c.startsWith "get-" then return some tr
    match s with
    | .expr [.atom "declare-const", name, ty] =>
      let n ← symbolName name
      let (ty, tr) ← tr.rewrite (term · ty)
      return some (tr.declare n (.expr [.atom "declare-const", .atom n, ty]))
    | .expr [.atom "declare-fun", name, .expr args, ty] =>
      let n ← symbolName name
      let ((args, ty), tr) ← tr.rewrite fun tr => do
        return (← args.mapM (term tr), ← term tr ty)
      return some (tr.declare n (.expr [.atom "declare-fun", .atom n, .expr args, ty]))
    | .expr [.atom "declare-sort", name, arity] =>
      let n ← symbolName name
      return some (tr.declare n (.expr [.atom "declare-sort", .atom n, arity]))
    | .expr [.atom "declare-datatype", name, body] =>
      let n ← symbolName name
      let (body, tr) ← tr.rewrite (term · body)
      return some (tr.push (.expr [.atom "declare-datatype", .atom n, body]))
    | .expr [.atom "declare-datatypes", .expr sorts, .expr bodies] =>
      let sorts ← sorts.mapM fun
        | .expr [n, k] => do return Sexp.expr [.atom (← symbolName n), k]
        | s => throw s!"Error: expected a sort name and its arity, got {s}"
      let (bodies, tr) ← tr.rewrite (bodies.mapM <| term ·)
      return some (tr.push (.expr [.atom "declare-datatypes", .expr sorts, .expr bodies]))
    | .expr [.atom "define-fun", name, .expr ps, ty, body] =>
      return some (← defineFun tr (← symbolName name) ps ty body)
    | .expr [.atom "define-const", name, ty, body] =>
      return some (← defineFun tr (← symbolName name) [] ty body)
    | .expr [.atom "define-sort", name, .expr vars, ty] =>
      let n ← symbolName name
      let vars ← vars.mapM fun v => do
        return Sexp.expr [.atom (← symbolName v), .atom "Type"]
      let (ty, tr) ← tr.rewrite (term · ty)
      return some (tr.declare n (.expr [.atom "define", .atom n, .expr vars, ty]))
    | .expr [.atom "assert", f] =>
      let (f, tr) ← tr.rewrite (term · f)
      return some (tr.assert f)
    | .expr [.atom "check-sat-assuming", .expr fs] =>
      let (fs, tr) ← tr.rewrite (fs.mapM <| term ·)
      return some { fs.foldl Translation.assert tr with queried := true }
    | .expr [.atom "reset-assertions"] =>
      return some tr.resetAssertions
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
    match ← command tr s with
    | some tr' => tr := tr'
    | none => break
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
first, and the proof is read in the state it leaves, so the proof uses the
reference's symbols and must not declare them again.
-/
def parseProof (reference proof : String) : Except String Parsed := do
  let tr ← translate reference |>.mapError (s!"Error in the reference: {·}")
  let text := Sexp.serializeMany tr.cmds.toList
  match Eo.parseProof (text ++ "\n" ++ proof) with
  | .ok (assums, cmds) =>
    return { assertions := assums.take tr.numAssertions,
             assums := assums.drop tr.numAssertions, cmds }
  | .error e =>
    -- Say whether it is the reference or the proof that does not parse.
    match Eo.parseProof text with
    | .error e => throw s!"Error in the reference: {e}"
    | .ok _ => throw e

end Kairos.Reference
