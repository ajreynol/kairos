# Kairos maintainer guide

## Correctness and code generation

The [README](../README.md#correctness-and-trust) states the refinement and
soundness theorems. Lean checks the supporting proofs for the store invariant,
decodings, program logic, and generated code. During the build, `Statement.lean`
checks that the refinement and agreement statements use only definitions from
the checker and its dependencies. [Statement checks](../verification/KairosVerification/Statement.lean).

`kairos-eoc` generates 1131 of 1171 term programs, the rule dispatch, and their
proofs. It lists 0 lifted and 23 native programs in
[Programs.lean](../Kairos/Gen/Programs.lean). Lifting would compute a program in
Logos on decoded arguments. The native programs are Eunoia builtins and datatype
helpers implemented by hand in
[Kairos/Runtime/Lists.lean](../Kairos/Runtime/Lists.lean) and
[Kairos/Runtime/Datatypes.lean](../Kairos/Runtime/Datatypes.lean), with proofs
in the corresponding files in `verification/KairosVerification/Runtime/`.
The checker's template code in `Kairos/Checker/` mirrors Logos by hand.

## The executable

```sh
lake build kairos
lake exe kairos [--time] [--no-translation] [--reference=problem.smt2] proof.cpc
```

[Kairos.Parser.parseProof](../Kairos/Parser.lean) uses Logos's grammar,
operator tables, macros and rule names. Its builder interns terms directly
in a Kairos store. Assumptions and command arguments hold term IDs.
[`Input.verdict`](../Kairos/Checker/Input.lean) checks the refutation in
that store, reusing the type information computed during parsing.

After a successful refutation, `Input.translation` checks all the SMT
translation conditions on the same IDs.
`correct` exits with 0, `incorrect` with 1, and `incomplete` with 2.
If elaboration or checking runs out of resources, Kairos reports
`incomplete` and explains where it gave up on stderr.

- `--time` includes interning in the parse time and building the SMT type
  table in the translation time.
- `--no-translation` skips the side conditions to time the checker alone. If
  the checker accepts the proof, it reports `correct (translation not checked)`
  and exits with code 4. The soundness theorems for `correct` require the side
  conditions to hold.

[`Input.agrees`](../verification/KairosVerification/Checker/Input.lean)
proves agreement with Logos on the decoded input. The proof covers store
construction and cached results. Interpreting the text remains part of the
trusted parser. CI compares both builders' outputs with
`lake env lean --run test/Parser.lean` and both executables' verdicts with
`scripts/compare-logos.sh`.

## Checking against the input problem

By default, `correct` is about the assumptions the parser read out of the
proof. This trusts the proof parser to read the intended assumptions. With
`--reference=problem.smt2`, as with Ethos's option of the same name, the
conclusion concerns the assertions read from the SMT-LIB input in scope at
its query.

To generate a CPC proof that uses the reference file's declarations, run:

```sh
cvc5 --safe-mode=safe --dump-proofs --check-proofs --dag-thresh=0 \
  --proof-print-reference problem.smt2
```

For a single `unsat` response, save the commands inside the outer parentheses
as `proof.cpc`, then run `lake exe kairos --reference=problem.smt2 proof.cpc`.

- [Kairos/Reference.lean](../Kairos/Reference.lean) translates the SMT-LIB
  input into Eunoia commands. The parser reads the reference and proof
  in one state and store. Use the reference's declarations in the proof.
  Redeclaring a symbol creates a distinct symbol. The file
  documents the supported commands and syntax. As in Ethos, `define-fun` is
  asserted as an equation, numerals are rationals in real-only logics,
  `define-sort` is expanded, and attributes such as `:named` are ignored.
- The reference must have exactly one query, `check-sat` or
  `check-sat-assuming`. The latter's formulas count as assertions. Commands
  after the query leave the assertions unchanged.
- String literals must be printable ASCII, as in Ethos and cvc5. Write tabs,
  newlines, and non-ASCII characters with escapes such as `\u{9}`.
- `Input.inReference` compares each proof assumption with the assertions by
  ID. Any assumption missing from the assertions yields `incorrect`.
  `Input.translation` checks that every assertion translates
  to a Boolean SMT term.

`Input.reference_mem` proves that each accepted assumption is an assertion.
`correct___kairos_input` then establishes unsatisfiability of the parsed
assertions when all checks pass. Supply the reference through `--reference`.
A `(reference ...)` command in the proof causes a parse error.

The [planned Noesis integration](https://github.com/ajreynol/noesis/blob/ec96b96/docs/spec.md#what-comes-next)
extends the theorem to the original SMT-LIB text for the initial fragment
with one `check-sat`.

## The translation side conditions

Logos's theorem requires `TranslatableAssumptionList` and
`CmdListTranslationOk`. The executable decides these conditions and the
Boolean type requirement for reference assertions in
[`Input.translation`](../Kairos/Checker/Input.lean).

[Store.lean](../Kairos/Translate/Store.lean) visits each node once in ID
order. Its entry records the type of the translated value, the translation
as a sort, and information a parent can inspect. For example, a selector
application needs the datatype declaration and field index. A quantifier
needs the ordered list of bound variable sorts. Partial applications keep
the operator and the argument information needed to recognize a builtin
when fully applied. An invalid translation has SMT type `None`.

At build time [`derive_type`](../Kairos/Translate/Derive.lean) specializes
Logos's translation and typing equations, including intermediate SMT
operations. [`derive_rules`](../Kairos/Translate/Rules.lean) reads the
argument checks from the pinned rule table. The arity bound applies only
to discovering fixed lists of argument kinds. Ordinary rules can have
arbitrarily many arguments. [`rule_eq`](../verification/KairosVerification/Translate/Rules.lean)
checks the result for every rule and argument list, including wrong arities.

[`Input.translation_eq`](../verification/KairosVerification/Checker/Input.lean)
proves that the result is exactly the check on the decoded input.
The executable uses Logos's SMT types and typing helpers without building
`Eo.Term` or `SmtTerm` values.

### Lean clients with Logos terms

Clients that already have Logos terms can still use the memoized checks.
They preserve sharing when the tree denoted by a proof is too large to
traverse directly.

```lean
theorem kairos_check_translation_eq (assums : List Term) (cmds : CCmdList) :
    kairos_check_translation assums cmds =
      (logos_check_translatableAssumptionList assums && logos_check_cmdListTranslationOk cmds)
```

- [Open.lean](../Kairos/Translate/Open.lean) defines `derive_open`. It makes a
  one-level copy of a Logos function from its unfolding equation (`f.eq_def`)
  with recursive calls as parameters. It proves that substituting Logos's
  functions for those parameters recovers the original function. Derivation
  fails if any part of the copy can still reach a recursive call and walk the
  tree.
- [Copies.lean](../Kairos/Translate/Copies.lean) contains the copies of
  `__eo_to_smt`, `__smtx_typeof`, and the helpers through which they recurse.
- [Check.lean](../Kairos/Translate/Check.lean) fills a memo table once per shared
  node, using addresses as keys, as in
  [interning](../Kairos/Runtime/Share.lean). The entries carry proofs that they
  are Logos's values. Kairos re-derives the decision procedures from Logos's
  definitions and uses the memoized values at each argument. The equality
  theorem above follows by construction.
- [Kids.lean](../Kairos/Translate/Kids.lean) defines `derive_kids`, which derives
  the children of an `SmtTerm` node from its constructors.

[`Soundness.lean`](../verification/KairosVerification/Soundness.lean) combines
these equality theorems with Logos's lemmas on the two checks.

## Using Kairos from Lean

A Lean project can check a CPC proof inside Lean and use the result as a
theorem, as the `kairos` tactic of
[Hermeneia](https://github.com/ajreynol/hermeneia) does. Require `verification/`.
For an input `p` from `Kairos.Parser.parseProof`, use `native_decide` to show
`p.inReference = true`, `p.verdict = some true` and `p.translation = true`,
then apply `correct___kairos_input`. For inputs already parsed as Logos terms,
use `kairos_checker_verdict`, `kairos_check_translation` and
`correct___kairos_check`.

Kairos enables `precompileLibrary` in `lakefile.toml`. A file that imports it
runs the checker and Logos's parser as compiled code with the default settings
of the importing project. The first build that imports Kairos compiles that
code. On goals with large proofs this makes Hermeneia's tactic 3 to 5 times
faster from start to finish. Small goals take about the same time because
loading imports dominates.

The project must use the Logos commit that Kairos pins. `native_decide`
trusts Lean's compiler and the C compiler that comes with Lean. Kairos's own
theorems use Lean's standard axioms only.

## Two projects

Like Logos, Kairos puts the checker and verification in separate projects.
CI builds both.

| Project | What | Needs |
| --- | --- | --- |
| `.` (`Kairos`) | The checker code | Logos's `Cpc` definitions |
| `verification/` (`KairosVerification`) | Kairos's proofs through `kairos_refines_logos`, the checks on the statements' dependencies, and the composition with Logos's `correct___eo_is_refutation` (`Soundness.lean`) | The checker, Logos's `verification/`, and Mathlib |

CI reuses a successful proof check when both projects' Lean files, pins, and
options match those of the previous check.

`Soundness.lean` is the only Kairos verification file that imports Logos's
proofs and Mathlib. Logos's CI publishes its proof build for each main-branch
commit as the `build-<commit>` prerelease in cvc5/logos.
`scripts/get-logos-proofs.sh` downloads the build for the pinned commit, checks
its `SHA256SUMS`, unpacks it into `verification/.lake/packages/LogosVerification`,
and fetches Mathlib's cache. Lean loads imported modules without rechecking
their proofs, so this trusts the Logos CI run that produced the build. With no
published build installed, `lake build` in `verification/` builds Logos's
proofs from source, which takes hours.

Keep the pinned commit's `build-<commit>` release available. Logos's CI keeps
the ten most recent builds, those from the last 30 days, and those with a line
starting with `pinned` in the release notes. Add a line such as
`pinned: kairos main` to the release of the commit Kairos pins.

## Layout

| Path | What |
| --- | --- |
| `lakefile.toml`, `lake-manifest.json` | The Logos pin (package `Cpc`), the single source of truth for the CPC signature and the Ethos commit |
| `eoc/` | `kairos-eoc`, the code-generation stage, a standalone CMake project built against the pinned Ethos tree |
| `eoc/kairos_meta/` | The stage (`kairos_meta_reduce.{h,cpp}`) and its Lean templates |
| `eoc/FORK_BASE` | The upstream Ethos files the stage is forked from and the commit they were forked at |
| `Kairos/Runtime/`, `Kairos/Checker/` | Hand-written code for the store, matching and program primitives, and the checker's datatypes and functions |
| `Kairos/Parser.lean`, `Kairos/Reference.lean` | Logos parser builder for Kairos IDs and SMT-LIB reference translation |
| `Kairos/Translate/` | SMT translation checks on store IDs and a memoized API for clients with Logos terms |
| `Kairos/Gen/` | Generated code committed to the repository |
| `verification/KairosVerification/` | Proofs with the same layout. `install/split-gen.py` splits the two large generated proof files into `Gen/Programs/` and `Gen/Dispatch/` so they build in parallel. `Soundness.lean` composes Kairos's proofs with Logos's soundness theorem. |
| `install/` | Regeneration with `get-eo-compiler.sh` and `install-cpc.sh`, laid out like Logos |
| `scripts/` | Corpus generation (`gen-corpus.py`), benchmark runs (`bench.py`, one row per proof), comparison of two runs (`bench-compare.py`), summaries across checkers (`bench-summary.py`), CLI tests (`compare-logos.sh`, `test-kairos.sh`), and maintenance (`bump-logos.sh`, `doc-counts.py`, `get-logos-proofs.sh`, `kairos-loc-summary.py`, `fork-drift.sh`, `logos-rev.sh`). `kairos-loc-summary.py` counts lines of code, specification, and proof. Use `--files` for a per-file breakdown. |
| `docs/bench/<date>/` | Dated measurements with the corpus list, revisions, machine, per-proof results, and summary |
| [docs/design.md](design.md) | The design of the core and generated proofs, and the prototype's measurements |

## Building

The regeneration and verification workflow requires elan, CMake 3.12 or
newer, a C++17 compiler, GMP headers (`libgmp-dev`), Python 3, and curl or wget.

```sh
install/get-eo-compiler.sh   # the pinned Logos, its Ethos, ethos-eoc and kairos-eoc
install/install-cpc.sh       # regenerate Kairos/Gen/ (--check verifies only)
lake build                   # the checker (under a minute)
scripts/get-logos-proofs.sh  # Logos's published proof build and Mathlib's cache
(cd verification && lake build)   # Kairos's proofs
```

Lake builds as many modules at once as there are processors. The generated
proofs are split into modules of up to about 3.5 GB each. Building the proofs
with four jobs takes about 11 GB. On a machine with less than about 2.5 GB of
memory per processor, cap the build with `LEAN_NUM_THREADS=<n> lake build`.

See the [regeneration guide](../install/README.md) for the install scripts.

## Keeping up with Logos

```sh
scripts/bump-logos.sh        # the newest Logos with published proofs, or name a commit
```

The script moves the Logos pin and regenerates `Kairos/Gen/`, its proofs, and
the counts quoted in the documentation. It prints how to build and test the
result, which CI does on every push. Pass `--build` to build the checker as
part of the bump. Review the diff, then commit it. Regenerate generated files
from their sources. When a bump breaks CI, update the hand-written code or
proofs to follow the change in Logos. See the
[pin update instructions](../install/README.md#moving-the-logos-pin), and
[`scripts/README.md`](../scripts/README.md) for what to do when a step fails.

If the parser comparison flags an operator or binder, check the defined
heads in `Kairos.Parser.defn` against `Eo.parserDefn` in the pinned
`Cpc/Parser.lean`. The CPC generator assigns their indices.

The Logos pin determines the Ethos version too. `ethos-eoc` and the Ethos tree
`kairos-eoc` builds against both use the commit that the pinned Logos names as
`ETHOS_VERSION` in its `install/get-eo-compiler.sh`. This keeps Kairos on the
same compiler as the Logos it refines. To use a newer Ethos, move it in Logos
first, then bump Logos here.

## Repository maintenance

The human maintainer directs and commits the work. Lean's proof checks
establish the claims about generated code in place of line-by-line review of
generated code and proofs. CI checks `Soundness.lean` against the trusted
build of Logos's proofs published by Logos's CI for the pinned commit.
