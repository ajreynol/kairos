# Kairos maintainer guide

## Correctness and code generation

Kairos checks the full CPC calculus of the pinned Logos. Lean proves refinement
using only its standard axioms.

```lean
theorem kairos_refines_logos (F : CArgList) (C : CCmdList) :
    kairos_checker_is_refutation F C = true → __eo_checker_is_refutation F C = true
```

[Soundness.lean](../verification/KairosVerification/Soundness.lean) composes
refinement with Logos's soundness theorem. If the translation side conditions
hold, the assumptions are unsatisfiable.

```lean
theorem correct___kairos_is_refutation (F : CArgList) (C : CCmdList) :
    TranslatableAssumptionList F -> CmdListTranslationOk C ->
    kairos_checker_is_refutation F C = true ->
    eo_satisfiability (argListAssumes F) false
```

The statements refer to Logos's definitions and the checker code that runs
(`kairos_checker_is_refutation`). Lean checks the proofs for the store
invariant, decodings, program logic, and generated code. Checking the generated
proofs keeps the generator outside the trusted base.
[Statement.lean](../verification/KairosVerification/Statement.lean) checks
during the build that the refinement statement uses only definitions from the
checker and its dependencies.

`kairos-eoc` generates 1139 of 1182 term programs, the rule dispatch, and their
proofs. It lists 0 lifted and 24 native programs in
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

`kairos` reads a CPC proof in s-expression syntax with Logos's parser, checks
it with Kairos's checker, and decides Logos's two translation side conditions.
Its verdicts and exit codes match Logos's `logos` executable. `correct` exits
with 0, `incorrect` with 1, and `incomplete` with 2.

- `--time` reports each phase on stderr.
- `--no-translation` skips the side conditions to time the checker alone. If
  the checker accepts the proof, it reports `correct (translation not checked)`
  and exits with code 4. The soundness theorems for `correct` require the side
  conditions to hold.

`scripts/compare-logos.sh [paths]` runs both executables over a set of proofs
and reports differences. CI runs it on Logos's regressions.

## Checking against the input problem

By default, `correct` is about the assumptions the parser read out of the
proof. This trusts the proof parser to read the intended assumptions. With
`--reference=problem.smt2`, as with Ethos's option of the same name, the
conclusion concerns the assertions of the SMT-LIB input in scope at its query.

- [Kairos/Reference.lean](../Kairos/Reference.lean) translates the SMT-LIB
  input into the Eunoia commands Logos's parser reads, then parses both the
  reference and the proof in one parser state. Use the reference's declarations
  in the proof, since redeclaring a symbol creates a distinct symbol. The file
  documents the supported commands and syntax. As in Ethos, `define-fun` is
  asserted as an equation, numerals are rationals in real-only logics,
  `define-sort` is expanded, and attributes such as `:named` are ignored.
- The reference must have exactly one query, `check-sat` or
  `check-sat-assuming`. The latter's formulas count as assertions. Commands
  after the query leave the assertions unchanged.
- String literals must be printable ASCII, as in Ethos and cvc5. Write tabs,
  newlines, and non-ASCII characters with escapes such as `\u{9}`.
- `kairos_in_reference` compares each proof assumption with the assertions by
  interned ID in
  [Kairos/Checker/Reference.lean](../Kairos/Checker/Reference.lean). Any
  assumption missing from the assertions yields `incorrect`.
  `kairos_check_reference_translation` checks that every assertion translates
  to a Boolean SMT term.

In the verification project, `kairos_in_reference_sound` proves that each
accepted assumption is an assertion, and `correct___kairos_check_reference`
proves that the assertions are then unsatisfiable. This trusts
`Kairos/Reference.lean` and Logos's term parser to read the reference. Supply
the reference through `--reference`. A `(reference ...)` command in the proof
causes a parse error.

## The translation side conditions

Logos's theorem requires an SMT-LIB translation for the assumptions and rule
arguments (`TranslatableAssumptionList` and `CmdListTranslationOk`). Logos
checks them by computing `__smtx_typeof (__eo_to_smt t)`, which walks `t` as a
tree. Real proofs share terms, and expanding them into trees can produce
10^40 nodes or more. Kairos decides the same propositions with each shared
object translated and typed once.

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

`Soundness.lean` combines the equality theorem with Logos's lemmas on the two
checks. `correct___kairos_check` states that what `kairos` reports as `correct`
is unsatisfiable.

## Using Kairos from Lean

A Lean project can check a CPC proof inside Lean and use the result as a
theorem, as the `kairos` tactic of
[Hermeneia](https://github.com/ajreynol/hermeneia) does. Require `verification/`,
parse the proof with Logos's `parseProof`, decide the two checks by
`native_decide`, and conclude with `correct___kairos_check` (`Soundness.lean`).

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
| `Kairos/Translate/` | The translation checks using one-level copies of Logos's `__eo_to_smt` and `__smtx_typeof`, with results memoized by address |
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
[pin update instructions](../install/README.md#moving-the-logos-pin).

The Logos pin determines the Ethos version too. `ethos-eoc` and the Ethos tree
`kairos-eoc` builds against both use the commit that the pinned Logos names as
`ETHOS_VERSION` in its `install/get-eo-compiler.sh`. This keeps Kairos on the
same compiler as the Logos it refines. To use a newer Ethos, move it in Logos
first, then bump Logos here.

## Repository maintenance

The `anoieu / policy` CI job checks the repository against Eunoia ecosystem
policy contract 1. The human maintainer directs and commits the work. Lean's
proof checks establish the claims about generated code in place of line-by-line
review of generated code and proofs. CI checks `Soundness.lean` against the
trusted build of Logos's proofs published by Logos's CI for the pinned commit.
