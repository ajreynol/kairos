# Kairos

A fast CPC proof checker in Lean that is generated from CPC and proven to
refine [Logos](https://github.com/cvc5/logos). See [docs/vision.md](docs/vision.md) for
the goals, the correctness argument, and how it is compared with
[Pathos](https://github.com/daniel-larraz/pathos).

**Status: full CPC.** Kairos checks proofs in the CPC calculus of the pinned
Logos (all 634 rules), and is proven to accept only what Logos accepts:

```lean
theorem kairos_refines_logos (F : CArgList) (C : CCmdList) :
    kairos_checker_is_refutation F C = true → __eo_checker_is_refutation F C = true
```

with Lean's standard axioms only. With Logos's soundness theorem
(`verification/KairosVerification/Soundness.lean`), the assumptions are then
unsatisfiable:

```lean
theorem correct___kairos_is_refutation (F : CArgList) (C : CCmdList) :
    TranslatableAssumptionList F -> CmdListTranslationOk C ->
    kairos_checker_is_refutation F C = true ->
    eo_satisfiability (argListAssumes F) false
```

**Kairos adds nothing to what must be trusted.** These statements mention only
Logos's definitions and Kairos's checker (`kairos_checker_is_refutation`, the
code that runs); everything else of Kairos — its store invariant, decodings,
program logic, the generator, and the generated proofs — is checked by Lean,
not trusted. `verification/KairosVerification/Statement.lean` checks in the
build that the central statement depends on no definition of the verification
project.

**Speed.** On 553 proofs of SMT-LIB 2026 benchmarks by cvc5 in safe mode
([docs/bench/2026-12-11](docs/bench/2026-12-11/README.md)), Kairos checks all
553. On the 489 that all three checkers decided, it took 55 s, against 725 s
for Logos and 64 s for Ethos. It agrees with Logos on every proof Logos
decides, and checks the 64 that Logos times out on.

`kairos-eoc` generates the term programs (1139 of 1182; none lifted, i.e.
computed by Logos on decoded arguments, and 24 native, i.e. Eunoia builtins
and datatype helpers hand-written in `Kairos/Runtime/Lists.lean` and
`Kairos/Runtime/Datatypes.lean` with their proofs; the generated file lists
them), the rule dispatch, and all their proofs. The checker's template part is
mirrored by hand (`Kairos/Checker/`).

## The executable

```sh
lake build kairos
lake exe kairos [--time] [--no-translation] [--reference=problem.smt2] proof.cpc
```

`kairos` reads a CPC proof in s-expression syntax with Logos's parser, checks
it with Kairos's checker, and decides Logos's two translation side conditions
(`Kairos/Translate/`, below), so
its verdicts and exit codes are those of Logos's `logos`: `correct` (0),
`incorrect` (1), `incomplete` (2). `--time` reports each phase on stderr;
`--no-translation` skips the side conditions, to time the checker
alone, and then reports an accepted proof as `correct (translation not
checked)` with exit code 4, since the theorems cover `correct` only when the
side conditions hold. `scripts/compare-logos.sh [paths]` runs both executables over a set of
proofs and reports any difference (CI runs it on Logos's regressions).

## Checking against the input problem

```sh
lake exe kairos --reference=problem.smt2 proof.cpc
```

Without a reference, `correct` is about the assumptions the parser read out of
the proof, so the parser of proofs must be trusted to have read the intended
ones. With `--reference`, as with Ethos's option of the same name, it is about
the assertions of the SMT-LIB input instead (those in scope at its query), and
the proof's own text no longer matters to what is concluded:

* `Kairos/Reference.lean` reads the `*.smt2` file, following Ethos: it
  translates it into the Eunoia commands Logos's parser reads, and parses that
  and the proof in one parser state. So the reference declares the symbols, and
  the proof must not declare them again. Its user manual lists the commands and
  syntax supported (`define-fun` is asserted as an equation, numerals are
  rationals in real-only logics, `define-sort` is expanded, and attributes,
  `:named` included, are ignored, as in Ethos).
* The reference must have exactly one query (`check-sat` or
  `check-sat-assuming`), as in Ethos, and it ends there: `correct` means that
  the assertions in scope at the query, with a `check-sat-assuming`'s
  formulas, are unsatisfiable. A reference with no query or with two is
  refused, and commands after the query do not change the assertions.
* String literals must be printable ASCII, as in Ethos and cvc5: a tab, a
  newline or a non-ASCII character must be written as an escape such as
  `\u{9}`.
* Every assumption must be an assertion, compared by interned id
  (`kairos_in_reference`, `Kairos/Checker/Reference.lean`), and every
  assertion must translate to a Boolean SMT term
  (`kairos_check_reference_translation`). An assumption that is not an
  assertion makes the verdict `incorrect`.

`kairos_in_reference_sound` (verification) proves that an accepted assumption
is an assertion; `correct___kairos_check_reference` (`Soundness.lean`) that the
assertions are then unsatisfiable. What is trusted becomes the reading of the
reference: `Kairos/Reference.lean` and Logos's parser of terms. A
`(reference ...)` command inside a proof is not supported: it is a parse
error, and the reference is given only with `--reference`.

## The translation side conditions

Logos's theorem has two hypotheses besides the refutation: every assumption
and rule argument has an SMT-LIB translation (`TranslatableAssumptionList`,
`CmdListTranslationOk`). Logos decides them by computing
`__smtx_typeof (__eo_to_smt t)`, which walks `t` as a tree; on real proofs,
whose terms are DAGs, that tree can have 10^40 nodes and more. Kairos decides
the same propositions (`kairos_check_translation`) with each shared object
translated and typed once:

```lean
theorem kairos_check_translation_eq (assums : List Term) (cmds : CCmdList) :
    kairos_check_translation assums cmds =
      (logos_check_translatableAssumptionList assums && logos_check_cmdListTranslationOk cmds)
```

* `Kairos/Translate/Open.lean`: `derive_open` makes a one-level copy of a
  Logos function from its unfolding equation (`f.eq_def`), with the recursive
  calls as parameters, and proves that it is the function when they are
  instantiated with Logos's own. It fails if anything left in the copy can
  still reach one of those calls, so no tree walk can hide in it.
* `Kairos/Translate/Copies.lean`: the copies of `__eo_to_smt`,
  `__smtx_typeof` and the helpers through which they recurse.
* `Kairos/Translate/Check.lean`: the memo (by address, as for interning,
  `Kairos/Runtime/Share.lean`), whose entries carry the proof that they are
  Logos's values; filling it once per shared node; and the decision procedures,
  re-derived from Logos's definitions with the memo deciding each argument.
  The theorem above holds by construction.
* `Kairos/Translate/Kids.lean`: `derive_kids`, the children of a node of
  `SmtTerm`, derived from its constructors.

`verification/KairosVerification/Soundness.lean` composes it with Logos's
lemmas on the two checks:
`correct___kairos_check` states that what `kairos` reports as `correct` is
unsatisfiable.

## Using Kairos from Lean

A Lean project can check a CPC proof inside Lean and use the result as a
theorem, as the `kairos` tactic of
[Hermeneia](https://github.com/ajreynol/hermeneia) does: require
`verification/`, parse the proof with Logos's `parseProof`, decide the two
checks by `native_decide`, and conclude with `correct___kairos_check`
(`Soundness.lean`).

Kairos is precompiled (`precompileLibrary` in `lakefile.toml`): a file that
imports it runs the checker, and Logos's parser, as compiled code rather than in
Lean's interpreter, with nothing to set in the importing project. On goals with
large proofs this makes Hermeneia's tactic 3 to 5 times faster from start to
finish; small goals, where loading the imports dominates, take as long as
before. The first build that imports Kairos compiles that code.

The project must use the Logos commit that Kairos pins. As always with
`native_decide`, Lean's compiler is trusted, and here also the C compiler that
comes with Lean; Kairos's own theorems do not use `native_decide`.

## Two projects

Laid out like Logos (checker apart from verification):

| Project | What | Needs | CI |
| --- | --- | --- | --- |
| `.` (`Kairos`) | the checker: code only | Logos's `Cpc` definitions | yes |
| `verification/` (`KairosVerification`) | Kairos's proofs, up to `kairos_refines_logos`; the check that its statement adds nothing to trust; and its composition with Logos's `correct___eo_is_refutation` (`Soundness.lean`) | the checker, Logos's `verification/` (its published build: `scripts/get-logos-proofs.sh`), Mathlib | yes |

CI checks the proofs again only when something they depend on has changed since
they last passed: either project's Lean files, pins or options.

Only `Soundness.lean` imports Logos's proofs and Mathlib. Logos's CI publishes
the build of its whole proof for each commit of its main branch, as the
pre-release `build-<commit>` of cvc5/logos; `scripts/get-logos-proofs.sh`
downloads the one of the pinned commit, checks its SHA256SUMS, unpacks it into
`verification/.lake/packages/LogosVerification`, and fetches Mathlib's cache.
Lean does not check an imported module's proofs again, so this trusts the
Logos CI run that made the build. Without it, `lake build` in `verification/`
builds Logos's proofs itself (hours). That commit must keep its
`build-<commit>` release: Logos's CI keeps the ten most recent, those of the
last 30 days, and those whose notes have a line starting with `pinned` (e.g.
`pinned: kairos main`); mark the release of the commit Kairos pins that way.

## Layout

| Path | What |
| --- | --- |
| `lakefile.toml`, `lake-manifest.json` | The Logos pin (package `Cpc`), the single source of truth for the CPC signature and the Ethos commit |
| `eoc/` | `kairos-eoc`, our code-generation stage, a standalone CMake project built against the pinned Ethos tree |
| `eoc/kairos_meta/` | The stage (`kairos_meta_reduce.{h,cpp}`) and its Lean templates |
| `eoc/FORK_BASE` | The upstream Ethos files the stage is forked from, and the commit they were forked at |
| `Kairos/Runtime/`, `Kairos/Checker/` | Hand-written code: the store, matching and program primitives; the checker's datatypes and functions |
| `Kairos/Translate/` | The translation side conditions, decided once per shared term: one-level copies of Logos's `__eo_to_smt` and `__smtx_typeof` derived from their unfolding equations (`derive_open`), run through a memo by address |
| `Kairos/Gen/` | Generated code, committed, never edited by hand |
| `verification/KairosVerification/` | The proofs: the same layout, `Gen/` generated (the two large proof files split into `Gen/Programs/` and `Gen/Dispatch/` by `install/split-gen.py`, so they build in parallel); `Soundness.lean`, the composition with Logos's soundness theorem |
| `install/` | Regeneration, laid out like Logos's: `get-eo-compiler.sh`, `install-cpc.sh` |
| `scripts/` | `bench.py` (run `kairos` over a corpus, one row per proof), `bench-compare.py` (compare two runs), `bench-summary.py` (several checkers on one corpus), `gen-corpus.py` (CPC proofs from cvc5); `compare-logos.sh`, `test-kairos.sh` (CI's tests of the executable); `bump-logos.sh` (move the Logos pin and regenerate, [below](#keeping-up-with-logos)); `doc-counts.py` (the counts these documents quote, from the generated manifest); `get-logos-proofs.sh`; `kairos-loc-summary.py` (lines of code, specification and proof; `--files` for every file), `fork-drift.sh`, `logos-rev.sh` |
| `docs/bench/<date>/` | Dated measurements: the corpus list, the revisions and machine, `bench.py`'s rows and the summary |
| [`docs/design.md`](docs/design.md) | The design of the core and of the generated proofs, and the prototype's measurements |

## Building

Requirements: elan, cmake >= 3.12, a C++17 compiler, GMP headers
(`libgmp-dev`), python3, curl or wget.

```sh
install/get-eo-compiler.sh   # the pinned Logos, its Ethos, ethos-eoc and kairos-eoc
install/install-cpc.sh       # regenerate Kairos/Gen/  (--check: verify only)
lake build                   # the checker (under a minute)
scripts/get-logos-proofs.sh  # Logos's published proof build and Mathlib's cache
(cd verification && lake build)   # its proofs
```

Lake builds as many modules at once as there are processors. The generated
proofs are split into modules of at most about 3.5 GB each, so the proofs
need about 11 GB with 4 at once; on a
machine with less than about 2.5 GB of memory per processor, cap the build
with `LEAN_NUM_THREADS=<n> lake build`.

See [install/README.md](install/README.md) for what the `install/` scripts do.

## Keeping up with Logos

Kairos is maintained by moving its Logos pin, with one script:

```sh
scripts/bump-logos.sh        # the newest Logos with published proofs; or name a commit
```

It moves the pin and regenerates everything that follows from it: `Kairos/Gen/`,
its proofs, and the counts quoted here. It updates the code only, and prints how
to build and test the result, which CI does on every push (`--build` builds the
checker too). Review the diff, then commit it. Generated files are never edited
by hand; where CI fails after a bump, the hand-written code or proofs must
follow a change in Logos
([install/README.md](install/README.md#moving-the-logos-pin)).

**The Logos pin is the only pin.** In particular, Kairos does not choose an
Ethos version: `ethos-eoc`, and the Ethos tree `kairos-eoc` is built against,
are at the commit that the pinned Logos itself pins (`ETHOS_VERSION` in its
`install/get-eo-compiler.sh`), so Kairos is generated with the same compiler as
the Logos it refines. To use a newer Ethos, move it in Logos first, then bump
Logos here.

## The name

*Kairos* (καιρός) is Greek for the right moment. In classical rhetoric it sits
beside *ethos*, *pathos* and *logos*, which name this checker's neighbours:
Ethos, the reference checker it is generated with; Pathos, the fast Rust
checker it is compared with; and Logos, the Lean checker it refines. Kairos is
the one about time, which suits the checker built for speed.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its shared
repository policy.
Its `anoieu / policy` CI job checks it against policy contract 1.

AI agents write the work, directed by one human maintainer, who decides what
is done and commits it. That supervision does not include reading generated
code or proofs line by line: what they establish rests on Lean checking them,
not on review. `Soundness.lean` is checked the same way, in CI, against the build
of Logos's proofs that Logos's CI published for the pinned commit: that build
is trusted, not rebuilt.
