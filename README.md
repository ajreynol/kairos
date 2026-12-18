# Kairos

Kairos is a fast checker for cvc5 proofs in the Cooperating Proof Calculus
(CPC), formally verified against the semantics of SMT as defined by
[Logos](https://github.com/cvc5/logos). Written in Lean and generated from CPC,
it supports every CPC rule in the pinned version of Logos.

## Correctness and trust

**Kairos adds nothing to what needs to be trusted for checker soundness.** The
theorem statements refer to Logos's definitions and the checker code that
actually runs. Lean checks the proofs about that code, including the generated
parts, so the generator and verification machinery stay outside the trusted base.

The refinement theorem uses only Lean's standard axioms. It shows that Logos
accepts every refutation Kairos accepts.
[Refinement proof](verification/KairosVerification/Checker/Api.lean).

```lean
theorem kairos_refines_logos (F : CArgList) (C : CCmdList) :
    kairos_checker_is_refutation F C = true → __eo_checker_is_refutation F C = true
```

Kairos may give up on a proof, for example when it runs out of fuel. Its
verdict is then `none`. Otherwise, Logos's checker gives the same answer, so
when Kairos rejects a proof, Logos rejects it too.

```lean
theorem kairos_agrees_with_logos (F : CArgList) (C : CCmdList) (b : Bool) :
    kairos_checker_verdict F C = some b → __eo_checker_is_refutation F C = b
```

By [design](docs/design.md#runtime-term-representation), the executable uses
Logos's parser to build Kairos term IDs directly and checks both the refutation
and the SMT translation conditions on those IDs. It never constructs Logos
or SMT terms. [`Input.agrees` and
`Input.translation_eq`](verification/KairosVerification/Checker/Input.lean)
prove agreement with Logos on the decoded input.

Combining refinement with Logos's soundness theorem shows that the assumptions
are unsatisfiable when Kairos accepts the refutation and the SMT-LIB translation
conditions hold. [Soundness proof](verification/KairosVerification/Soundness.lean).

```lean
theorem correct___kairos_is_refutation (F : CArgList) (C : CCmdList) :
    TranslatableAssumptionList F ->
    CmdListTranslationOk C ->
    kairos_checker_is_refutation F C = true ->
    eo_satisfiability (argListAssumes F) false
```

## Check a proof

With [elan](https://github.com/leanprover/elan) installed, run these commands
from this checkout.

```sh
lake build kairos
lake exe kairos proof.cpc
```

Kairos uses the same verdicts and exit codes as Logos. `correct` exits with 0,
`incorrect` with 1, and `incomplete` with 2. A `correct` verdict establishes
that the assumptions read from the proof are unsatisfiable, and an `incorrect`
verdict that Logos rejects the proof too. Kairos also answers `incomplete` when
it gives up.

To check the proof against its original SMT-LIB problem, use `--reference`.

```sh
lake exe kairos --reference=problem.smt2 proof.cpc
```

The reference must contain exactly one `check-sat` or `check-sat-assuming`
query. In this mode, `correct` means the assertions read from the file and in
scope at that query, including any `check-sat-assuming` formulas, are
unsatisfiable. [Proof generation, parsing and trust](docs/internal.md#checking-against-the-input-problem).

## Performance

On 553 safe-mode cvc5 proofs from the SMT-LIB 2026 benchmarks, Kairos checked
all 553. On the 489 proofs all three checkers decided, it took 55 s, compared
with 725 s for Logos and 64 s for Ethos. Kairos agreed with Logos on every proof
Logos decided and checked the 64 that Logos timed out on.
[Benchmark results](docs/bench/2026-12-11/README.md).

## Using Kairos from Lean

Lean projects can use Kairos to turn a CPC proof into a theorem, as the
[Hermeneia](https://github.com/ajreynol/hermeneia) tactic does.
[Lean integration guide](docs/internal.md#using-kairos-from-lean).

## Documentation

- [Project goals and roadmap](docs/vision.md)
- [Checker and proof design](docs/design.md)
- [Maintainer guide](docs/internal.md) for CLI details, builds, and regeneration

## The name

*Kairos* (καιρός) is Greek for the right moment. In classical rhetoric it sits
beside *ethos*, *pathos*, and *logos*, which give their names to Kairos's
neighboring checkers. Ethos is the reference checker Kairos is generated with,
Pathos is the fast Rust checker it is compared with, and Logos is the Lean
checker it refines.

## How this repository is maintained

Kairos is determined by the definition of CPC. The rules and programs of its
checker (`Kairos/Gen/`) and the proofs about them
(`verification/KairosVerification/Gen/`) are generated from CPC's signature.
Kairos takes that signature from Logos, using the cached copy
`install/defs/Cpc.cached.eo` in the Logos revision it pins, and never from cvc5
directly. The Ethos that compiles it is the one that Logos pins.

Kairos is intended to stay in sync with Logos. It checks the calculus that its
pinned Logos checks, and its proofs show that it accepts only what that Logos
accepts.

Maintenance is designed to be trivial: `scripts/bump-logos.sh` should do it. It
moves the pin to the newest Logos with published proofs and regenerates
everything that depends on it. CI checks that `Kairos/Gen/` is what the pin
compiles to. When one of the bump's steps fails, see
[`scripts/README.md`](scripts/README.md).
