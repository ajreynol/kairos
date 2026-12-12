# Kairos

Kairos is a fast checker for cvc5 proofs in the Cooperating Proof Calculus
(CPC). Written in Lean and generated from CPC, it supports all 634 CPC rules
in the pinned version of [Logos](https://github.com/cvc5/logos). Lean proves
that every refutation Kairos accepts is also accepted by Logos, whose soundness
theorem establishes that the assumptions are unsatisfiable when the translation
checks pass.

## Check a proof

With [elan](https://github.com/leanprover/elan) installed, run these commands
from this checkout.

```sh
lake build kairos
lake exe kairos proof.cpc
```

Kairos uses the same verdicts and exit codes as Logos. `correct` exits with 0,
`incorrect` with 1, and `incomplete` with 2. A `correct` verdict establishes
that the assumptions read from the proof are unsatisfiable.

To check the proof against its original SMT-LIB problem, use `--reference`.

```sh
lake exe kairos --reference=problem.smt2 proof.cpc
```

The reference must contain exactly one `check-sat` or `check-sat-assuming`
query. In this mode, `correct` means the assertions in scope at that query,
including any `check-sat-assuming` formulas, are unsatisfiable.

## Performance

On 553 safe-mode cvc5 proofs from the SMT-LIB 2026 benchmarks, Kairos took 75 s
on the 487 proofs all three checkers decided, compared with 677 s for Logos
and 99 s for Ethos. Kairos agreed with Logos on every proof Logos decided and
checked 61 that Logos timed out on. [Benchmark results](docs/bench/2026-12-06/README.md).

## Using Kairos from Lean

Lean projects can use Kairos to turn a CPC proof into a theorem, as the
[Hermeneia](https://github.com/ajreynol/hermeneia) tactic does.
[Lean integration guide](docs/internal.md#using-kairos-from-lean).

## Documentation

- [Project goals and comparison with Pathos](docs/vision.md)
- [Checker and proof design](docs/design.md)
- [Maintainer guide](docs/internal.md) for CLI details, builds, and regeneration

## The name

*Kairos* (καιρός) is Greek for the right moment. In classical rhetoric it sits
beside *ethos*, *pathos*, and *logos*, which give their names to Kairos's
neighboring checkers. Ethos is the reference checker Kairos is generated with,
Pathos is the fast Rust checker it is compared with, and Logos is the Lean
checker it refines.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its shared
repository policy. AI agents write the work under the direction of one human
maintainer, who decides what is done and commits it.
