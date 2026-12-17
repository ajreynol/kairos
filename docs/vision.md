# Kairos goals and roadmap

Kairos is a formally verified checker for cvc5 proofs in the Cooperating
Proof Calculus (CPC). It aims to check large proofs substantially faster than
[Logos](https://github.com/cvc5/logos) while preserving the same soundness
guarantee. You can
[check a proof from the command line](../README.md#check-a-proof) or
[turn a CPC proof into a Lean theorem](internal.md#using-kairos-from-lean).

## Correctness

Whenever Kairos's refutation checker accepts or rejects a proof, Logos gives
the same answer on the parsed assumptions and commands. The
[Lean proof](../verification/KairosVerification/Checker/Api.lean) covers
every CPC rule in the pinned version of Logos.
If the checker runs out of fuel or cannot compact its store, the executable
reports `incomplete`.

A `correct` verdict also requires the SMT translation checks to pass.
The [soundness theorem](../verification/KairosVerification/Soundness.lean)
then guarantees that the proof's assumptions are unsatisfiable. With
[`--reference`](internal.md#checking-against-the-input-problem), the conclusion
applies to the assertions read from the supplied SMT-LIB problem.

## Performance

Logos's parser calls a Kairos builder that interns terms directly in the
checker's store. Parsing and checking share term IDs and cached results.
Kairos checks SMT translation on IDs when it can compute the required
types directly. Otherwise it builds shared Logos terms for the full check.

See the [implementation design](design.md) and [benchmarks](bench/).

## Keeping pace with CPC

Kairos takes its CPC signature from the pinned Logos revision. The generator
produces the rule checks and their proofs together. Lean checks the proofs
against Logos's definitions, so the generator stays outside the trusted base.
The goal is to [update to a new Logos revision](internal.md#keeping-up-with-logos)
by regenerating and verifying the checker without hand edits for individual
rules.

## Further goals

- **Verify the reference input.** Extend the `--reference` theorem from parsed
  assertions to the original SMT-LIB text using
  [Noesis](https://github.com/ajreynol/noesis/blob/ec96b96/docs/spec.md#what-comes-next),
  starting with quantifier-free Boolean and integer problems with one `check-sat`.
- **Finish SMT translation on IDs.** Cover the remaining cases, including
  datatypes and quantifiers, so every check can skip rebuilding Logos terms.
- **Prove parser agreement.** Show that decoding the Kairos builder's output
  gives the same terms and commands as Logos's default builder.
- **Prove completeness.** Show that with enough fuel the refutation checker
  always reaches a verdict. This includes proving that store compaction and
  the hand-written operations always succeed on valid inputs.
- **Make verified functions reusable.** Let [Telos](https://github.com/ajreynol/telos)
  pass shared terms directly to Kairos and use the agreement proofs to
  replace calls to Logos. Measure time and peak memory when repeated calls
  share a store.

## Non-goals

- Supporting signatures other than CPC or building a general Eunoia interpreter.
- Defining SMT semantics or proving each CPC rule sound independently of Logos.
- Beating [Pathos](https://github.com/daniel-larraz/pathos) on speed.
- Moving the Kairos code generator into Ethos.
