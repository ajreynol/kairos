# Soundness

`KairosSoundness.lean` proves `correct___kairos_is_refutation`, Logos's
`correct___eo_is_refutation` with Kairos's checker in place of Logos's: if
`kairos_checker_is_refutation F C = true`, the assumptions `F` are
unsatisfiable (under Logos's two translation hypotheses). It composes Kairos's
`kairos_refines_logos` (`../verification`) with Logos's theorem. It also proves
`correct___kairos_check` and `correct___kairos_check_reference`, for what the
`kairos` executable reports as `correct`, without and with `--reference`.

It is a separate project because Logos's theorem lives in Logos's
`verification/` project, which needs Mathlib and Logos's own proofs of CPC,
which take hours to build. They are not built here: Logos's CI publishes the
build of its whole proof for each commit of its main branch, as the
pre-release `build-<commit>` of cvc5/logos, and `scripts/get-logos-proofs.sh`
downloads the one of the pinned commit, checks its SHA256SUMS, unpacks it, and
fetches Mathlib's cache. Lean does not check an imported module's proofs
again, so this trusts the Logos CI run that made the build.

```sh
bash scripts/get-logos-proofs.sh   # from the repository's root: minutes
cd soundness
lake build                         # builds ../verification too, if needed
```

CI does this in its `verification` job, and checks that the three theorems
depend on Lean's standard axioms only.

The Logos revision in `lakefile.toml` must be the one the root `lakefile.toml`
pins, and that commit must have a `build-<commit>` release. Logos's CI keeps
the ten most recent of them, those of the last 30 days, and those whose notes
have a line starting with `pinned` (e.g. `pinned: kairos main`); mark the
release of the commit Kairos pins that way, or CI will fail once it is pruned.
