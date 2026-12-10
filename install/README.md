# Regenerating Kairos

`Kairos/Gen/` is compiled from the CPC signature of the Logos that
`lake-manifest.json` pins, never written by hand. This directory is what does
that, laid out like Logos's own `install/`:

```text
install/install-cpc.sh       regenerate Kairos/Gen/ (--check: only compare)
install/get-eo-compiler.sh   fetch the pinned Logos and its Ethos; build both compilers
install/deps/                Logos, Ethos, ethos-eoc and kairos-eoc, ignored by git
```

## Usage

```bash
install/get-eo-compiler.sh          # once (moving the Logos pin reruns it, below)
install/install-cpc.sh              # regenerate Kairos/Gen/
install/install-cpc.sh --check      # is Kairos/Gen/ what the pin compiles to?
lake build                          # build the checker
```

There is no signature to pass. Kairos is compiled from exactly what Logos's
checker was: Logos's recorded copy of the signature,
`install/defs/Cpc.cached.eo`, in the Logos that `get-eo-compiler.sh`
downloaded at the pinned revision. (`--cached` is accepted, for symmetry with
Logos; it is the only mode.)

## What a run does

`get-eo-compiler.sh`:

1. downloads Logos at the revision `lake-manifest.json` pins into
   `install/deps/logos`;
2. runs that Logos's own `install/get-eo-compiler.sh`, which fetches Ethos at
   the commit Logos pins and builds `ethos-eoc`, into `install/deps/eoc`;
3. builds `kairos-eoc` (the stage in `eoc/`) against that Ethos tree, into
   `install/deps/kairos-eoc`;

and records the paths in `install/deps/eoc-env.sh`.

`install-cpc.sh`:

1. runs Logos's Lean pipeline (Ethos's `tools/eoc/driver.py`, with Logos's
   semantics) on Logos's cached signature, for `Cpc` and for `CpcMini`;
2. checks that the Lean it yields is Logos's committed `Cpc/` and `CpcMini/`,
   modulo the header and module name Logos's `install-sig.sh` adds. If not,
   the final signature would not be the one Logos's checker was compiled
   from, and the run fails;
3. runs `kairos-eoc` on Cpc's final signature; writes the equation lemmas Lean
   cannot generate (`gen-eqns.py`); splits the two large proof files,
   `Gen/Programs.lean` and `Gen/Dispatch.lean`, into modules that build in
   parallel (`split-gen.py`, cut by size and by the names
   each piece declares and uses, so the same for any signature); and installs
   (or, under `--check`, compares) `Kairos/Gen/` and
   `verification/KairosVerification/Gen/`; on install, it then updates the rule
   and program counts `README.md` and `docs/vision.md` quote
   (`scripts/doc-counts.py`, which CI runs with `--check`).

It exits 0 when it did what it was asked (under `--check`: when `Kairos/Gen/`
is up to date) and 1 otherwise. CI runs `--check` on every push (the
`regeneration` job).

## Moving the Logos pin

```bash
scripts/bump-logos.sh               # the newest Logos with published proofs
scripts/bump-logos.sh REV           # a commit, branch or tag of cvc5/logos
```

This writes the new revision into `lakefile.toml`, `verification/lakefile.toml`
and their manifests, runs the two scripts above, and prints how to build and
test the result. It compiles no Lean unless given `--build`; see `--help`.

There is no Ethos version to choose. `get-eo-compiler.sh` takes it from the
pinned Logos (`ETHOS_VERSION` in Logos's own `install/get-eo-compiler.sh`), so
`ethos-eoc` moves when Logos moves it, and only then. `ETHOS_COMMIT` in
`eoc/FORK_BASE` is not a pin: it records the Ethos commit the sources of
`kairos-eoc` were last brought in line with.

Most bumps need nothing else. What can need work by hand:

* **The Ethos files `kairos-eoc` is forked from changed.** The bump then ends
  with their diff (`scripts/fork-drift.sh`) and an error. Port the change to
  `eoc/`, update `eoc/FORK_BASE`, then run
  `install/get-eo-compiler.sh --skip-ethos` and `install/install-cpc.sh`.
* **The checker no longer builds** (`lake build`): Logos changed something that
  the hand-written code in `Kairos/` mirrors.
* **The proofs no longer build** (`scripts/get-logos-proofs.sh`, then
  `lake build` in `verification/`). If Ethos changed the definition of one of
  Eunoia's builtins that Kairos has a native version of (its list operations
  or the term order, `termCmp`), this is where it shows:
  `KairosVerification/Runtime/Lists.lean` no longer proves against it. Port the
  change to `Kairos/Runtime/Lists.lean` and its proof, or drop the operation
  from the `natives` table of the stage so that it is compiled again.

CI's `verification` job needs the pinned commit to have a `build-<commit>`
release of cvc5/logos. The default revision has one; `--head`, or a `REV` of
your own, may not, and the bump then warns.
