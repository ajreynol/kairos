# When a Logos bump fails

Keeping Kairos up to date should take one command:

```sh
scripts/bump-logos.sh --build    # then review the diff, and commit it
```

It moves the Logos pin, regenerates everything that depends on it, and builds
the checker. Most bumps need nothing else. When a step fails, the script stops
there and leaves the tree as that step left it. Find the step below by the last
`==>` line it printed.

The bump does not resume: run again, it finds the pin already moved and stops.
After a fix, run what remains yourself, from the step that failed:

```sh
install/get-eo-compiler.sh     # [3/4]; --skip-ethos rebuilds kairos-eoc only
install/install-cpc.sh         # [4/4]
scripts/fork-drift.sh
lake build && lake build kairos
```

Or start over, which discards every uncommitted change to tracked files:

```sh
git checkout -- . && git clean -fd Kairos/Gen verification/KairosVerification/Gen
```

The bump needs git, curl, jq, python3 and elan. Step 3 also needs cmake 3.12 or
later, a C++17 compiler and the GMP development headers. Fetching Logos's
proofs needs zstd.

## Before step 1

**`uncommitted changes in files the bump rewrites`.** Commit or stash your
changes to the pins, `Kairos/Gen/`, `verification/KairosVerification/Gen/`,
`README.md` and `docs/`.

## [1/4] Choosing the Logos revision

**A curl error, or `found no build-<commit> release`.** The script could not
list Logos's releases. GitHub's API allows 60 requests an hour without a token.
Wait, or name the revision: `scripts/bump-logos.sh <commit>`.

**`<REV> is neither a ref of cvc5/logos nor a full commit hash`.** Give the full
40-character hash.

**Warning: `<rev> has no published build of Logos's proofs`.** The bump goes on,
but CI's `verification` job fails until Logos's CI publishes `build-<rev>`.
Logos keeps the ten most recent builds and those of the last 30 days. Without a
`REV` or `--head`, the bump picks a revision that has one.

## [2/4] Writing the pins

**`<file> does not pin <old> exactly once`.** The lakefile disagrees with
`lake-manifest.json`, which the current pin is read from. Put the revision
`scripts/logos-rev.sh` prints back into the lakefile.

**`lake update` fails, or `lake-manifest.json not updated`.** Usually the
network, or elan installing the Lean toolchain Logos moved to. The lakefiles
already name the new revision, so run the updates by hand to see the error,
then continue from [3/4]:

```sh
lake update Cpc
(cd verification && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update LogosVerification)
```

**`Cpc is not LogosVerification's checkout`.** Logos changed the layout of its
Lake projects. The published build of Logos's proofs is unpacked into
LogosVerification's checkout, so Cpc must come from there:
`verification/lakefile.toml` explains how. Follow Logos's change there.

## [3/4] install/get-eo-compiler.sh

**Building Ethos fails.** This step runs Logos's own
`install/get-eo-compiler.sh`, as Logos's CI does. Check the prerequisites above.

**`no ETHOS_VERSION in Logos's install/get-eo-compiler.sh`.** Logos changed how
it pins Ethos. Update the line of `install/get-eo-compiler.sh` that reads it.

**`kairos-eoc` does not compile.** The new Ethos changed something the stage in
`eoc/` uses. Compare the `ETHOS_COMMIT` of `eoc/FORK_BASE` with the commit this
step printed (`==> Ethos <commit> (pinned by Logos)`), at
`https://github.com/cvc5/ethos/compare/<old>...<new>`. Port the change to
`eoc/`, then rerun with `--skip-ethos`.

## [4/4] install/install-cpc.sh

**`the pinned Logos's Cpc/ is not what its own pipeline generates`.** Kairos
must be compiled from the signature Logos's checker was, and this check found
that the pinned Logos's committed Lean differs from it. If a few files differ,
that revision of Logos is out of step with itself, so pick another. If every
file differs, Logos changed the header or module names its `install-sig.sh`
writes. Follow that change in `check_package` in `install/install-cpc.sh`.

**`no LEAN_OUTPUTS` or `no CpcMini rules in Logos's install/install-sig.sh`.**
Logos changed how `install-sig.sh` lists them. Update the lines of
`install/install-cpc.sh` that read them.

**`the driver did not write lean-cpc-final.eo`.** Ethos's `tools/eoc/driver.py`
failed or changed its arguments. Its error is above. Logos's
`install/install-sig.sh` calls it too, so follow any change there in
`run_pipeline`.

**`kairos-eoc` fails, or `kairos-eoc wrote nothing`.** The signature uses
something the stage in `eoc/kairos_meta/` does not handle. Extend the stage,
then rerun from [3/4] with `--skip-ethos`.

**`gen-eqns.py` or `split-gen.py` fails.** `install/gen-eqns.py` reads Logos's
definitions in `Cpc/Logos.lean`, and `install/split-gen.py` reads the generated
proofs. One of them changed form, and the script must follow.

**`scripts/doc-counts.py`: a pattern no longer matches.** A sentence in
`docs/internal.md` that quotes a program count was reworded. Update its pattern in
`scripts/doc-counts.py`, then run the script.

**`the Ethos files eoc/ is forked from are not as recorded`.** The diff above
the error is what changed upstream in the files `eoc/kairos_meta/` reproduces.
`eoc/FORK_BASE` says which parts. Port the change to `eoc/`, then update
`eoc/FORK_BASE`: set `ETHOS_COMMIT` to the pinned Ethos commit, and each hash to
the `sha256sum` of that file in `install/deps/eoc/ethos/`. Rerun
`install/get-eo-compiler.sh --skip-ethos && install/install-cpc.sh`, and
`scripts/fork-drift.sh` passes.

## After the bump

**`lake build` fails.** Logos changed something the hand-written code in
`Kairos/` mirrors. `Kairos/Reference.lean` and `KairosMain.lean` also use
Logos's parser. With `--commit`, the commit message links Logos's changes.

**`scripts/compare-logos.sh` prints `DIFFER`.** Kairos and Logos disagree on a
regression. `kairos=incomplete(2)` against `logos=correct(0)` means Kairos gave
up where Logos checked the proof: a gap to close, not a soundness bug. Rerun on
the one file with `scripts/compare-logos.sh <file>`.

**`scripts/test-kairos.sh` fails.** The case named tests how the executable
reads a reference input (`Kairos/Reference.lean`) or what verdict it gives
(`KairosMain.lean`). Logos's parser may have changed.

**`scripts/get-logos-proofs.sh` fails.** `no release build-<rev>` is the
warning of [1/4]. `Lake does not take the unpacked build of Logos's proof as up
to date` means `verification/` is not on Logos's Lean or Mathlib. Check that
`verification/lean-toolchain` is Logos's and that [2/4] updated
`verification/lake-manifest.json`.

**The proofs do not build** (`lake build` in `verification/`). If a proof in
`KairosVerification/Runtime/` breaks, the definition of a program Kairos has a
native version of changed. These are Eunoia builtins, such as the list
operations and the term order `__eo_cmp`, so the change usually came with a new
Ethos. Port the change to `Kairos/Runtime/` and its proof, or drop the program from the `natives` table in
`eoc/kairos_meta/kairos_meta_reduce.cpp` so that it is compiled again. Other
hand-written proofs follow Logos's statements, so follow the change. If Lean
runs out of memory, use `LEAN_NUM_THREADS=<n> lake build`, about 2.5 GB a job.

**CI: a soundness theorem depends on an axiom beyond Lean's standard ones.** A
`sorry` or a new axiom reached it. Run CI's `#print axioms` step locally to see
which.
