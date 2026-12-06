# Kairos, Logos and Ethos on 467 cvc5 proofs, 2026-12-06

The first measurement of the current checker. Pathos is not in it: it was not
built on this machine. Its row belongs in pathos's `scripts/compare-logos`
harness, which runs on its own corpora (kanon's board, `B57`).

## What was run

| | revision |
| --- | --- |
| kairos | `48041ab` (`lake exe kairos`, `--time`) |
| Logos | `c88e4c2`, the pin (`logos`, built by `lake build Cpc/logos`) |
| Ethos | `604726b`, the commit the Logos pin names, Release build, with `--include=` Logos's `install/defs/Cpc.cached.eo` |
| cvc5 | `a307c0f` (1.4.3.dev), which produced the proofs |
| Lean | v4.36.0 |

**Machine:** Intel Core Ultra 9 275HX, 24 CPUs, 60 GB, Linux 7.0.

**Corpus.** `benchmarks.txt` lists 780 SMT-LIB 2026 non-incremental
benchmarks of status unsat. `sample.py` drew up to 12 per logic, with a fixed
seed, and reproduces the list. `scripts/gen-corpus.py` (60 s, 4 GB, with
`--check-proofs`) turned 467 of them into CPC proofs. It left out 185 proofs
with a `lambda`, 99 cvc5 timeouts, 22 benchmarks cvc5 did not find unsat and
7 errors (`cvc5.tsv`). The proofs (1 GB) are not committed: rerun the
generation to get them.

**Runs.** `scripts/bench.py` with a 60 s timeout and an 8 GB cap on resident
memory, two proofs at a time per checker. The three checkers ran at the same
time, so six processes shared the 24 CPUs. One run per proof, no `--repeat`.

```sh
scripts/gen-corpus.py --cvc5 cvc5 --out corpus --jobs 6 --timeout 60 --mem-gb 4 benchmarks.txt
scripts/bench.py --kairos kairos           --out kairos.tsv --jobs 2 --timeout 60 --mem-gb 8 corpus
scripts/bench.py --cmd logos               --out logos.tsv  --jobs 2 --timeout 60 --mem-gb 8 corpus
scripts/bench.py --cmd "ethos --include=Cpc.cached.eo" --out ethos.tsv --jobs 2 --timeout 60 --mem-gb 8 corpus
scripts/bench-summary.py kairos=kairos.tsv logos=logos.tsv ethos=ethos.tsv
```

## Results

`summary.md`, from `scripts/bench-summary.py`:

| checker | correct | incorrect | incomplete | timeout | error | time, decided by all 362 | time, all 467 | median / max RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| kairos | 410 | 5 | 0 | 2 | 50 | 55.1 s | 485.4 s | 76 / 2,266 MB |
| Logos | 358 | 5 | 0 | 54 | 50 | 568.6 s (10.3×) | 3,818.0 s | 18 / 1,928 MB |
| Ethos | 413 | 0 | 3 | 4 | 47 | 52.9 s (0.96×) | 507.3 s | 17 / 1,292 MB |

- **Kairos is about ten times faster than Logos and about as fast as Ethos**
  on the proofs all three decide. It agrees with Logos on every proof Logos
  decides, and decides 52 more that Logos times out on.
- **Kairos times out on 2 proofs** (`QF_S` automatark instances 08245 and
  10322), which Ethos checks. Ethos times out on 4 that Kairos checks.
- **The 50 errors are the same for Kairos and Logos**, since both read proofs
  with Logos's parser. The sorts and operators are not in the pinned
  signature's parser (floating point: 39; `@indexed_root_predicate`: 2; `^`:
  1), or the rules are not in it (`dt-inst`: 4, `trust`: 3). One proof uses
  `let`, which is not supported in proofs.
- **Kairos and Logos say `incorrect` where Ethos says `correct`** on four
  `LRA/2010-Monniaux-QE` proofs. Since they agree with each other, this is
  a difference between Logos and Ethos, not a fault of Kairos. A fifth proof
  (`QF_DT` blocksworld) is `incorrect` for both and an error for Ethos.
- Kairos's median memory (76 MB) is above the others' (17–18 MB). That is
  the Lean runtime and the store at startup, not the proofs.

## Files

| File | What |
| --- | --- |
| `benchmarks.txt`, `sample.py` | The sampled benchmarks, relative to the SMT-LIB root, and how they were drawn |
| `cvc5.tsv` | `gen-corpus.py`'s manifest: each benchmark's status, cvc5's time and the proof's size |
| `kairos.tsv`, `logos.tsv`, `ethos.tsv` | `bench.py`'s rows. `crash` there means no verdict on stdout, here a parse error |
| `summary.md` | `bench-summary.py`'s output |
