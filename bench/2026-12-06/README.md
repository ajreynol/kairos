# Kairos, Logos and Ethos on 555 safe-mode cvc5 proofs, 2026-12-06

The first measurement of the current checker. Pathos is not in it: it was not
built on this machine. Its row belongs in pathos's `scripts/compare-logos`
harness, which runs on its own corpora (kanon's board, `B57`).

## What was run

| | revision |
| --- | --- |
| kairos | `48041ab` (`lake exe kairos`, `--time`) |
| Logos | `c88e4c2`, the pin (`logos`, built by `lake build Cpc/logos`) |
| Ethos | `604726b`, the commit the Logos pin names, Release build, with `--include=` Logos's `install/defs/Cpc.cached.eo` |
| cvc5 | `f6fa374` (main, 2026-12-06), built with `configure.sh safe` |
| Lean | v4.36.0 |

**Machine:** Intel Core Ultra 9 275HX, 24 CPUs, 60 GB, Linux 7.0.

**Corpus.** `benchmarks.txt` lists 780 SMT-LIB 2026 non-incremental
benchmarks of status unsat. `sample.py` drew up to 12 per logic, with a fixed
seed, and reproduces the list. cvc5 was built in **safe mode**, which refuses
what lacks full proof support (floating point above all), so only proofs it
stands behind are checked. `scripts/gen-corpus.py` (60 s, 4 GB, with
`--check-proofs`) turned 555 of the 780 into CPC proofs. It left out 121
errors, mostly safe mode refusing a logic or term, 82 cvc5 timeouts and 22
benchmarks cvc5 did not find unsat (`cvc5.tsv`). The proofs (1.1 GB) are not
committed: rerun the generation to get them.

**Runs.** `scripts/bench.py` with a 60 s timeout and an 8 GB cap on resident
memory, two proofs at a time per checker. The three checkers ran at the same
time, so six processes shared the 24 CPUs. One run per proof, no `--repeat`.

```sh
bench/2026-12-06/sample.py SMTLIB_ROOT 12 > benchmarks.txt   # paths relative to SMTLIB_ROOT
scripts/gen-corpus.py --cvc5 cvc5-safe --out corpus --jobs 6 --timeout 60 --mem-gb 4 benchmarks.txt
scripts/bench.py --kairos kairos           --out kairos.tsv --jobs 2 --timeout 60 --mem-gb 8 corpus
scripts/bench.py --cmd logos               --out logos.tsv  --jobs 2 --timeout 60 --mem-gb 8 corpus
scripts/bench.py --cmd "ethos --include=Cpc.cached.eo" --out ethos.tsv --jobs 2 --timeout 60 --mem-gb 8 corpus
scripts/bench-summary.py kairos=kairos.tsv logos=logos.tsv ethos=ethos.tsv
```

## Results

`summary.md`, from `scripts/bench-summary.py`:

| checker | correct | incorrect | timeout | error | time, decided by all 487 | time, all 555 | median / max RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| kairos | 548 | 2 | 2 | 3 | 74.8 s | 501.1 s | 85 / 2,272 MB |
| Logos | 487 | 2 | 63 | 3 | 677.1 s (9.1×) | 4,462.3 s | 18 / 3,942 MB |
| Ethos | 549 | 0 | 4 | 2 | 98.5 s (1.3×) | 590.7 s | 18 / 1,292 MB |

- **Kairos is about nine times faster than Logos, and a little faster than
  Ethos**, on the proofs all three decide. It agrees with Logos on every
  proof Logos decides, and checks 61 more that Logos times out on.
- **Kairos times out on 2 proofs** (`QF_S` automatark instances 08245 and
  10322), which Ethos checks. Ethos times out on 4 that Kairos checks.
- **The 3 errors of Kairos and Logos** are the proofs of
  `UF/20190906-CLEARSY/0016/00980`,
  `UFNIA/2019-Zohar-ic/combined/int_check_eq_bvshl1_ltr_no_inv` and
  `UFNIA/2019-Zohar-alive/partial/partial_Select:700_values_123`. cvc5 prints
  the `define` of a nullary `define-fun` with `let`, which Logos's parser
  refuses; elsewhere a proof shares subterms with `define`. Ethos parses `let`
  and checks them.
- **The 2 `incorrect`** (Ethos: an error) are `QF_DT` blocksworld proofs whose
  datatype and its constructor share a name, `Record_left_center_right`.
  SMT-LIB keeps sorts and terms apart; in the proof the constructor shadows
  the sort, and Ethos reports a type error.
- Kairos's median memory (85 MB) is above the others' (18 MB). That is the
  Lean runtime and the store at startup, not the proofs.

## Files

| File | What |
| --- | --- |
| `benchmarks.txt`, `sample.py` | The sampled benchmarks, relative to the SMT-LIB root, and how they were drawn |
| `cvc5.tsv` | `gen-corpus.py`'s manifest: each benchmark's status, cvc5's time and the proof's size |
| `kairos.tsv`, `logos.tsv`, `ethos.tsv` | `bench.py`'s rows. `crash` there means no verdict on stdout, here a parse or type error |
| `summary.md` | `bench-summary.py`'s output |
