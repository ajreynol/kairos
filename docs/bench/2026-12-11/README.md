# Kairos, Logos and Ethos on 553 safe-mode cvc5 proofs, 2026-12-11

Pathos is not in it: it was not built on this machine. Its row belongs in
pathos's `scripts/compare-logos` harness, which runs on its own corpora (kanon's
board, `B57`).

This run replaces the
[2026-12-06 run](https://github.com/ajreynol/kairos/blob/887d9e24f7b63cdc34178f225321aebca9178c67/docs/bench/2026-12-06/README.md),
which used the same benchmarks with proofs from an older cvc5.

## What changed since 2026-12-06

- **No errors.** The 3 proofs that Kairos and Logos could not parse had a
  `let` inside a `define`. cvc5 `7b5744cae3` ("Ensure let is never printed in
  cpc proofs", 2026-12-07) no longer prints one. No proof of this corpus has a
  `let`, and all three checkers check the 3 proofs.
- **No Kairos timeouts.** The two `QF_S` automatark proofs, 08245 and 10322,
  now take 1.1 s and 0.01 s. Kairos `5a8e4cd` (2026-12-02) still times out on
  this run's proofs of both, so the change is in Kairos, not in the proofs.
- **Median memory is down from 85 to 20 MB**, close to the other checkers'
  18 MB. Since `887d9e2` the executable no longer links Lean.
- **Another machine.** It is about 25% slower: cvc5 took 1,006 s here, against
  808 s on the 2026-12-06 machine, on the 547 benchmarks that both runs solved
  within 60 s. Compare times only within one run, not across the two.

## What was run

| | revision |
| --- | --- |
| kairos | `887d9e2` (`lake exe kairos`, `--time`) |
| Logos | `7d6ace3`, the pin (`logos`, built by `lake build Cpc/logos`) |
| Ethos | `604726b`, the commit the Logos pin names (as before), Release build, with `--include=` Logos's `install/defs/Cpc.cached.eo` |
| cvc5 | `7499df5118` (main, 2026-12-11), built with `configure.sh safe --auto-download` |
| Lean | v4.36.0 |

**Machine:** Intel Core i9-12900K, 24 CPUs, 31 GB, Linux 7.3.

**Corpus.** `benchmarks.txt` lists 780 SMT-LIB 2026 non-incremental
benchmarks of status unsat. `sample.py` drew up to 12 per logic, with a fixed
seed, and reproduces the list. The files come from the SMT-LIB 2026 release
on Zenodo (record 24841428, non-incremental benchmarks, 75 logics).

cvc5 was built in **safe mode**, which refuses what lacks full proof support
(floating point above all), so only proofs it stands behind are checked.
`scripts/gen-corpus.py` ran with a 60 s limit, a 4 GB cap and
`--check-proofs`, and turned 547 benchmarks into CPC proofs.

Six benchmarks that took cvc5 37–56 s on the 2026-12-06 machine timed out
here (`six.txt`). They were generated again with a 120 s limit, which they met
in 50–72 s, so that the corpus is the same 553 benchmarks as before. Their
rows in `cvc5.tsv` come from that second run.

The other 227 benchmarks were left out (`cvc5.tsv`):

- 119 errors, mostly safe mode refusing a logic or term;
- 85 cvc5 timeouts;
- 21 benchmarks cvc5 did not find unsat;
- 2 benchmarks that use one symbol as both a sort and a term (`overload`).
  These are two `QF_DT` blocksworld benchmarks, whose datatype
  `Record_left_center_right` has a constructor of that name. A CPC proof has
  one namespace, where the constructor shadows the sort.

Three of them were an error or not unsat in 2026-12-06 and are cvc5 timeouts
now. The proofs (1.1 GB) are not committed: rerun the generation to get them.

**Runs.** These were as in 2026-12-06. `scripts/bench.py` ran with a 60 s
timeout and an 8 GB cap on resident memory, checking two proofs at a time per
checker. The three checkers ran at the same time, so six processes shared the
24 CPUs. Each proof was run once, without `--repeat`.

```sh
cd SMTLIB_ROOT   # holds non-incremental/; K is this repository
$K/docs/bench/2026-12-11/sample.py . 12 | diff - $K/docs/bench/2026-12-11/benchmarks.txt   # optional: needs the whole release
$K/scripts/gen-corpus.py --cvc5 cvc5-safe --out corpus --jobs 6 --timeout 60 --mem-gb 4 $K/docs/bench/2026-12-11/benchmarks.txt
$K/scripts/gen-corpus.py --cvc5 cvc5-safe --out corpus-120 --jobs 6 --timeout 120 --mem-gb 4 $K/docs/bench/2026-12-11/six.txt
mv corpus-120/*.cpc corpus/
$K/scripts/bench.py --kairos kairos           --out kairos.tsv --jobs 2 --timeout 60 --mem-gb 8 corpus
$K/scripts/bench.py --cmd logos               --out logos.tsv  --jobs 2 --timeout 60 --mem-gb 8 corpus
$K/scripts/bench.py --cmd "ethos --include=Cpc.cached.eo" --out ethos.tsv --jobs 2 --timeout 60 --mem-gb 8 corpus
$K/scripts/bench-summary.py kairos=kairos.tsv logos=logos.tsv ethos=ethos.tsv
```

## Results

From `scripts/bench-summary.py` (the last command above):

| checker | correct | incorrect | timeout | error | time, decided by all 489 | time, all 553 | median / max RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| kairos | 553 | 0 | 0 | 0 | 54.8 s | 490.2 s | 20 / 2,136 MB |
| Logos | 489 | 0 | 64 | 0 | 725.4 s (13.2×) | 4,570.1 s | 18 / 1,959 MB |
| Ethos | 549 | 0 | 4 | 0 | 63.5 s (1.16×) | 644.2 s | 18 / 1,290 MB |

- **Kairos checks all 553 proofs.** It agrees with Logos on the 489 that Logos
  decides, and checks the 64 that Logos times out on. No checker found a proof
  incorrect.
- **Kairos is about 13 times faster than Logos, and a little faster than
  Ethos**, on the proofs all three decide. On the 549 proofs that Kairos and
  Ethos both decide, it takes 325 s and Ethos 404 s. Its median time per proof
  is 0.026 s, against Ethos's 0.047 s.
- **Ethos times out on 4 proofs that Kairos checks**:

  | proof | Kairos |
  | --- | ---: |
  | `QF_LIRA/LCTES/tdf.locals` | 56.9 s |
  | `UFNIA/lahiri-cav09-storm-queries/usbsamp_example_2_2_8_0` | 45.7 s |
  | `QF_LRA/LassoRanker/CooperatingT2/agafp.t2.c_Iteration1_Lasso_4-pieceTemplate` | 39.5 s |
  | `QF_LIRA/LCTES/fly-by-wire.locals` | 23.2 s |

  The first is within 4 s of the limit.
- **Kairos is slower than Ethos on 81 of the 549.** The largest gap is
  `QF_ABV/bmc-arrays/array_free`, at 11.4 s against 6.9 s. The largest gap
  the other way is `QF_BV/Sage2/bench_12018`, at 21.3 s against 37.1 s.
- **Where Kairos's time goes**, from `--time`, over all 553 proofs: 126 s
  parsing, 257 s checking and 98 s on the translation side conditions.

## Files

| File | What |
| --- | --- |
| `benchmarks.txt`, `sample.py` | The sampled benchmarks, relative to the SMT-LIB root, and how they were drawn |
| `cvc5.tsv` | `gen-corpus.py`'s manifest: each benchmark's status, cvc5's time and the proof's size |
| `six.txt` | The six benchmarks generated again with a 120 s limit, relative to the SMT-LIB root |
| `kairos.tsv`, `logos.tsv`, `ethos.tsv` | `bench.py`'s rows |
