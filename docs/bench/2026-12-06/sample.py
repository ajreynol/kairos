#!/usr/bin/env python3
"""Sample the benchmarks of this run: up to PER benchmarks of status unsat
from each logic of SMT-LIB 2026's non-incremental track, with a fixed seed.

    docs/bench/2026-12-06/sample.py SMTLIB_ROOT 12 > benchmarks.txt

SMTLIB_ROOT holds non-incremental/; paths are printed relative to it.
"""
import os, random, sys

root, per = sys.argv[1], int(sys.argv[2])
track = os.path.join(root, "non-incremental")
rng = random.Random(20261206)
for logic in sorted(d for d in os.listdir(track) if os.path.isdir(os.path.join(track, d))):
    fs = []
    for r, _, names in os.walk(os.path.join(track, logic)):
        fs += [os.path.join(r, n) for n in names if n.endswith(".smt2")]
    fs.sort()
    rng.shuffle(fs)
    got = 0
    for f in fs[:400]:
        with open(f, errors="replace") as h:
            head = h.read(20000)
        if "(set-info :status unsat)" in head:
            print(os.path.relpath(f, root))
            got += 1
            if got == per:
                break
