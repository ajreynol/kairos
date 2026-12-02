#!/usr/bin/env python3
"""Compare two scripts/bench.py result files: a baseline and a candidate.

    scripts/bench-compare.py BASE.tsv NEW.tsv [--min-ms 200] [--tol 0.10]
                             [--slow-list slow.txt]

The report has three parts:

1. Verdict changes. Any change in verdict is reported. A change that is not
   from timeout, oom or crash to correct is a FAILURE: the exit code is 1.
2. Timing:
   - total wall time and total check time, on the proofs both decide;
   - the geometric mean of the check-time ratio, over proofs whose baseline
     check takes at least --min-ms;
   - slowdowns beyond --tol (default 10%) on those proofs. With --slow-list,
     their names are written to that file, so they can be rerun with
     `bench.py --repeat` to tell noise from regression.
3. Peak memory: total, geometric-mean ratio, and the largest increases.
"""
import argparse, math, sys

DONE = {"correct", "incorrect", "incomplete"}


def load(p):
    rows = {}
    with open(p) as f:
        next(f)
        for line in f:
            n, v, c, w, r, pa, ch, tr = line.rstrip("\n").split("\t")
            rows[n] = dict(v=v, code=int(c), wall=float(w), rss=int(r),
                           parse=float(pa), check=float(ch), trans=float(tr))
    return rows


def gmean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("base")
    ap.add_argument("new")
    ap.add_argument("--min-ms", type=float, default=200)
    ap.add_argument("--tol", type=float, default=0.10)
    ap.add_argument("--slow-list")
    a = ap.parse_args()
    B, N = load(a.base), load(a.new)
    names = sorted(set(B) & set(N))
    missing = sorted(set(B) ^ set(N))
    bad = False
    if missing:
        print(f"note: {len(missing)} proofs in only one file")

    print("== verdicts")
    changes = 0
    for n in names:
        b, c = B[n]["v"], N[n]["v"]
        if b != c:
            changes += 1
            ok = b not in DONE and c == "correct"
            bad |= not ok
            print(f"  {'improved' if ok else 'FAILURE '} {n}: {b} -> {c}")
    print(f"  {changes} changed of {len(names)}")

    both = [n for n in names if B[n]["v"] in DONE and N[n]["v"] in DONE]
    tw = (sum(B[n]["wall"] for n in both), sum(N[n]["wall"] for n in both))
    tc = (sum(B[n]["check"] for n in both) / 1e3, sum(N[n]["check"] for n in both) / 1e3)
    big = [n for n in both if B[n]["check"] >= a.min_ms and N[n]["check"] > 0]
    ratios = [N[n]["check"] / B[n]["check"] for n in big]
    print(f"== time ({len(both)} decided by both)")
    print(f"  wall  total: {tw[0]:9.1f}s -> {tw[1]:9.1f}s  ({tw[1] / tw[0]:.3f}x)")
    print(f"  check total: {tc[0]:9.1f}s -> {tc[1]:9.1f}s  ({tc[1] / max(tc[0], 1e-9):.3f}x)")
    print(f"  check gmean ratio over {len(big)} proofs >= {a.min_ms:.0f} ms: {gmean(ratios):.3f}x")
    slow = sorted(((N[n]["check"] / B[n]["check"], n) for n in big
                   if N[n]["check"] > B[n]["check"] * (1 + a.tol)), reverse=True)
    print(f"  slower by more than {a.tol:.0%}: {len(slow)}")
    for r, n in slow[:25]:
        print(f"    {r:.2f}x  {B[n]['check']:9.0f} -> {N[n]['check']:9.0f} ms  {n}")
    fast = sorted((N[n]["check"] / B[n]["check"], n) for n in big)[:10]
    print("  fastest gains:")
    for r, n in fast:
        print(f"    {r:.2f}x  {B[n]['check']:9.0f} -> {N[n]['check']:9.0f} ms  {n}")
    if a.slow_list:
        with open(a.slow_list, "w") as f:
            f.writelines(n + "\n" for _, n in slow)

    print("== peak memory")
    m = [n for n in both if B[n]["rss"] > 0 and N[n]["rss"] > 0]
    print(f"  total: {sum(B[n]['rss'] for n in m) / 1024:.1f} GB -> "
          f"{sum(N[n]['rss'] for n in m) / 1024:.1f} GB;  gmean ratio "
          f"{gmean([N[n]['rss'] / B[n]['rss'] for n in m]):.3f}x")
    worse = sorted(((N[n]["rss"] - B[n]["rss"], n) for n in m), reverse=True)[:5]
    for d, n in worse:
        if d > 50:
            print(f"    +{d} MB  {B[n]['rss']} -> {N[n]['rss']}  {n}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
