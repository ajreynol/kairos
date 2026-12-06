#!/usr/bin/env python3
"""Summarize scripts/bench.py result files from several checkers on one corpus.

    scripts/bench-summary.py LABEL=results.tsv [LABEL=results.tsv ...]

The output is a Markdown table with one row per checker:

- how many proofs were correct, incorrect, incomplete, and how many ended in
  a timeout, oom or another failure (error);
- total wall time on the proofs that every checker decided (correct,
  incorrect or incomplete), and its ratio to the first checker's;
- total wall time on all proofs, a timeout or oom counted at its wall time;
- the median and the largest peak resident memory.

A second table lists the proofs on which the decided verdicts differ.
"""
import sys

DONE = {"correct", "incorrect", "incomplete"}


def load(path):
    rows = {}
    with open(path) as f:
        next(f)
        for line in f:
            n, v, c, w, r = line.rstrip("\n").split("\t")[:5]
            rows[n] = (v, float(w), int(r))
    return rows


def kind(v):
    if v in DONE:
        return v
    return v if v in ("timeout", "oom") else "error"


def median(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2] if xs else 0


def main():
    runs = []
    for a in sys.argv[1:]:
        label, _, path = a.partition("=")
        runs.append((label, load(path)))
    if not runs:
        sys.exit(__doc__)
    names = set(runs[0][1])
    for label, rows in runs:
        if set(rows) != names:
            sys.exit(f"error: {label} was run on a different set of proofs")
    common = sorted(n for n in names if all(rows[n][0] in DONE for _, rows in runs))
    base = sum(runs[0][1][n][1] for n in common) or 1
    print(f"{len(names)} proofs; {len(common)} decided by every checker.\n")
    print("| checker | correct | incorrect | incomplete | timeout | oom | error "
          "| time, decided by all | ratio | time, all | median RSS | max RSS |")
    print("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for label, rows in runs:
        k = [kind(v) for v, _, _ in rows.values()]
        cnt = {x: k.count(x) for x in ("correct", "incorrect", "incomplete", "timeout", "oom", "error")}
        tc = sum(rows[n][1] for n in common)
        ta = sum(w for _, w, _ in rows.values())
        rss = [r for _, _, r in rows.values()]
        print(f"| {label} | " + " | ".join(str(cnt[x]) for x in cnt)
              + f" | {tc:.1f} s | {tc / base:.2f} | {ta:.1f} s"
              + f" | {median(rss)} MB | {max(rss)} MB |")
    diff = [n for n in sorted(names)
            if len({rows[n][0] for _, rows in runs if rows[n][0] in DONE}) > 1]
    if diff:
        print("\nDecided verdicts that differ:\n")
        print("| proof | " + " | ".join(l for l, _ in runs) + " |")
        print("| --- |" + " --- |" * len(runs))
        for n in diff:
            print(f"| {n} | " + " | ".join(rows[n][0] for _, rows in runs) + " |")


if __name__ == "__main__":
    main()
