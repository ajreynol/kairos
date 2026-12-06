#!/usr/bin/env python3
"""Keep the counts the documents quote in step with the generated manifest.

    scripts/doc-counts.py           # rewrite the counts in README.md and docs/
    scripts/doc-counts.py --check   # write nothing; exit 1 if any count is stale

The counts come from what install/install-cpc.sh generates:

- Kairos/Gen/Manifest.lean: the number of rules (CHECKER_RULE) and of
  programs (generated, total);
- the summary at the top of Kairos/Gen/Programs.lean: lifted and native.

Each sentence that quotes them is matched by a pattern below. A pattern that
no longer matches exactly once is an error: the sentence was reworded, and
the pattern must follow it.
"""
import argparse, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GEN = os.path.join(ROOT, "Kairos", "Gen")


def read(rel):
    with open(os.path.join(ROOT, rel)) as f:
        return f.read()


def counts():
    man = read("Kairos/Gen/Manifest.lean")
    pairs = dict((k, int(v)) for k, v in re.findall(r'\("(\w+)", (\d+)\)', man))
    summ = re.search(r"Generated (\d+) of (\d+) programs \((\d+) lifted, (\d+) native\)",
                     read("Kairos/Gen/Programs.lean"))
    if not summ:
        sys.exit("error: no summary line in Kairos/Gen/Programs.lean")
    c = dict(rules=pairs["CHECKER_RULE"], generated=pairs["generated"],
             total=pairs["total"], lifted=int(summ.group(3)), native=int(summ.group(4)))
    if (c["generated"], c["total"]) != (int(summ.group(1)), int(summ.group(2))):
        sys.exit("error: Manifest.lean and Programs.lean disagree on the program counts")
    return c


def lifted_word(n):
    return "none" if n == 0 else str(n)


# (file, pattern, replacement); each pattern's groups are the counts it quotes.
def edits(c):
    return [
        ("README.md", r"Logos \(all (\d+) rules\)", f"Logos (all {c['rules']} rules)"),
        ("README.md", r"term programs \((\d+) of (\d+); (\w+) lifted",
         f"term programs ({c['generated']} of {c['total']}; {lifted_word(c['lifted'])} lifted"),
        ("README.md", r"and (\d+) native, i\.e\.", f"and {c['native']} native, i.e."),
        ("docs/vision.md", r"for all (\d+) rules", f"for all {c['rules']} rules"),
    ]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--check", action="store_true", help="write nothing; exit 1 if stale")
    a = ap.parse_args()
    c = counts()
    texts, stale = {}, []
    for rel, pat, rep in edits(c):
        text = texts.setdefault(rel, read(rel))
        found = list(re.finditer(pat, text))
        if len(found) != 1:
            sys.exit(f"error: {rel}: /{pat}/ matches {len(found)} times, not once")
        if found[0].group(0) != rep:
            stale.append(f"{rel}: '{found[0].group(0)}' should be '{rep}'")
            texts[rel] = text[:found[0].start()] + rep + text[found[0].end():]
    for s in stale:
        print(s, file=sys.stderr)
    if a.check:
        if stale:
            print("error: the documents' counts are stale; run scripts/doc-counts.py",
                  file=sys.stderr)
        return 1 if stale else 0
    for rel, text in texts.items():
        if text != read(rel):
            with open(os.path.join(ROOT, rel), "w") as f:
                f.write(text)
            print(f"updated {rel}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
