#!/usr/bin/env python3
"""Generate a corpus of CPC proofs with cvc5, for benchmarking kairos.

    scripts/gen-corpus.py --cvc5 BIN --out DIR [--jobs N] [--timeout S] LIST...

Each LIST is a file of .smt2 paths, one per line. A line may be followed by
cvc5 options after a tab. Each benchmark is solved with

    cvc5 --dump-proofs --proof-print-conclusion --check-proofs <opts> <file>

as cvc5's cpc-logos regression tester does. The proof body is then written to
DIR/<name>.cpc, where <name> is the path with '/' replaced by '__'. A
benchmark is skipped if:

- it uses one symbol as both a sort and a term, e.g. a datatype with a
  constructor of the same name (overload). SMT-LIB keeps the two apart, but a
  CPC proof has one namespace, where the term shadows the sort;
- it is not unsat;
- it prints more than one block;
- its proof contains a lambda;
- it times out or fails.

DIR/manifest.tsv records each benchmark: its name, status, and cvc5's time
and memory. Existing proofs are kept, so the script can be rerun to resume.
"""
import argparse, os, re, resource, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor


def name_of(path):
    parts = os.path.normpath(path).split(os.sep)
    # keep the last four components: enough to be unique and readable
    return "__".join(parts[-4:]).replace(".smt2", "")


TOKEN = re.compile(r'\s+|;[^\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]|[^\s()";|]+')
SORT_CMDS = {"declare-sort", "define-sort"}
TERM_CMDS = {"declare-fun", "declare-const", "define-fun", "define-fun-rec"}


def sexps(text):
    """The top-level s-expressions of an SMT-LIB file, as nested lists of
    symbols; |x| is read as x."""
    stack = [[]]
    for m in TOKEN.finditer(text):
        t = m.group(0)
        if t[0].isspace() or t[0] == ";":
            continue
        if t == "(":
            stack.append([])
        elif t == ")":
            if len(stack) == 1:
                break
            e = stack.pop()
            stack[-1].append(e)
        else:
            stack[-1].append(t[1:-1] if t[0] == "|" else t)
    return stack[0]


def overloaded(path):
    """The symbols the benchmark declares both as a sort and as a term."""
    with open(path, errors="replace") as f:
        cmds = sexps(f.read())
    sorts, terms = set(), set()

    def ctors(cs):
        if cs and cs[0] == "par":
            cs = cs[2]
        for c in cs:
            c = c if isinstance(c, list) else [c]
            terms.add(c[0])
            terms.update(sel[0] for sel in c[1:] if isinstance(sel, list))

    for c in cmds:
        if not isinstance(c, list) or not c or isinstance(c[0], list):
            continue
        h = c[0]
        if h in SORT_CMDS:
            sorts.add(c[1])
        elif h in TERM_CMDS:
            terms.add(c[1])
        elif h == "define-funs-rec":
            terms.update(d[0] for d in c[1])
        elif h == "declare-datatype":
            sorts.add(c[1])
            ctors(c[2])
        elif h == "declare-datatypes":
            sorts.update(d[0] for d in c[1])
            for cs in c[2]:
                ctors(cs)
    return sorts & terms


def run(cvc5, out, timeout, mem_gb, path, opts):
    name = name_of(path)
    dst = os.path.join(out, name + ".cpc")
    if os.path.exists(dst):
        return name, "cached", 0.0, 0
    if overloaded(path):
        return name, "overload", 0.0, 0
    # cvc5 runs in the benchmark's directory, so it is given the absolute path
    cmd = [cvc5, "--dump-proofs", "--proof-print-conclusion", "--check-proofs"] + opts + [
        os.path.abspath(path)]

    def limit():
        b = mem_gb << 30
        resource.setrlimit(resource.RLIMIT_AS, (b, b))

    t0 = time.time()
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=timeout, preexec_fn=limit,
                           cwd=os.path.dirname(os.path.abspath(path)))
    except subprocess.TimeoutExpired:
        return name, "timeout", time.time() - t0, 0
    dt = time.time() - t0
    o = p.stdout
    if not o.startswith(b"unsat\n(\n"):
        return name, "notunsat" if p.returncode == 0 else "error", dt, 0
    body = o[len(b"unsat\n(\n"):]
    if body.endswith(b")\n"):
        body = body[:-2]
    if b"\n)\n" in b"\n" + body:
        return name, "multiblock", dt, 0
    if b"(lambda " in body:
        return name, "lambda", dt, 0
    tmp = dst + ".tmp"
    with open(tmp, "wb") as f:
        f.write(body)
    os.replace(tmp, dst)
    return name, "ok", dt, len(body)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cvc5", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("--mem-gb", type=int, default=4)
    ap.add_argument("lists", nargs="+")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    work = []
    for lst in a.lists:
        for line in open(lst):
            line = line.rstrip("\n")
            if not line:
                continue
            path, _, opts = line.partition("\t")
            work.append((path, opts.split()))
    man = open(os.path.join(a.out, "manifest.tsv"), "a")
    with ThreadPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(run, a.cvc5, a.out, a.timeout, a.mem_gb, p, o) for p, o in work]
        for i, f in enumerate(futs):
            name, st, dt, sz = f.result()
            man.write(f"{name}\t{st}\t{dt:.2f}\t{sz}\n")
            man.flush()
            if (i + 1) % 50 == 0:
                print(f"{i + 1}/{len(work)}", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
