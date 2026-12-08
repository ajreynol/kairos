#!/usr/bin/env python3
"""Split the generated proofs of the programs into modules Lake builds in parallel.

    install/split-programs.py PROGRAMS.lean MODULE LOGOS_MODULE [--match-bytes N] [--spec-bytes N]

kairos-eoc writes the proofs of the programs as one file, PROGRAMS.lean, the
module MODULE (KairosVerification.Gen.Programs). Elaborated whole, it needs
about 18 GB of memory and 14 minutes. This replaces it with:

  MODULE/Base.lean     its header: imports, options, and the declarations
                       before the matcher lemmas (`sem`, ...);
  MODULE/MatchK.lean   the matcher lemmas, cut at theorems into pieces of
                       about --match-bytes;
  MODULE/SpecK.lean    the specs and proofs, one call-graph component after
                       another in kairos-eoc's order, cut at components into
                       pieces of about --spec-bytes;
  MODULE/EqnsK.lean    the equation lemmas (`f.eq_N`) of the functions of
                       LOGOS_MODULE that piece K uses first, generated there
                       (KairosVerification.Runtime.ForceEqns). Lean generates
                       a function's equation lemmas, with its matchers', in
                       the first module that uses them, and a module that
                       imports that one reuses them. Generated in the pieces,
                       they were 57% of the proofs' size;
  MODULE.lean          imports every piece, so that what imports MODULE sees
                       what it saw before.

A piece imports Base, and the pieces that declare a name it mentions: the
split follows the generated names, not the signature, so it is the same for
any signature. Everything kairos-eoc writes is kept, in its order.
"""
import argparse
import os
import re
import sys

DECL = re.compile(r"^(?:private\s+)?(?:theorem|lemma|def|abbrev|instance)\s+([^\s({:]+)")
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
EQN = re.compile(r"(?<![A-Za-z0-9_'.])([A-Za-z_][A-Za-z0-9_']*)\.eq_(?:\d+|def)\b")
MATCH_HDR = "/-! ## Matcher lemmas -/"
SPEC_HDR = "/-! ## Specs and proofs, by component of the call graph -/"
COMPONENT = "/-! ### "


def fail(msg):
    sys.exit(f"split-programs.py: error: {msg}")


def chunk(blocks, budget):
    """Cut a list of blocks (lists of lines) into consecutive pieces of about budget bytes."""
    pieces, cur, size = [], [], 0
    for b in blocks:
        n = sum(len(l) + 1 for l in b)
        if cur and size + n > budget:
            pieces.append(cur)
            cur, size = [], 0
        cur.extend(b)
        size += n
    if cur:
        pieces.append(cur)
    return pieces


def split_at(lines, starts):
    """Split lines into blocks, each starting at a line for which starts holds."""
    blocks = []
    for l in lines:
        if starts(l) or not blocks:
            blocks.append([])
        blocks[-1].append(l)
    return blocks


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("programs")
    ap.add_argument("module")
    ap.add_argument("logos_module")
    ap.add_argument("--match-bytes", type=int, default=600_000)
    ap.add_argument("--spec-bytes", type=int, default=500_000)
    a = ap.parse_args()

    lines = open(a.programs).read().split("\n")
    try:
        im = lines.index(MATCH_HDR)
        isp = lines.index(SPEC_HDR)
    except ValueError:
        fail(f"{a.programs} lacks the section headers kairos-eoc writes")
    iend = max(i for i, l in enumerate(lines) if l.startswith("end "))
    ns_line = next((l for l in lines[:im] if l.startswith("namespace ")), None)
    if ns_line is None or lines[iend] != "end " + ns_line.split()[1]:
        fail("expected one namespace around the whole file")

    head = lines[:im]
    banner = [l for l in head[: next(i for i, l in enumerate(head) if not l.startswith("--"))]]
    imports = [l for l in head if l.startswith("import ")]
    options = [l for l in head if l.startswith("set_option ")]
    opens = [l for l in head if l.startswith("open ")]
    base_body = [l for l in head[head.index(ns_line) + 1:] if not l.startswith("open ")]
    preamble = options + [""] + [ns_line] + opens + [""]

    match_blocks = split_at(lines[im + 1:isp], lambda l: DECL.match(l) is not None)
    spec_blocks = split_at(lines[isp + 1:iend], lambda l: l.startswith(COMPONENT))

    mod = a.module
    pieces = [("Match", p) for p in chunk(match_blocks, a.match_bytes)]
    pieces += [("Spec", p) for p in chunk(spec_blocks, a.spec_bytes)]
    counter = {"Match": 0, "Spec": 0}
    named = []
    for kind, body in pieces:
        named.append((f"{mod}.{kind}{counter[kind]}", body))
        counter[kind] += 1

    # Who declares what; then what each piece mentions.
    owner = {}
    for name, body in [(f"{mod}.Base", base_body)] + named:
        for l in body:
            m = DECL.match(l)
            if m:
                if m.group(1) in owner:
                    fail(f"{m.group(1)} declared twice")
                owner[m.group(1)] = name
    out = {}
    eqn_owner = {}
    order = {name: i for i, (name, _) in enumerate(named)}
    for name, body in named:
        text = "\n".join(body)
        deps = set()
        for t in IDENT.findall(text):
            o = owner.get(t)
            if o and o != name and o != f"{mod}.Base":
                if order[o] > order[name]:
                    fail(f"{name} uses {t}, declared later in {o}")
                deps.add(o)
        eqns = []
        for f in sorted(set(EQN.findall(text))):
            if f in owner:
                continue  # one of ours
            if f in eqn_owner:
                deps.add(eqn_owner[f])
            else:
                eqns.append(f)
        if eqns:
            e = name.replace(".Match", ".EqnsMatch").replace(".Spec", ".Eqns")
            eqn_owner.update({f: e for f in eqns})
            out[e] = eqns
            deps.add(e)
        out[name] = (sorted(deps, key=lambda d: (d not in order, order.get(d, 0), d)), body)

    outdir = os.path.join(os.path.dirname(a.programs), os.path.basename(a.programs)[:-5])
    os.makedirs(outdir, exist_ok=True)
    gen = banner or ["-- Generated by install/install-cpc.sh. Do not edit."]
    note = ["-- Split out of the generated proofs by install/split-programs.py."]

    def write(module, text):
        path = os.path.join(outdir, module.split(".")[-1] + ".lean")
        with open(path, "w") as f:
            f.write("\n".join(text).rstrip("\n") + "\n")

    write(f"{mod}.Base", gen + note + imports + [""] + preamble + base_body + ["", lines[iend]])
    namespaces = ", ".join("`" + n for l in opens for n in l.split()[1:])
    for name, val in out.items():
        if isinstance(val, list):
            write(name, gen + note + [
                f"import {a.logos_module}",
                "import KairosVerification.Runtime.ForceEqns",
                "",
                "/-! Equation lemmas of the Logos functions whose first use is in "
                f"`{name.replace('.EqnsMatch', '.Match').replace('.Eqns', '.Spec')}`. -/",
                "",
                f"run_meta Kairos.forceEqns [{namespaces}] [",
                ",\n".join(f'  "{f}"' for f in val) + "]",
            ])
        else:
            deps, body = val
            write(name, gen + note + [f"import {mod}.Base"] + [f"import {d}" for d in deps]
                  + [""] + preamble + body + ["", lines[iend]])

    with open(a.programs, "w") as f:
        f.write("\n".join(gen + [
            "-- The proofs are in the modules below (install/split-programs.py).",
        ] + [f"import {name}" for name, _ in named]) + "\n")
    print(f"split {os.path.basename(a.programs)}: {counter['Match']} matcher pieces, "
          f"{counter['Spec']} spec pieces, {sum(1 for v in out.values() if isinstance(v, list))} "
          f"equation pieces")


if __name__ == "__main__":
    main()
