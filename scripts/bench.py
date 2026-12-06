#!/usr/bin/env python3
"""Run a checker over a corpus of .cpc proofs and record each result.

    scripts/bench.py (--kairos BIN | --cmd 'CMD ARG...') --out results.tsv
                     [--jobs N] [--timeout S] [--mem-gb G] [--repeat R]
                     [--only names.txt] DIR...

--kairos runs `BIN --time proof`. --cmd runs any other checker, Logos's
`logos` or Ethos for instance, as `CMD ARG... proof`; its phase times are -1.

For each proof, results.tsv gets one row with these columns:

- name;
- verdict: the checker's stdout (its last line), or timeout, oom or crash;
- exit code;
- wall seconds;
- peak RSS in MB;
- parse, check and translation times in ms, from `kairos --time` (-1 if
  not reported).

With --repeat R, each proof is run R times. Every column then comes from the
run with the median wall time, which reduces noise.

The memory cap (--mem-gb) is on resident memory, polled every 50 ms: a cap on
address space (RLIMIT_AS) stops Lean's allocator well below the real use.
"""
import argparse, os, re, shlex, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

PHASES = {"parse": re.compile(r"^parse:\s+([\d.]+) ms", re.M),
          "kairos": re.compile(r"^kairos:\s+([\d.]+) ms", re.M),
          "translation": re.compile(r"^translation:\s+([\d.]+) ms", re.M)}


def rss_kb(pid):
    try:
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1])
    except OSError:
        pass
    return 0


def once(argv, path, timeout, mem_gb):
    """Run the checker on one proof. Memory is capped on resident size (polled), not
    on address space: Lean's allocator reserves far more than it touches."""
    t0 = time.time()
    p = subprocess.Popen(argv + [path], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE)
    out_chunks, err_chunks = [], []
    import threading
    def drain(stream, acc):
        for chunk in iter(lambda: stream.read(65536), b""):
            acc.append(chunk)
    ts = [threading.Thread(target=drain, args=(p.stdout, out_chunks)),
          threading.Thread(target=drain, args=(p.stderr, err_chunks))]
    for t in ts:
        t.start()
    cap = mem_gb << 20  # in KB
    killed = None
    while True:
        pid, status, ru = os.wait4(p.pid, os.WNOHANG)
        if pid != 0:
            break
        if time.time() - t0 > timeout:
            p.kill(); killed = "timeout"
        elif rss_kb(p.pid) > cap:
            p.kill(); killed = "oom"
        # poll finely at first, so short runs are not rounded up to 50 ms
        time.sleep(0.002 if time.time() - t0 < 1 else 0.05)
    for t in ts:
        t.join()
    wall = time.time() - t0
    rss = ru.ru_maxrss // 1024
    p.returncode = os.waitstatus_to_exitcode(status)
    if killed:
        return (killed, -1, wall, rss, {})
    err = b"".join(err_chunks).decode(errors="replace")
    out = b"".join(out_chunks).decode(errors="replace").strip()
    out = out.splitlines()[-1].strip() if out else out
    code = p.returncode
    if not out:
        out = "oom" if "out of memory" in err.lower() else "crash"
    ph = {k: float(r.search(err).group(1)) for k, r in PHASES.items() if r.search(err)}
    return (out, code, wall, rss, ph)


def run(argv, path, timeout, mem_gb, repeat):
    rs = [once(argv, path, timeout, mem_gb) for _ in range(repeat)]
    rs.sort(key=lambda r: r[2])
    return rs[len(rs) // 2]


def main():
    ap = argparse.ArgumentParser()
    who = ap.add_mutually_exclusive_group(required=True)
    who.add_argument("--kairos", help="a kairos binary, run with --time")
    who.add_argument("--cmd", help="another checker's command line, before the proof")
    ap.add_argument("--out", required=True)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--timeout", type=float, default=300)
    ap.add_argument("--mem-gb", type=int, default=6)
    ap.add_argument("--repeat", type=int, default=1)
    ap.add_argument("--only")
    ap.add_argument("dirs", nargs="+")
    a = ap.parse_args()
    argv = [a.kairos, "--time"] if a.kairos else shlex.split(a.cmd)
    files = []
    for d in a.dirs:
        for root, _, fs in os.walk(d):
            files += [os.path.join(root, f) for f in fs if f.endswith(".cpc")]
    files.sort()
    if a.only:
        keep = {l.strip() for l in open(a.only) if l.strip()}
        files = [f for f in files if os.path.basename(f)[:-4] in keep]
    # largest first, so the long runs do not end up alone at the end
    files.sort(key=lambda f: -os.path.getsize(f))
    with open(a.out, "w") as out, ThreadPoolExecutor(a.jobs) as ex:
        out.write("name\tverdict\tcode\twall\trss_mb\tparse_ms\tcheck_ms\ttrans_ms\n")
        futs = {f: ex.submit(run, argv, f, a.timeout, a.mem_gb, a.repeat) for f in files}
        for i, f in enumerate(files):
            v, c, w, r, ph = futs[f].result()
            name = os.path.basename(f)[:-4]
            out.write(f"{name}\t{v}\t{c}\t{w:.3f}\t{r}\t{ph.get('parse', -1):.1f}"
                      f"\t{ph.get('kairos', -1):.1f}\t{ph.get('translation', -1):.1f}\n")
            out.flush()
            if (i + 1) % 100 == 0:
                print(f"{i + 1}/{len(files)}", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
