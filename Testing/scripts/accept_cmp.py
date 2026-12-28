#!/usr/bin/env python3
"""accept_cmp.py NANORUN OLD NEW DIR... : does the compiler NEW still accept what OLD accepts?  UNPROVEN test glue.
OLD, NEW: a B2.bin, or a commit (its Testing/nano/v2self/B2.bin).  DIR: folders with programs, as the test scripts leave them (`stages.py`, `structnative/run.sh`, …): every file that has a `def m`, each text once.
A program that only OLD accepts must match a line `REGEX | REASON` of accept_lost.txt; else exit 1.  The other tests ask whether what is accepted is right; a program that is suddenly refused passes them all."""
import collections, hashlib, os, re, subprocess, sys, tempfile
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); NR = os.path.abspath(sys.argv[1]); T = tempfile.mkdtemp(prefix="accept")
def comp(x, n):
    if os.path.isfile(x): return os.path.abspath(x)
    b = subprocess.run(["git", "show", f"{x}:Testing/nano/v2self/B2.bin"], capture_output=True, check=True, cwd=H).stdout; assert len(b) > 100000, x; open(f"{T}/{n}", "wb").write(b); return f"{T}/{n}"
def ok(b, f):
    o = f"{T}/o{os.getpid()}"; p = subprocess.run([NR, b, f, o, "1900"], capture_output=True, text=True); assert re.search(r"a0 = [01] ", p.stderr), (f, p.stderr[-300:]); return "a0 = 0 " in p.stderr
def both(a): return ok(OLD, a), ok(NEW, a)
if __name__ == "__main__":
    OLD, NEW = comp(sys.argv[2], "old"), comp(sys.argv[3], "new"); assert open(OLD, "rb").read() != open(NEW, "rb").read(), "the same compiler twice"
    F = {}
    for d in sys.argv[4:]:
        n = len(F)
        for r, _, l in os.walk(d):
            for x in l:
                f = os.path.join(r, x)
                if os.path.islink(f) or os.path.getsize(f) > 100000 or x.endswith((".o", ".c", ".olean", ".bin", ".log", ".json")): continue
                b = open(f, "rb").read()
                if re.search(rb"\bdef\s+m\b", b): F.setdefault(hashlib.sha256(b).digest(), f)
        assert len(F) > n, f"no new program in {d}"
    L = list(F.values())
    with Pool(int(os.environ.get("J", 4))) as p: R = p.map(both, L, chunksize=16)
    why = [l.split(" | ", 1) for l in open(H + "/accept_lost.txt").read().splitlines() if l and l[0] != "#"]; lost = [f for f, (a, b) in zip(L, R) if a and not b]; c = collections.Counter(); bad = []
    for f in lost:
        t = open(f, encoding="utf-8", errors="replace").read(); r = next((w for x, w in why if re.search(x, t)), None)
        if r: c[r] += 1
        else: bad.append(f)
    for f in bad[:40]: print("LOST", f)
    for r, n in c.items(): print(f"  {n} refused on purpose: {r}")
    print(f"accept_cmp: {len(L)} programs; OLD accepts {sum(a for a, _ in R)}, NEW {sum(b for _, b in R)}; refused only by NEW: {len(lost)}, {len(bad)} of them without a reason"); sys.exit(1 if bad else 0)
