#!/usr/bin/env python3
"""bigtext.py [write] : every construct of limits.py in texts of 8, 16, 32, 64, 128, 256, 512 KB and 1 MB: does the compiler take it?  Outcomes in bigtext.txt, one letter per size: A it compiles, - refused (no code, status 0 or 1), S the compiler stops with status -1 (work memory used up), C with status -2 (a list or buffer of the compiler is full, CLEAN_STOP.md), T no answer in 60 s (depends on the machine).
Without `write`: against that table.  A text that compiles and did not then goes to Lean (same values, or Lean refuses: WRONG).  An A that is gone, or a clean refusal that is a stop now, is a failure, too; T is only printed.  Fewer S are the aim of freeing memory.  About 15 min.  After prep.sh."""
import os, re, subprocess, sys
from multiprocessing import Pool
from judge import H, W, J, alone, nano
from limits import C
SIZES = [8000, 16000, 32000, 64000, 128000, 256000, 512000, 1000000]
def text(k, B):   # the largest below B bytes
    f = C[k]; a, b = 1, 2
    while len(f(b).encode()) < B and b < 10 ** 6: a, b = b, b * 2
    while b - a > 1:
        c = (a + b) // 2
        if len(f(c).encode()) < B: a = c
        else: b = c
    return f(a)
def run(a):
    try: r = subprocess.run([H + "/shim", H + "/cur.x86"], input=text(*a).encode(), capture_output=True, timeout=60)
    except subprocess.TimeoutExpired: return "T"
    s = int(re.search(rb"status (-?\d+), (\d+)", r.stderr)[1]); assert s in (0, 1, -1, -2), (a, s); return "A" if r.stdout else "S" if s == -1 else "C" if s == -2 else "-"
def ask(a): t = text(*a); n = nano(t); v = alone(t); return a, "same values" + (" (raised limits)" if v[2] else "") if v[0] == n else "no answer from Lean" if v[0] == "slow" else "WRONG " + ("ACCEPT" if v[0] is None else "VALUE")
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); A = [(k, B) for k in C for B in SIZES]
    with Pool(min(J, 3)) as p: R = dict(zip(A, p.imap(run, A)))
    N = {k: "".join(R[k, B] for B in SIZES) for k in C}; print({x: sum(v.count(x) for v in N.values()) for x in "A-SCT"})
    if sys.argv[1:] == ["write"]: open(H + "/bigtext.txt", "w").write("".join(f"{v} {k}\n" for k, v in N.items())); sys.exit()
    O = {l[9:].rstrip("\n"): l[:8] for l in open(H + "/bigtext.txt")}; assert O.keys() == N.keys(); D = [(k, B, O[k][i], N[k][i]) for k in C for i, B in enumerate(SIZES) if O[k][i] != N[k][i]]; bad = [d for d in D if d[2] == "A" and d[3] != "T" or d[2] == "-" and d[3] in "SC"]
    for d in D: print("  changed", *d)
    with Pool(1) as p:
        for a, r in p.imap(ask, [(k, B) for k, B, _, n in D if n == "A"]): print("  new", *a, r, flush=True); bad += [a] if "WRONG" in r else []
    print("bigtext:", f"{len(bad)} bad" if bad else "OK"); sys.exit(len(bad) > 0)
