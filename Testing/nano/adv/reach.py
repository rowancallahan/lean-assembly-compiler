#!/usr/bin/env python3
"""reach.py IN.tsv OUT.tsv : for the trials of cmall.py's IN.tsv that nobody noticed (UNNOTICED, more, gate:NAME but not gate:right): does the comparison ever come out the other way in any program of our tests?
The comparison is replaced by one that runs into an endless loop where it is not the forced value, so the first program that reaches it is the one that takes too long.  Per trial: line, def, test, forced value, then `NAME number` of the first
text for new.pack (`-`: none), and, if none there, for the other packs; `never` = no program of ours tells the broken check from the right one, whatever the later checks do: a gap, or not reachable.  Reached but unnoticed = a second check covers it (for those programs).
After cmall.py (its packs) and newpool.py."""
import os, subprocess, sys
from multiprocessing import Pool
import cmall as X
LOOP = "def zz9 : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => zz9 n (a * 3 + 1)\n\n"
def first(f, p): r = X.many(f, p, 0); return next((i for i, x in enumerate(r) if x == 1), None)
def reach(l):
    k, old = l; m = X.C[k]; w = old[3]; x, op, y = m.groups(); a, b = ("1", "zz9 1152921504606846976 1") if w == "true" else ("zz9 1152921504606846976 1", "0")
    t = X.SRC[:m.start()] + f"if (if {x} {op} {y} then {a} else {b}) == 1 then" + X.SRC[m.end():]; f = f"{X.W}/r{os.getpid()}"; i = t.index("\ndef ") + 1; i = 0 if t.startswith("def ") else i; t = t[:i] + LOOP + t[i:]
    rv = subprocess.run([X.H + "/shim", X.H + "/cur.x86"], input=t.encode(), capture_output=True).stdout
    if len(rv) < 1000: return old[:4] + ["no compiler"]
    open(f, "wb").write(subprocess.run([X.H + "/shim", X.H + "/jxself.x86"], input=rv, capture_output=True, check=True).stdout)
    for p in ("new.pack", "new_right.pack", "right.pack", "wrong.pack", "gate_right.pack", "gate0.pack", "gate1.pack"):
        i = first(f, p)
        if i is not None: return old[:4] + [f"{p[:-5]} {i}"]
    return old[:4] + ["never"]
if __name__ == "__main__":
    R = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])]; assert len(R) == 2 * len(X.C); J = [(i // 2, r) for i, r in enumerate(R) if r[4] in ("UNNOTICED", "more") or r[4][:5] == "gate:" and r[4] != "gate:right"]
    for k, r in J: assert X.C[k][0] == r[2], r
    out = sys.argv[2]; done = sum(1 for _ in open(out)) if os.path.exists(out) else 0; print(len(J), "trials,", done, "done", flush=True)
    with Pool(int(os.environ.get("J", 4))) as p, open(out, "a") as g:
        for r in p.imap(reach, J[done:]): g.write("\t".join(r) + "\n"); g.flush()
