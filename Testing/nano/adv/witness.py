#!/usr/bin/env python3
"""witness.py ALL.tsv PACK OUT.tsv [EVERY FROM] : for every trial of ALL.tsv (cmall_after.tsv) that nobody notices: a program of PACK (format of many.c) that notices it.  The right compiler's answers come first, then each broken compiler gets the programs in pieces until one comes out wrong:
`wrong` a program that the broken compiler accepts, and Lean refuses it or has other values; `right` a right program (Lean accepts it) that is refused, crashes or gets other code; `none`: nothing in PACK.  Per trial: number, line, def, test, forced value, answer, the program (repr).  Goes on where OUT.tsv ends.  After prep.sh."""
import os, subprocess, sys
from multiprocessing import Pool
os.environ.setdefault("MS", "60")
import together as T
from judge import alone, value
STEP = 40000; X = T.X
def code(f, t): return subprocess.run([X.H + "/shim", f], input=t.encode(), capture_output=True).stdout
def find(a):
    i, l = a; line, d, test, w = l[:4]; f = f"{X.W}/n{os.getpid()}"; o = [i, line, d, test, w]; assert X.C[i // 2][0] == test
    if not T.build(T.put((X.C[i // 2], T.forced(i // 2, w))), f): return o + ["no compiler", ""]
    asked = 0
    for k, (T0, G) in enumerate(PIECES):
        B = X.many(f, f"{X.W}/piece{k}", 150); cut = [j for j, b in enumerate(B) if b == 1][:151]; cut = cut[150] if len(cut) > 150 else len(B)
        for j in sorted([j for j in range(cut) if B[j] != G[j] and G[j] != 1 and (B[j] != 1 or G[j] > 1)], key=lambda j: len(T0[j])):
            if asked == 60: return o + ["none", f"{asked} differ, all right in Lean"]
            t = T0[j]; le = alone(t)[0]; asked += 1
            if le == "slow": continue
            if G[j] and le is not None: return o + ["right", repr(t)]
            if not G[j] and (le is None or value(code(f, t)) != le): return o + ["wrong", repr(t)]
            assert not G[j], ("WRONG ACCEPT OF THE RIGHT COMPILER", t)
    return o + ["none", asked]
if __name__ == "__main__":
    A = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])]; e, fr = [int(x) for x in sys.argv[4:6]] or (1, 0); J = [(i, a) for i, a in enumerate(A) if a[4] in ("UNNOTICED", "more")][fr::e]; TX = X.texts(sys.argv[2]); PIECES = []
    for k in range(0, len(TX), STEP): f = f"{X.W}/piece{k // STEP}"; X.pack(f, TX[k:k + STEP]); PIECES.append((TX[k:k + STEP], X.many(X.H + "/cur.x86", f, 10 ** 6)))
    done = sum(1 for _ in open(sys.argv[3])) if os.path.exists(sys.argv[3]) else 0; print(len(J), "trials,", done, "done,", len(TX), "programs, accepted", sum(g > 1 for _, G in PIECES for g in G), "out of memory", sum(g == 1 for _, G in PIECES for g in G), flush=True)
    with Pool(int(os.environ.get("J", 4))) as p, open(sys.argv[3], "a") as o:
        for r in p.imap(find, J[done:]): print(*r, sep="\t", file=o, flush=True)
    n = [l.split("\t")[5] for l in open(sys.argv[3])]; print({x: n.count(x) for x in set(n)})
