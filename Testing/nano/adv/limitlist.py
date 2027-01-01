#!/usr/bin/env python3
"""limitlist.py OUT.tsv : for every construct of limits.py, texts up to 256 KB: the largest size that compiles, what happens at the next three sizes and at 2, 3 and 4 times the size (each must be a refusal, status 0 or 1, or a stop, -1 or -2; anything else fails), and which table of the compiler causes the limit:
each size constant of the parser (`def d2` ..) is halved, one at a time; the constant with which the limit falls is the cause.  `g38` = 250 names at once, the frame of a function: found by forcing its comparison (limitwhy.py).  After prep.sh."""
import os, re, subprocess, sys
from multiprocessing import Pool
import cmall as X
import together as T
from limits import C as K
TAB = {"d2": "defs, 2,048", "d4": "parameters, 4,096", "d8": "types in the tree, 8,192", "d12": "open work, 4,096", "d13": "nodes of the tree, 16,384", "d14": "names in scope, 1,024", "d15": "pair types, 8,192"}
def st(f, t):
    r = subprocess.run([X.H + "/shim", f], input=t.encode(), capture_output=True); s = int(re.search(rb"status (-?\d+)", r.stderr)[1]); assert s in (0, 1, -1, -2) and r.returncode in (0, 1), (s, r.returncode, t[:200]); assert not r.stdout or s == 0; return "A" if r.stdout else str(s)
def edge(f, k, top=None):
    """the largest size that compiles; `top`: a size that does not"""
    a, b = 0, top or 1
    while not top and st(f, K[k](b)) == "A":
        a, b = b, b * 2
        if len(K[k](b).encode()) > 256000: return a, None
    while b - a > 1: c = (a + b) // 2; a, b = (c, b) if st(f, K[k](c)) == "A" else (a, c)
    return a, b
def one(k):
    a, b = edge(X.H + "/cur.x86", k)
    if b is None: return k, a, "", "no limit up to 256 KB", ""
    over = sorted({st(X.H + "/cur.x86", K[k](n)) for n in (b, b + 1, b + 2, 2 * b, 3 * b, 4 * b) if len(K[k](n).encode()) < 300000}); H = {d: edge(f"{X.W}/half_{d}", k, b)[0] for d in TAB} if a > 1 else {}
    return k, a, " ".join(over), "; ".join(TAB[d] for d in TAB if H and H[d] < a) or ("frame of a function, 250 names" if WHY.get(k, "").find("s < 251") >= 0 else WHY.get(k, "")), " ".join(f"{d}:{n}" for d, n in H.items() if n < a)
WHY = {l.split("\t")[0]: l.rstrip("\n").split("\t")[4] for l in open(os.environ["WHY"])} if os.environ.get("WHY") else {}
if __name__ == "__main__":
    for d in TAB:
        o = re.search(rf"(?m)^def {d} : UInt64 := (\d+)$", X.SRC); f = f"{X.W}/half_{d}"; assert T.build(X.SRC[:o.start(1)] + str(int(o[1]) // 2) + X.SRC[o.end(1):], f), d
        assert st(f, next(t for t in X.texts(X.H + "/right.pack"))) == "A", d
    with Pool(int(os.environ.get("J", 3))) as p, open(sys.argv[1], "w") as o:
        for r in p.imap(one, K): print(*r, sep="\t", file=o, flush=True)
