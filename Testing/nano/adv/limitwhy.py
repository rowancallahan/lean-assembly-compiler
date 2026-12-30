#!/usr/bin/env python3
"""limitwhy.py OUT.tsv : which limit refuses the big texts of bigtext.py?  Per construct of limits.py: the largest size that compiles and the smallest that does not (texts up to 64 KB), then every comparison of the compiler's source with a number of 16 or more is forced, one at a time:
the one with which the text compiles is the reason (`none alone`: two limits, a form that nano does not have, or not a comparison with a number).  Only the smallest refused text is asked, so a larger one may meet another limit as well.  After prep.sh."""
import os, re, subprocess, sys
from multiprocessing import Pool
os.environ["MS"] = "8000"
import cmall as X
from limits import C as K
from bigtext import text
def st(f, t): r = subprocess.run([X.H + "/shim", f], input=t.encode(), capture_output=True, timeout=120); return "A" if r.stdout else {0: "-", 1: "-", -1: "S", -2: "C"}[int(re.search(rb"status (-?\d+)", r.stderr)[1])]
def edge(k):
    f = K[k]; cur = X.H + "/cur.x86"; a = 0; b = 1
    try:
        while st(cur, f(b)) == "A":
            a, b = b, b * 2
            if len(f(b).encode()) > 64000: return k, a, None, "A"
        while b - a > 1:
            c = (a + b) // 2
            if st(cur, f(c)) == "A": a = c
            else: b = c
        return k, a, b, st(cur, f(b))
    except subprocess.TimeoutExpired: return k, a, b, "T"
def lim(j):
    i, w = j; m = X.C[i]; x, op, y = m.groups(); f = f"{X.W}/q{os.getpid()}"; rv = subprocess.run([X.H + "/shim", X.H + "/cur.x86"], input=(X.SRC[:m.start()] + f"if {x} {'==' if w else '<'} {x} then" + X.SRC[m.end():]).encode(), capture_output=True).stdout
    if len(rv) < 1000: return j, []
    open(f, "wb").write(subprocess.run([X.H + "/shim", X.H + "/jxself.x86"], input=rv, capture_output=True, check=True).stdout); r = X.many(f, X.W + "/edge", 100); return j, [n for n, v in enumerate(r) if v > 1]
if __name__ == "__main__":
    with Pool(int(os.environ.get("J", 3))) as p:
        E = list(p.imap(edge, K)); R = [e for e in E if e[2] and e[3] in "-C"]; print(len(E), "constructs,", len(R), "end with a refusal or a full list", flush=True); X.pack(X.W + "/edge", [K[k](b) for k, a, b, s in R])
        J = [(i, w) for i, m in enumerate(X.C) for w in (True, False) if any(int(n) >= 16 for g in (m[1], m[3]) for n in re.findall(r"(?<![\w])(\d+)\b", g))]; print(len(J), "forced comparisons", flush=True); W = {}
        for (i, w), L in p.imap(lim, J, chunksize=4):
            for n in L: m = X.C[i]; W.setdefault(n, []).append(f"{re.findall(r'(?m)^def (\w+)', X.SRC[:m.start()])[-1]}:{X.SRC.count(chr(10), 0, m.start()) + 1} {m[0]} = {w}")
    with open(sys.argv[1], "w") as o:
        for k, a, b, s in E:
            n = next((n for n, r in enumerate(R) if r[0] == k), None); print(k, a, b, s, "no limit up to 64 KB" if b is None else "" if n is None else " | ".join(W.get(n, ["none alone"])[:4]), sep="\t", file=o)
