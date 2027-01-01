#!/usr/bin/env python3
"""cover.py REACH.tsv OUT.json [PART[:EVERY[:FROM]] ..] : do the complete sets of lexgen.py (the pool of cmall.py holds only a sample) reach the checks that reach.py lists as `never`?
One compiler gets a trap (an endless loop) at every such check at once, so one run over a set is enough.  A text that falls into a trap is tried on the compilers with one trap each; the checks it reaches are taken out, and the run goes on with the rest.
OUT.json: per check that was reached the first text; it goes on from there if it exists.  Before: cmall.py's files.  F=FILE.json: also the texts of that list."""
import json, os, struct, subprocess, sys
from multiprocessing import Pool
import cmall as X, reach as Y, lexgen as G
def build(name, S):   # S: {number of the comparison: set of forced values}
    t = X.SRC
    for k in sorted(S, reverse=True):
        m = X.C[k]; x, op, y = m.groups(); L = "zz9 1152921504606846976 1"; a, b = L if "false" in S[k] else "1", L if "true" in S[k] else "0"; t = t[:m.start()] + f"if (if {x} {op} {y} then {a} else {b}) == 1 then" + t[m.end():]
    i = 0 if t.startswith("def ") else t.index("\ndef ") + 1; t = t[:i] + Y.LOOP + t[i:]
    rv = subprocess.run([X.H + "/shim", X.H + "/cur.x86"], input=t.encode(), capture_output=True, check=True).stdout; assert len(rv) > 1000, (name, "does not compile")
    open(name, "wb").write(subprocess.run([X.H + "/shim", X.H + "/jxself.x86"], input=rv, capture_output=True, check=True).stdout)
def one(a): k, w = a; f = f"{X.W}/c{k}{w}"; build(f, {k: {w}}); return a
def hit(a):
    k, w, f = a; return X.many(f"{X.W}/c{k}{w}", f, 0)[0] == 1
def union(L):
    S = {}
    for k, w in L: S.setdefault(k, set()).add(w)
    return S
if __name__ == "__main__":
    R = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])]; never = {tuple(r[:4]) for r in R if r[4] == "never"}
    N = [(k, w) for k, m in enumerate(X.C) for w in ("true", "false") if (str(X.SRC.count("\n", 0, m.start()) + 1), __import__("re").findall(r"(?m)^def ([A-Za-z0-9_']+)", X.SRC[:m.start()])[-1], m[0], w) in never]
    out = sys.argv[2]; done = json.load(open(out)) if os.path.exists(out) else {}; N = [x for x in N if f"{x[0]} {x[1]}" not in done]; os.makedirs(X.W, exist_ok=True); print(len(N), "checks not reached,", len(done), "reached before", flush=True)
    with Pool(int(os.environ.get("J", 4))) as p:
        p.map(one, N, chunksize=1); print("built", flush=True)
        for a in sys.argv[3:]:
            f, *z = a.split(":"); e, s = [int(x) for x in z] + [1, 0][len(z):]
            if f == "F": T = json.load(open(os.environ["F"]))
            elif f in G.RAND: T = list(getattr(G, f)(e, s))
            else: T = list(getattr(G, f)())[s::e]
            X.pack(f"{X.W}/t", T); r = X.many(X.H + "/cur.x86", f"{X.W}/t", len(T)); stop = r.count(1); T = [t for t, x in zip(T, r) if x != 1]; assert stop * (4 if f == "big" else 20) <= len(r), (a, stop, "texts stop the unbroken compiler")   # they would look like a trap
            if stop: print(a, stop, "texts stop the compiler itself (status -1): left out", flush=True)
            i = 0; n0 = len(N)
            while i < len(T):
                build(f"{X.W}/all", union(N)); K = 20000
                while i < len(T):   # no trap in K texts at a time, 4 at once
                    B = [T[j:j + K] for j in range(i, min(len(T), i + 4 * K), K)]; [X.pack(f"{X.W}/t{j}", b) for j, b in enumerate(B)]
                    r = p.starmap(X.many, [(f"{X.W}/all", f"{X.W}/t{j}", 0) for j in range(len(B))], chunksize=1); h = [(j, q.index(1)) for j, q in enumerate(r) if 1 in q]
                    if not h: i += sum(map(len, B)); continue
                    new = 0
                    for j, q in h:
                        t = B[j][q]; X.pack(f"{X.W}/x", [t]); g = [c for c, v in zip(N, p.map(hit, [(k, w, f"{X.W}/x") for k, w in N], chunksize=8)) if v]; new += len(g)
                        for c in g: done[f"{c[0]} {c[1]}"] = [f, t]
                        N = [c for c in N if c not in g]
                    i += h[0][0] * K + h[0][1] + (new == 0); break   # new == 0: the text loops without a trap (or only with two traps at once): go behind it
            json.dump(done, open(out, "w")); print(a, len(T), "texts,", n0 - len(N), "checks reached,", len(N), "left", flush=True)
