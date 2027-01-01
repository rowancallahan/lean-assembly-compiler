#!/usr/bin/env python3
"""together.py TRIALS.tsv OUT.tsv [all] : is it a SECOND CHECK that hides a broken comparison?  TRIALS: lines of sample.py.  For each trial A: the programs of ours that meet it (at most 300 per pack), then A broken together with every other comparison B of the same def, its callers (two levels) and what it calls (`all`: of the whole source).
A line per B with which a program comes out wrong (Lean refuses it and it is accepted, or a right program comes out different), though with A alone and with B alone the same program does not: B is the second check, shown and not only read off.  Then a line `none` if there is no such B.  After cmall.py (its packs)."""
import collections, json, os, re, struct, subprocess, sys
from multiprocessing import Pool
os.environ["MS"] = "60"
import cmall as X, reach as Y
S = X.SRC; DEF = [(m.start(), m[1]) for m in re.finditer(r"(?m)^def ([A-Za-z0-9_']+)", S)]; END = [p for p, _ in DEF[1:]] + [len(S)]; NAMES = {n for _, n in DEF}; CALL = {n: set(re.findall(r"[a-z]\w*", S[p:e][5 + len(n):])) & NAMES - {n} for (p, n), e in zip(DEF, END)}; BY = collections.defaultdict(set)
for n, c in CALL.items(): [BY[k].add(n) for k in c]
def dof(k): return [n for p, n in DEF if p <= X.C[k].start()][-1]
WHERE = [dof(k) for k in range(len(X.C))]
def forced(k, w): x = X.C[k][1]; return f"if {x} {'==' if w == 'true' else '<'} {x} then"
def build(t, f):
    try: r = subprocess.run([X.H + "/shim", X.H + "/cur.x86"], input=t.encode(), capture_output=True, timeout=10).stdout
    except subprocess.TimeoutExpired: return False
    if len(r) < 1000: return False
    open(f, "wb").write(subprocess.run([X.H + "/shim", X.H + "/jxself.x86"], input=r, capture_output=True, check=True).stdout); return True
def put(*ch):   # changes (place, new text), from the back
    t = S
    for m, n in sorted(ch, key=lambda c: -c[0].start()): t = t[:m.start()] + n + t[m.end():]
    return t
def bad(R, G, L): return {i for i, (r, g, l) in enumerate(zip(R, G, L)) if r > 1 and g == 0 and l is None or g > 1 and r != g and r != 1}
def two(a):
    ka, wa, kb, wb, p, G, L, al = a; f = f"{X.W}/z{os.getpid()}"; A, B = (X.C[ka], forced(ka, wa)), (X.C[kb], forced(kb, wb))
    if not build(put(A, B), f): return None
    b = bad(X.many(f, p, 5), G, L) - al
    if not b or not build(put(B), f): return None
    b -= bad(X.many(f, p, 5), G, L); return (kb, wb, len(b), min(b)) if b else None
if __name__ == "__main__":
    GA = json.load(open("gate.json")); packs = [("new.pack", [x[1] for x in json.load(open("new.json"))]), ("wrong.pack", json.load(open("wrong_lean.json"))), ("new_right.pack", None), ("right.pack", None), ("gate_right.pack", None), *[(f"gate{j}.pack", [g[1] for g in GA if (g[0] in ("dump", "kw_probe")) == (j == 0)][:6000 if j else None]) for j in (0, 1)]]; TX = [(X.texts(p), l) for p, l in packs]; out = open(sys.argv[2], "a"); assert not open(sys.argv[2]).read()
    for l in open(sys.argv[1]):
        no, line, d, test, w = l.rstrip("\n").split("\t")[:5]; k = int(no) // 2; m = X.C[k]; assert m[0] == test and WHERE[k] == d; x, op, y = m.groups(); a, b = ("1", "zz9 1152921504606846976 1") if w == "true" else ("zz9 1152921504606846976 1", "0")
        t = S[:m.start()] + f"if (if {x} {op} {y} then {a} else {b}) == 1 then" + S[m.end():]; i = t.index("\ndef ") + 1; i = 0 if t.startswith("def ") else i; f = f"{X.W}/a"; assert build(t[:i] + Y.LOOP + t[i:], f); P = []; Q = []; n = []
        for (p, _), (T, le) in zip(packs, TX): r = X.many(f, p, 300); h = [i for i, v in enumerate(r) if v == 1][:300]; P += [T[i] for i in h]; Q += [le[i] if le else 0 for i in h]; n.append(len(h))
        p = X.W + "/z.pack"; X.pack(p, P); G = X.many(X.H + "/cur.x86", p, 30); assert build(put((m, forced(k, w))), f); al = bad(X.many(f, p, 30), G, Q); same = sum(r == g for r, g in zip(X.many(f, p, 30), G))
        near = {d} | CALL[d] | BY[d]; near |= {c for b in BY[d] for c in BY[b] | CALL[b]}; J = [(k, w, kb, wb, p, G, Q, al) for kb in range(len(X.C)) if kb != k and (WHERE[kb] in near or sys.argv[3:] == ["all"]) for wb in ("true", "false")]
        print(no, line, d, test, w, "programs", n, "accepted", sum(g > 1 for g in G), "same", same, "B", len(J), sep="\t", file=out)
        with Pool(int(os.environ.get("J", 4))) as q: R = [r for r in q.imap(two, J, chunksize=4) if r]
        for kb, wb, c, i in sorted(R, key=lambda r: -r[2])[:6]: print("", "with", S.count("\n", 0, X.C[kb].start()) + 1, WHERE[kb], X.C[kb][0], wb, c, "right" if G[i] > 1 else "refused", repr(P[i]), sep="\t", file=out)
        print("", len(R) or "none", sep="\t", file=out, flush=True)
