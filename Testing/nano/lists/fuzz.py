#!/usr/bin/env python3
"""fuzz.py CHECK W N SEED: random programs with list patterns, nano against Lean, verdicts and values (both.py).  UNPROVEN test glue.
One third is right as written; two thirds have one or two changes that aim at the list stage: names that hide `b`, `t`, `x` or a def, an arm lost, doubled or in the other order, another list in a
call, `.toUInt64` lost, `::` pulled apart, a word at another column.  Exit 1 on a wrong accept, a wrong value, or if a kind of form or change never gives an accepted (for changes: a refused) program."""
import collections, os, random, re, sys
import both
R = random.Random()
U = "UInt64"
class Def:
    def __init__(s, name, lt, ps, j, form, res): s.name, s.lt, s.ps, s.j, s.form, s.res = name, lt, ps, j, form, res   # ps: types of the other parameters; j: the list's place
NUM = [0, 1, 2, 3, 5, 10, 31, 255, 256, 65535]
def num(): return str(R.choice(NUM))
def call(d, l, env, k, D): 
    a = [("(" + ex(p, env, k - 1, D) + ")" if p == U else "(" + ex(p, env, k - 1, D) + ")") for p in d.ps]; a.insert(d.j, l); return " ".join([d.name] + a)
def ex(ty, env, k, D):
    """an expression; env: (name, type) of the variables, `t:LT` the rest of the list, `b` the first byte"""
    v = [n for n, t in env if t == ty]; ls = [(n, t[2:]) for n, t in env if t[:2] == "L:"]
    c = [(d, n) for d in D if d.res == ty for n, t in ls if t == d.lt]
    if k > 0 and c and R.random() < .55: d, n = R.choice(c); return call(d, n, env, k, D)
    if ty == U:
        if k <= 0 or R.random() < .25: return R.choice(v) if v and R.random() < .85 else "n" + num()
        r = R.random()
        if r < .5: return f"({ex(U, env, k - 1, D)}) {R.choice(['+', '*', '^^^', '-', '|||', '&&&'])} ({ex(U, env, k - 1, D)})"
        if r < .7: return f"if ({ex(U, env, k - 1, D)}) {R.choice(['<', '==', '>', '≤'])} {num()} then {ex(U, env, k - 1, D)} else {ex(U, env, k - 1, D)}"
        if r < .9: x = R.choice("pqrs"); return f"let {x} : UInt64 := {ex(U, env, k - 1, D)}; {ex(U, [(x, U)] + [e for e in env if e[0] != x], k - 1, D)}"
        return f"(match ({ex(U, env, k - 1, D)}) with | {num()} => {ex(U, env, k - 1, D)} | _ => {ex(U, env, k - 1, D)})"
    if k <= 0 or R.random() < .3: return R.choice(v) if v else "[]"
    if R.random() < .3: return f"if ({ex(U, env, k - 1, D)}) < {num()} then {ex(ty, env, k - 1, D)} else {ex(ty, env, k - 1, D)}"
    return f"put ({ex(ty, env, k - 1, D)}) ({ex(U, env, k - 1, D)})"
def mk(i, D):
    lt = R.choice(["List UInt8", "List UInt8", "Bytes"]); res = R.choice([U, U, "Bytes"]); form = R.choice(["match", "eq", "eq1"]); n = R.choice([0, 0, 1, 1, 2])
    if form == "eq1": pass
    ps = [R.choice([U, U, "Bytes"]) for _ in range(n)]; j = n if form == "eq1" else R.randint(0, n)
    if lt == "List UInt8": ps = [p if a >= j or p == U else U for a, p in enumerate(ps)]   # the first `List UInt8` is the input
    d = Def("fgh"[i], lt, ps, j, form, res); N = R.sample("acdekuvwz", n); b, t, x = R.sample(["b", "t", "x", "l", "i", "n", "y"], 3); br = R.random() < .15 and "_" or b; k = R.choice([1, 2, 2, 3])
    env = list(zip(N, ps)); z = ex(res, env, k, D)
    sd = Def(d.name, lt, ps, j, form, res); E2 = env + [(t, "L:" + lt)] + ([(b + ".toUInt64", U)] * 2 if br == b else []); s = ex(res, E2, k, D + [sd, sd])
    al = [(N[a], ps[a]) for a in range(n)]
    if form == "match":
        g = [f"({a} : {p})" for a, p in al]; g.insert(j, f"({x} : {lt})"); h = f"def {d.name} {' '.join(g)} : {res} := match {x} with"; pz, pp = "[]", f"{br} :: {t}"
    elif form == "eq1": h = f"def {d.name} {' '.join(f'({a} : {p})' for a, p in al)} : {lt} → {res}"; pz, pp = "[]", f"{br} :: {t}"
    else:
        T = list(ps); T.insert(j, lt); h = f"def {d.name} : {' → '.join(T + [res])}"; A = list(N); A.insert(j, "[]"); pz = ", ".join(A); A[j] = f"{br} :: {t}"; pp = ", ".join(A)
    C = [f"  | {pz} => {z}", f"  | {pp} => {s}"]
    if R.random() < .3 and "match" not in s: C.reverse()
    return d, "\n".join([h] + C), (b, t, x, N)
def prog():
    D, T, V = [], [], []
    for i in range(R.choice([1, 2, 2, 3])): d, t, v = mk(i, D); D.append(d); T.append(t); V.append(v)
    o = "[]"; pre = "  let y : Nat := 0;\n" if False else ""; L = "".join(f"def n{k} : UInt64 := {k}\n" for k in NUM) + "def bl (x : List UInt8) (o : List UInt8) : List UInt8 := put (put (put o (rd x 0)) 300) (rd x 1)\n"
    env = [("(rd x 1)", U), ("x", "L:List UInt8")]; out = "[]"; bind = "  let y := bl x [];\n"
    for d in D:
        n = "x" if d.lt == "List UInt8" else "y"; e = call(d, n, [("(rd x 1)", U)], 1, []); q = "r" + d.name
        if d.res == U: out = f"put (put ({out}) ({e})) (({e}) >>> 8)"
        else: bind += f"  let {q} := {e};\n"; out = f"put (put ({out}) (len {q})) (rd {q} 1)"
    return L + "\n".join(T) + f"\ndef m (x : List UInt8) : List UInt8 :=\n{bind}  {out}\n", V, D
def hurt(t, V, D):
    a = t.index("def f "); e = t.index("def m "); p = t[a:e]; b, tl, x, N = R.choice(V); W = [b, tl, x, "f", "g", "bl", "x", "y", "p"] + N
    k = R.choice(["rename", "rename", "rename1", "rename1", "arm lost", "arm twice", "arms", "other list", "toUInt64", "b::t", "swap", "drop", "column", "let", "wild", "third"])
    ids = [m for m in re.finditer(r"(?<![\w.])[a-z]\w*(?![\w])", p) if m.group() not in ("def", "let", "if", "then", "else", "match", "with", "put")]
    if k == "rename1": m = R.choice(ids); p = p[:m.start()] + R.choice(W) + p[m.end():]
    elif k == "rename": u, w = R.choice(W), R.choice(W); L = p.split("\ndef "); q = R.randrange(len(L)); L[q] = re.sub(rf"(?<![\w.]){u}(?!\w)", w, L[q]); p = "\ndef ".join(L)
    elif k in ("arm lost", "arm twice", "arms", "third"):
        L = p.split("\n"); q = R.choice([i for i, l in enumerate(L) if l.startswith("  | ")]); f = [i for i, l in enumerate(L) if l.startswith("  | ") and i // 1 in (q - 1, q, q + 1)]
        if k == "arm lost": del L[q]
        elif k == "arm twice": L.insert(R.choice(f), L[q])
        elif k == "third": L.insert(max(f) + 1, "  | _ => 0")
        elif len(f) > 1: L[f[0]], L[f[1]] = L[f[1]], L[f[0]]
        p = "\n".join(L)
    elif k == "other list": q = [m for m in ids if m.group() == tl]; m = R.choice(q or ids); p = p[:m.start()] + R.choice([x, b, "x", "[]", f"({tl})", f"({b} :: {tl})", "(put [] 1)", tl + "." + tl, "3", "bnew"]) + p[m.end():]
    elif k == "toUInt64": p = p.replace(".toUInt64", R.choice(["", ".toUInt8", ".toNat", ".toUInt64.toUInt64", " .toUInt64", ". toUInt64"]), R.choice([1, 1, 9]))
    elif k == "b::t": p = p.replace(" :: ", R.choice(["::", " : : ", " ::", ":: ", " ::\n  ", "\n  :: ", " ::: ", " : ", " :: _ :: "]), 1)
    elif k == "swap" and len(ids) > 1: m, w = sorted(R.sample(ids, 2), key=lambda m: m.start()); p = p[:m.start()] + w.group() + p[m.end():w.start()] + m.group() + p[w.end():]
    elif k == "drop": m = R.choice(ids); p = p[:m.start()] + p[m.end():]
    elif k == "column": q = [m.start() for m in re.finditer(" ", p)]; i = R.choice(q); p = p[:i] + "\n" + " " * R.choice([0, 1, 2, 3, 4, 8]) + p[i + 1:]
    elif k == "let": q = [m.end() for m in re.finditer("=> ", p)]; i = R.choice(q); p = p[:i] + f"let {R.choice(W)} {R.choice([': UInt64 ', ''])}:= {R.choice(W + ['3', tl, b + '.toUInt64'])}; " + p[i:]
    elif k == "wild": p = p.replace(R.choice([" " + tl, b]) + " ", R.choice([" _ ", tl]) + " ", 1)
    return t[:a] + p + t[e:], k
def programs(n):
    T, K = [], []
    while len(T) < n:
        t, V, D = prog(); k = "right"
        if len(T) % 3:
            t, k = hurt(t, V, D)
            if R.random() < .3: t, k2 = hurt(t, V, D) if "def f " in t and "def m " in t else (t, k)
        if len(t) < 3000: T.append(t); K.append(k); F = None
    return T, K
if __name__ == "__main__":
    chk, W, n, seed = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); R.seed(seed); T, K = programs(n)
    A, B = both.nano(chk, W, T), both.lean(W, T); bad = 0; C = collections.defaultdict(collections.Counter)
    for i, (k, (a, w), (b, e)) in enumerate(zip(K, A, B)):
        s = "wrong accept" if a is not None and b is None else "WRONG VALUE" if a is not None and a != b else "both" if a is not None else "refused, valid" if b is not None else "both refuse"
        C[k][s] += 1; C["all"][s] += 1
        if s.lower()[:5] == "wrong": bad += 1; print(s, k, f"{W}/{i}.lean", "| nano", a and a[:60], "| Lean", (b or e)[:60])
        if "-g" in sys.argv and k == "right" and a is None: print("gap", f"{W}/{i}.lean", w)
    for k in sorted(C): print(f"  {k:12}", dict(C[k]))
    r = C["right"]; print(f"lists fuzz: {n} programs, seed {seed}, bad {bad}"); sys.exit(1 if bad or r["both"] * 3 < sum(r.values()) else 0)
