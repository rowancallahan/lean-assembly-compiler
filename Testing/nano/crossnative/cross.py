#!/usr/bin/env python3
"""cross.py CHECK NANORUN DIR SEED N : random programs that use `Nat` (parameters, results, loop states, patterns), structures, enums, `Bool`, `Buf` fields, a type whose constructors have fields and `Option` TOGETHER, against Lean.  UNPROVEN test glue.
For each program: the rules (CHECK: numrule/check.lean) with `Sem`'s output, the compiler B2.bin run by NANORUN with the output of the code it makes, and Lean.
Findings (exit 1): nano accepts what Lean refuses; a value is not Lean's; the compiler and the rules disagree (the ownership stage alone may refuse more: a program with a `Buf`);
the term writer refuses what the parser accepts.  Two programs in five have ONE value of a wrong type on purpose: the summary counts them as `wanted<-given` (what Lean refuses of them).
B2=file: another compiler.  RULES=1: without the compiler (for a planted mistake in the rules)."""
import collections, os, random, re, subprocess, sys
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(H + "/../../.."); LEAN = os.environ.get("LEAN", "lean"); BATCH = 50
PRE = open(f"{R}/Nano/Main/Prelude.lean").read(); B2 = os.environ.get("B2", f"{R}/Testing/nano/v2self/B2.bin"); RULES = os.environ.get("RULES")
HELP = """inductive C where
  | r | g | b
deriving DecidableEq
structure P where
  x : UInt64
  y : UInt64
structure E where
  c : C
  f : Bool
  n : UInt64
structure O where
  buf : Buf
  n : UInt64
structure Q where
  p : P
  e : E
  k : UInt64
structure K where
  i : Nat
  u : UInt64
structure L where
  k : K
  c : C
  j : Nat
def sel (u : UInt64) : Nat := if u < 3 then 2 else if u < 100 then 5 else 9
def mx (i j : Nat) : Nat := if i < j then j else i
def cn (c : C) : Nat := match c with | .r => 0 | .g => 1 | .b => 4
def bn (p : Bool) (n : Nat) : Nat := if p then n else 3
def nu (n : Nat) : UInt64 := if n == 0 then 100 else if n < 3 then 101 else if n ≤ 5 then 102 else if n = 9 then 103 else 104
def cu (c : C) : UInt64 := match c with | .r => 7 | .g => 11 | .b => 13
def bu (p : Bool) (u : UInt64) : UInt64 := if p then u else u + 1
def fc (u : UInt64) : C := if u < 5 then .r else if u < 90 then .g else .b
def nc (n : Nat) : C := if n = 0 then .g else if n < 4 then .b else .r
def nb (n : Nat) (c : C) : Bool := n < 5 && c != .g
def mkp (u : UInt64) (n : Nat) : P := ⟨u, if n < 4 then u + 1 else 6⟩
def mke (c : C) (n : Nat) : E := ⟨c, n ≤ 4, 8⟩
def mkq (p : P) (e : E) : Q := ⟨p, e, p.x + e.n⟩
def qn (q : Q) : Nat := if q.e.f then cn q.e.c else 9
def mkk (n : Nat) (u : UInt64) : K := ⟨if n < 4 then n else 7, u⟩
def mkl (k : K) (n : Nat) : L := ⟨k, .b, n⟩
def kn (k : K) : Nat := if k.u < 9 then k.i else 2
def onew (u : UInt64) : O := ⟨bpush bnew u, 1⟩
def opush (o : O) (n : Nat) (u : UInt64) : O := if n < 4 then { o with buf := bpush o.buf u, n := o.n + 1 } else o
def osum (o : O) : UInt64 := if 0 < bsize o.buf then bget o.buf 0 * 10 + bsize o.buf + o.n else o.n
"""
HELPO = """inductive S where
  | v (u : UInt64) | w (c : C) (p : P) | z
def mks (u : UInt64) (c : C) : S := if u < 9 then .v u else if u < 120 then .w c ⟨u, 3⟩ else .z
def su (s : S) : UInt64 := match s with | .v u => u | .w c p => cu c * 3 + p.x + p.y | .z => 17
def om (u : UInt64) : Option UInt64 := if u < 100 then some (u + 1) else none
def mo (o : Option UInt64) (d : UInt64) : UInt64 := match o with | none => d | some x => x
def mn (o : Option UInt64) : Nat := match o with | none => 1 | some x => sel x
def oj (p : P) (b : Bool) : Option P := if b then some p else none
def jo (o : Option P) : P := match o with | some p => p | none => ⟨5, 6⟩
def sj (s : S) : Option P := match s with | .w _ p => some p | .v _ => none | .z => none
"""   # in three programs of five: the others have no `Option`, and the types stage starts without its row
SHOW = """def shP (p : P) : UInt64 := p.x * 31 + p.y
def shE (e : E) : UInt64 := cu e.c * 5 + bu e.f e.n
def shQ (q : Q) : UInt64 := shP q.p * 3 + shE q.e + q.k
def shK (k : K) : UInt64 := nu k.i * 7 + k.u
def shL (l : L) : UInt64 := shK l.k * 3 + cu l.c + nu l.j
"""
MAIN = """
def w8 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, v => o
  | n + 1, x, o, v => w8 n x (put o v) (v >>> 8)
def m (x : List UInt8) : List UInt8 := w8 8 x [] (%s)
"""
T = dict(K="K", L="L", U="UInt64", N="Nat", C="C", B="Bool", P="P", E="E", O="O", Q="Q", F="Buf", S="S", M="Option UInt64", J="Option P")
FL = dict(K=[("i", "N"), ("u", "U")], L=[("k", "K"), ("c", "C"), ("j", "N")], P=[("x", "U"), ("y", "U")], E=[("c", "C"), ("f", "B"), ("n", "U")], O=[("buf", "F"), ("n", "U")], Q=[("p", "P"), ("e", "E"), ("k", "U")])
TOU = dict(K="shK %s", L="shL %s", U="%s", N="nu %s", C="cu %s", B="bu %s 5", P="shP %s", E="shE %s", O="osum %s", Q="shQ %s", S="su %s", M="mo %s 23", J="shP (jo %s)")
class G:
    def __init__(s, r): s.r, s.c, s.lp, s.kind = r, 0, [], "-"; s.left = 1 if r.random() < .4 else 0; s.o = "SMJ" if r.random() < .6 else ""
    def p(s, x): return s.r.random() < x
    def fresh(s): s.c += 1; return f"v{s.c}"
    def paths(s, t, env):
        o = []
        def go(p, u):
            if u == t: o.append(p)
            for f, w in FL.get(u, []): go(f"{p}.{f}", w)
        for v, u in env: go(v, u)
        return o
    def lit(s, t):
        r = s.r
        return {"U": lambda: r.choice(["0", "1", "2", "3", "7", "64", "300", "18446744073709551615"]), "N": lambda: r.choice(["0", "1", "2", "3", "4", "5", "9"]), "C": lambda: r.choice(["C.r", "C.g", "C.b"]), "B": lambda: r.choice(["true", "false"]),
                "K": lambda: f"(K.mk {s.lit('N')} a)", "L": lambda: f"(mkl {s.lit('K')} {s.lit('N')})", "P": lambda: f"(P.mk {s.lit('U')} a)", "E": lambda: f"(E.mk {s.lit('C')} {s.lit('B')} 4)", "O": lambda: f"(onew {s.lit('U')})", "Q": lambda: f"(mkq {s.lit('P')} {s.lit('E')})", "F": lambda: f"(bpush bnew {s.lit('U')})",
                "S": lambda: r.choice([f"(S.v {s.lit('U')})", f"(S.w {s.lit('C')} ⟨a, 2⟩)", "S.z"]), "M": lambda: r.choice(["none", f"(some {s.lit('U')})"]), "J": lambda: r.choice(["none", f"(some {s.lit('P')})"])}[t]()
    def var(s, t, env): P = s.paths(t, env); return s.r.choice(P[-6:]) if P else s.lit(t)
    def swap(s, t):   # the one wrong type
        if s.left and s.p(.12):
            u = s.r.choice([w for w in ("NNNNNNCBPEQKL" + s.o if t == "U" else "UUUUCBPK" + s.o if t == "N" else "UNCBPEQOKL" + s.o) if w != t]); s.left = 0; s.kind = f"{t}<-{u}"; return u
        return t
    def at(s, t, env, d):   # an argument
        e = s.ex(t, env, d); return e if e[0] in "({⟨" or " " not in e else f"({e})"
    def cond(s, env, d):
        r = s.r; q = r.randrange(7); e = lambda t: s.at(t, env, d - 1)
        if q < 2: return f"{e('U')} {r.choice(['<', '==', '≤', '=', '≠', '>'])} {e('U')}"
        if q < 4: return f"{e('N')} {r.choice(['<', '==', '≤', '=', '≠', '>', '!=', '≥'])} {e('N')}"
        if q == 4: return f"{e('C')} {r.choice(['==', '!='])} {e('C')}"
        if q == 5: return s.var("B", env)
        return f"{s.var('B', env)} && {s.var('N', env)} < {s.lit('N')}"
    def call(s, t, env, d):
        a = lambda u: s.at(u, env, d - 1); r = s.r
        f = {"U": [lambda: f"nu {a('N')}", lambda: f"cu {a('C')}", lambda: f"bu {a('B')} {a('U')}", lambda: f"shP {a('P')}", lambda: f"(mkp {a('U')} {a('N')}).y", lambda: f"(mke {a('C')} {a('N')}).n"],
             "N": [lambda: f"sel {a('U')}", lambda: f"mx {a('N')} {a('N')}", lambda: f"cn {a('C')}", lambda: f"bn {a('B')} {a('N')}", lambda: f"qn {a('Q')}", lambda: f"kn {a('K')}", lambda: f"(mkk {a('N')} {a('U')}).i"], "K": [lambda: f"mkk {a('N')} {a('U')}", lambda: f"(mkl {a('K')} {a('N')}).k"], "L": [lambda: f"mkl {a('K')} {a('N')}"],
             "C": [lambda: f"fc {a('U')}", lambda: f"nc {a('N')}", lambda: f"(mke {a('C')} {a('N')}).c"], "B": [lambda: f"nb {a('N')} {a('C')}", lambda: f"(mke {a('C')} {a('N')}).f"],
             "P": [lambda: f"mkp {a('U')} {a('N')}", lambda: f"(mkq {a('P')} {a('E')}).p"], "E": [lambda: f"mke {a('C')} {a('N')}"], "Q": [lambda: f"mkq {a('P')} {a('E')}"],
             "O": [lambda: f"onew {a('U')}", lambda: f"opush {a('O')} {a('N')} {a('U')}"], "F": [lambda: f"bpush {a('F')} {a('U')}"],
             "S": [lambda: f"mks {a('U')} {a('C')}", lambda: f"S.w {a('C')} {a('P')}"], "M": [lambda: f"om {a('U')}", lambda: f"some {a('U')}"], "J": [lambda: f"oj {a('P')} {a('B')}", lambda: f"sj {a('S')}", lambda: f"some {a('P')}"]}
        if s.o: f["U"] += [lambda: f"su {a('S')}", lambda: f"mo {a('M')} {a('U')}"]; f["N"] += [lambda: f"mn {a('M')}"]; f["P"] += [lambda: f"jo {a('J')}"]
        f = f[t]
        L = [l for l in s.lp if l[3] == t]
        if L and s.p(.5):
            n, ts, c, _ = r.choice(L); return " ".join([n] + [r.choice(["3", "4", "(sel a)", "n"] if any(v == "n" for v, _ in env) else ["3", "2"]) if i == c else a(u) for i, u in enumerate(ts)])
        return r.choice(f)()
    def ex(s, t, env, d):
        t = s.swap(t); r = s.r; q = r.random()
        if d <= 0 or q < .35: return s.lit(t) if s.p(.2) else s.var(t, env)
        if q < .65: return f"({s.call(t, env, d)})"
        if q < .75 and t != "F": return f"(if {s.cond(env, d - 1)} then {s.ex(t, env, d - 1)} else {s.ex(t, env, d - 1)})"
        if t == "U": return f"({s.ex(t, env, d - 1)} {r.choice('+-*')} {s.ex(t, env, d - 1)})"
        if t == "B": return f"({s.at('N', env, 0)} < {s.lit('N')})" if s.p(.5) else f"(!{s.at('B', env, 0)})"
        if t in FL:
            w = s.paths(t, env)
            if w and s.p(.5): return "{ %s with %s }" % (r.choice(w), ", ".join(f"{f} := {s.ex(u, env, d - 1)}" for f, u in r.sample(FL[t], r.choice([1, 1, 2]))))
            a = [s.at(u, env, d - 1) for _, u in FL[t]]; return f"({t}.mk {' '.join(a)})" if s.p(.5) else f"⟨{', '.join(a)}⟩"
        return s.var(t, env)
    def blk(s, t, env, d):
        r = s.r; q = r.random()
        if d <= 0: return s.ex(t, env, 1)
        if q < .55:
            u = r.choice("UNNCBPEOQKKL" + s.o); v = s.fresh(); e = s.ex(u, env, d - 1); u2 = u
            if s.p(.1): old = r.choice([w for w, _ in env if w != "a"] or [v]); env = [x for x in env if x[0] != old]; v = old
            asc = f" : {T[u]}" if (u in FL or u in "CBSMJ" or (u == "U" and s.p(.5)) or (u == "N" and s.p(.4))) else ""
            return f"let {v}{asc} := {e}; {s.blk(t, env + [(v, u2)], d - 1)}"
        if q < .7:
            u = r.choice("UNC" + s.o)
            if u == "S": x, y, z = s.fresh(), s.fresh(), s.fresh(); return f"match {s.var('S', env)} with | .v {x} => {s.ex(t, env + [(x, 'U')], d - 1)} | .w {y} {z} => {s.ex(t, env + [(y, 'C'), (z, 'P')], d - 1)} | .z => {s.ex(t, env, d - 1)}"
            if u in "MJ": x = s.fresh(); A = [f"| none => {s.ex(t, env, d - 1)}", f"| some {x} => {s.ex(t, env + [(x, 'U' if u == 'M' else 'P')], d - 1)}"]; return f"match {s.var(u, env)} with " + " ".join(A[::r.choice([1, -1])])
            if u == "C": return f"match {s.at('C', env, 0)} with | .r => {s.ex(t, env, d - 1)} | .g => {s.ex(t, env, d - 1)} | .b => {s.ex(t, env, d - 1)}"
            return f"match {s.var(u, env)} with | {r.choice('012')} => {s.ex(t, env, d - 1)}{f' | {r.choice([4, 5, 9])} => {s.ex(t, env, d - 1)}' if s.p(.4) else ''} | _ => {s.ex(t, env, d - 1)}"
        if q < .85: return f"if {s.cond(env, d - 1)} then {s.blk(t, env, d - 1)} else {s.blk(t, env, d - 1)}"
        return s.ex(t, env, d)
    def loop(s):
        r = s.r; n = f"l{len(s.lp)}"; k = r.choice([2, 3, 3, 4]); ts = [r.choice("UNCBPEOQKL" + s.o) for _ in range(k)]; c = r.randrange(k); ts[c] = "N"; res = r.choice("UNCBPEOQKL" + s.o)
        if "U" not in ts: ts.append("U"); k += 1
        ia = [i for i in range(k) if ts[i] == "U"][0]; nm = ["a" if i == ia else f"s{i}" for i in range(k)]; env = [(nm[i], ts[i]) for i in range(k) if i != c]
        z = s.blk(res, env, 1); env = env + [('j', 'N')] * 2 if s.p(.7) else env   # the predecessor as a value
        rec = f"{n} {' '.join('j' if i == c else s.at(ts[i], env, 1) for i in range(k))}"
        if s.p(.3): v = s.fresh(); u = r.choice("UNP"); rec = f"let {v}{' : P' if u == 'P' else ''} := {s.ex(u, env, 1)}; {rec}"
        if s.p(.3): rec = f"if {s.cond(env, 0)} then {s.ex(res, env, 1)} else {rec}"
        z, rec = (f"({e})" if e.startswith("match") else e for e in (z, rec))
        if s.p(.4): q = f"def {n} {' '.join(f'({nm[i] if i != c else chr(110)} : {T[ts[i]]})' for i in range(k))} : {T[res]} :=\n  match n with\n  | 0 => {z}\n  | j + 1 => {rec}\n"
        else: q = f"def {n} : {' → '.join(T[t] for t in ts)} → {T[res]}\n  | {', '.join('0' if i == c else nm[i] for i in range(k))} => {z}\n  | {', '.join('j + 1' if i == c else nm[i] for i in range(k))} => {rec}\n"
        s.lp.append((n, ts, c, res)); return q
    def prog(s):
        r = s.r; h = HELP + (HELPO if s.o else ""); L = "".join(s.loop() for _ in range(r.choice([0, 1, 1, 2]))); t = r.choice("UNCBPEOQKL" + s.o); o = [("s", "S"), ("w", "M"), ("j", "J")] if s.o else []
        g = f"def g (a : UInt64) (n : Nat) (c : C) (q : Q) (o : O) (k : K) (l : L){' (s : S) (w : Option UInt64) (j : Option P)' if o else ''} : {T[t]} :=\n  {s.blk(t, [('a', 'U'), ('n', 'N'), ('c', 'C'), ('q', 'Q'), ('o', 'O'), ('k', 'K'), ('l', 'L')] + o, r.choice([1, 2, 3]))}\n"
        inp = dict(K="(mkk (sel (rd x 0)) (rd x 1))", L="(mkl (mkk 9 (rd x 2)) (sel (rd x 1)))", U="(rd x 1)", N="(sel (rd x 0))", C="(fc (rd x 2))", B="(rd x 1 < 4)", P="(mkp (rd x 0) 3)", E="(mke (fc (rd x 1)) 5)", O="(onew (rd x 0))", Q="(mkq (mkp (rd x 1) 7) (mke (fc (rd x 0)) 2))", S="(mks (rd x 0) (fc (rd x 1)))", M="(om (rd x 1))", J="(oj (mkp (rd x 0) 2) (rd x 1 < 40))")
        call = [(f"({n} {' '.join(inp[u] if i != q else r.choice(['3', '5']) for i, u in enumerate(ts))})", w) for n, ts, q, w in s.lp] + [("(g (rd x 0) (sel (rd x 1)) (fc (rd x 2)) (mkq (mkp (rd x 2) 2) (mke (fc (rd x 1)) 4)) (onew (rd x 0)) (mkk (sel (rd x 2)) (rd x 1)) (mkl (mkk 2 (rd x 0)) (sel (rd x 1)))" + (" (mks (rd x 1) (fc (rd x 0))) (om (rd x 0)) (oj (mkp (rd x 1) 9) (rd x 0 < 50))" if o else "") + ")", t)]
        return L + g, h + SHOW + L + g + MAIN % " + ".join(f"(i{i} x) * {2 * i + 1}" for i in range(len(call))), s.kind, [f"def i{i} (x : List UInt8) : UInt64 := {TOU[w] % e}\n" for i, (e, w) in enumerate(call)]
def text(r):
    g, t, k, I = G(r).prog(); i = t.index("\ndef w8"); return g, t[:i + 1] + "".join(I) + t[i + 1:], k
INS = [[], [1, 2, 3], [3, 1, 63], [60, 255, 7], [200, 4, 0, 255], [9, 64, 100, 2]]
def compiled(nr, F):
    """None: the compiler refuses; else the outputs of the code it makes"""
    end = lambda p: "refused" if "nano: program refused" in p.stderr else re.search(r"status (-?\d+) ", p.stderr)[1]; run = lambda *a: subprocess.run([nr, *a], capture_output=True, text=True)
    v = end(run(B2, F + ".lean", F + ".bin", "1900")); assert v in ("0", "refused"), (F, v)
    if v == "refused": return None
    o = []
    for j, i in enumerate(INS): open(F + ".i", "wb").write(bytes(i)); assert end(run(F + ".bin", F + ".i", F + ".o")) == "0", F; o.append(" ".join(map(str, open(F + ".o", "rb").read())))
    return o
def job(z):
    check, nr, D, seed, k, n = z; P = [text(random.Random(f"{seed}/{i}")) for i in range(k, k + n)]; F = f"{D}/{k}"
    open(F + ".ins", "w").write("\n".join(" ".join(map(str, i)) for i in INS) + "\n")
    for i, (_, t, _) in enumerate(P): open(f"{F}.{i}.lean", "w").write(t)
    open(F + ".list", "w").write("".join(f"{F}.{i}.lean\n" for i in range(len(P))))
    R = [l.split(" ", 1)[1] for l in subprocess.run([check, F + ".list", F + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(R) == len(P)
    s = PRE; rng = []
    for i, (g, t, _) in enumerate(P):
        a = s.count("\n") + 1; s += f"namespace P{i}\n{t}" + "".join(f"#eval IO.println (\"@{i} {j} \" ++ \" \".intercalate ((m {x}).map fun b => toString b.toNat))\n" for j, x in enumerate(INS)) + f"end P{i}\n"; rng.append((a, s.count("\n")))
    open(F + ".all.lean", "w").write(s); o = subprocess.run([LEAN, "-DmaxErrors=1000000", F + ".all.lean"], capture_output=True, text=True, timeout=900); o = o.stdout + o.stderr; assert "PANIC" not in o, F
    err = [(int(x), m) for x, m in re.findall(r"all\.lean:(\d+):\d+: error:? ?(.*)", o)]; val = {(int(a), int(b)): c for a, b, c in re.findall(r"(?m)^@(\d+) (\d+) ([\d ]+)$", o)}; res = []; bad = []
    for i, (g, t, kind) in enumerate(P):
        E = [m for e, m in err if rng[i][0] <= e <= rng[i][1]]; rej = bool(E); r = R[i]; v = r.split(" ")[0]
        if not rej: assert all((i, j) in val for j in range(len(INS))), (F, i, o[:500])
        want = None if rej else [val[i, j] for j in range(len(INS))]
        if "DIFFERS" in r: bad.append(("CODE DIFFERS FROM THE RULE", g, r[:40]))
        if v == "emit": bad.append(("THE TERM WRITER REFUSES WHAT THE PARSER ACCEPTS", g, kind))
        if v == "ok":
            if rej: bad.append(("LEAN REJECTS", g, E[:1]))
            elif r.split(" = ", 1)[1].split(";") != want: bad.append(("WRONG VALUE", g, (r.split(" = ", 1)[1], want)))
        if not RULES:
            c = compiled(nr, f"{F}.{i}")
            if c is None and v == "ok": v = "own"
            elif c is not None and v != "ok": bad.append(("THE COMPILER ACCEPTS WHAT THE RULES REFUSE", g, v))
            elif c is not None and not rej and c != want: bad.append(("WRONG VALUE (compiled)", g, (c, want)))
        if v != "ok" and not rej and os.environ.get("NARROW"): print("NARROW", v, kind, g)
        res.append((v, rej, kind))
    return res, bad
if __name__ == "__main__":
    check, nr, D, seed, n = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), sys.argv[4], int(sys.argv[5]); os.makedirs(D, exist_ok=True)
    with Pool(int(os.environ.get("JOBS", "4"))) as p: out = p.map(job, [(check, nr, D, seed, k, min(BATCH, n - k)) for k in range(0, n, BATCH)], chunksize=1)
    res = [x for o, _ in out for x in o]; bad = [x for _, b in out for x in b]; c = lambda f: sum(map(f, res)); ok = c(lambda r: r[0] == "ok"); K = collections.Counter(r[2] for r in res if r[1])
    print(f"{len(res)} programs; Lean accepts {c(lambda r: not r[1])}; nano accepts {ok}, refuses valid ones: {dict(collections.Counter(r[0] for r in res if r[0] != 'ok' and not r[1]))}; Lean refuses, by planted mistake: {dict(K.most_common())}")
    print(f"findings {dict(collections.Counter(b[0] for b in bad))}")
    for b in sorted(bad, key=lambda b: len(b[1]))[:int(os.environ.get("SHOW", "4"))]: print(b[0], b[2]); print(b[1])
    assert ok * 5 >= len(res), "too few accepted"; assert n < 1000 or (K["U<-N"] and K["N<-U"] and len(K) > 20), "too few kinds of mistakes"; sys.exit(bool(bad))
