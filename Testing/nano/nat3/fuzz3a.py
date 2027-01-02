#!/usr/bin/env python3
"""fuzz3a.py CHECK DIR SEED N : random programs with `Nat` as a type of parameters, results, lets and loop states (Testing/notes/NAT_STEP3.md, all parts; no arithmetic on Nats);
nano's rules (CHECK: numrule/check.lean) against Lean.  UNPROVEN test glue.
A program the rules accept => Lean accepts it, and `Sem` gives Lean's output.  Exit 1 otherwise.
About one def in four has a mistake on purpose (class Bad): a Nat for a UInt64, two counters' patterns, a wrong argument at the counter's place, a shadowed predecessor."""
import collections, os, random, re, subprocess, sys
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); LEAN = os.environ.get("LEAN", "lean"); B = 100
PRE = open(f"{H}/../../../Nano/Main/Prelude.lean").read()
HELP = """def sel (c : UInt64) : Nat := if c < 3 then 2 else if c < 100 then 5 else 9
def cnt : Nat → UInt64 → UInt64
  | 0, a => a
  | n + 1, a => cnt n (a + 1)
def mx (i j : Nat) : Nat := if i < j then j else i
def mix (c : UInt64) (i : Nat) : UInt64 := if i < 4 then c else c * 3
def tw (u : UInt64) (i : Nat) : Nat × UInt64 := if u < 50 then (i, u + 1) else (sel u, u)
def xout (p : Nat × UInt64) : UInt64 := let (i, u) := p; mix u i + 9
def nout (i : Nat) : UInt64 := if i == 0 then 100 else if i < 3 then 101 else if i ≤ 5 then 102 else if i = 7 then 103 else if i < 10 then 104 else if 18446744073709551615 ≤ i then 105 else 106
"""
MAIN = """
def w8 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, v => o
  | n + 1, x, o, v => w8 n x (put o v) (v >>> 8)
def m (x : List UInt8) : List UInt8 := w8 8 x [] (%s)
"""
T = dict(U="UInt64", N="Nat", X="Nat × UInt64")
class G:
    def __init__(s, r): s.r, s.c, s.lp = r, 0, []; s.bad = r.random() < .3; s.kind = "-"; s.lpi = True
    def p(s, x): return s.r.random() < x
    def fresh(s): s.c += 1; return f"v{s.c}"
    def lit(s, t):
        if t == "X": return f"({s.r.choice('nk') if s.p(.7) else s.lit('N')}, {s.lit('U')})" if not s.lpi else f"(sel {s.lit('U')}, {s.lit('U')})"   # a tuple
        return s.r.choice(["0", "1", "2", "3", "5", "7", "9"] + ["64", "300", "18446744073709551615"] * (t == "U" or s.p(.15)))
    def var(s, t, env):
        o = s.bad and s.p(.05); vs = [v for v, u in env if (u == t) != o]
        if o and vs: s.kind = "mixed"
        return s.r.choice(vs) if vs else s.lit(t)
    def cond(s, env, d):
        t = s.r.choice("UNN"); a, b = s.ex(t, env, d - 1), s.ex(t, env, d - 1)
        if s.p(.3): a = s.lit(t)
        elif s.p(.4): b = s.lit("N")
        return f"{a} {s.r.choice(['<', '==', '>', '<=', '>=', '!=', '=', '≤', '≥', '≠'])} {b}"
    def at(s, t, env, d): return s.r.choice([s.var(t, env), s.lit(t), f"({s.ex(t, env, d)})", f"({s.blk(t, env, d)})"])
    def cn(s, env, first):   # an argument for a counter: small, else Lean's own run is slow
        return s.r.choice(["n", "k", "4", "0", "(len' x)" if any(v == "x" for v, _ in env) else "3"] + (["(sel a)", "(if a < b then n else 3)", "(if n < k then 2 else 6)"] if first or s.p(.05) else [])) if any(v == "n" for v, _ in env) else "3"
    def call(s, t, env, d):
        f = [lambda: f"tw {s.at('U', env, d - 1)} {s.at('N', env, d - 1)}"] if t == "X" else [lambda: f"sel {s.at('U', env, d - 1)}", lambda: f"mx {s.at('N', env, d - 1)} {s.at('N', env, d - 1)}"] if t == "N" else [lambda: f"mix {s.at('U', env, d - 1)} {s.at('N', env, d - 1)}", lambda: f"xout {s.at('X', env, d - 1)}", lambda: f"cnt {s.cn(env, True)} {s.at('U', env, d - 1)}"]
        L = [l for l in s.lp if l[3] == t]
        if L:
            n, ts, c, _ = s.r.choice(L); f += [lambda: " ".join([n] + [s.cn(env, c == 0) if i == c else s.at(u, env, d - 1) for i, u in enumerate(ts)])] * 3
        return s.r.choice(f)()
    def ex(s, t, env, d):
        q = s.r.random()
        if d <= 0 or q < .3: return s.lit(t) if s.p(.25) else s.var(t, env)
        if q < .55: return "(" + s.call(t, env, d) + ")"
        if t == "X" and q < .7:
            a, b = s.ex("N", env, d - 1), s.ex("U", env, d - 1)
            if s.bad and s.p(.1): a, b, s.kind = b, a, "tuple"
            return f"({a}, {b})"
        if q < .75: return f"(if {s.cond(env, d - 1)} then {s.ex(t, env, d - 1)} else {s.ex(t, env, d - 1)})"
        if t == "U": return f"({s.ex(t, env, d - 1)} {s.r.choice('+-*')} {s.ex(t, env, d - 1)})"
        if s.bad and s.p(.1): s.kind = "arithmetic"; return f"({s.var('N', env)} + 1)"
        return s.var(t, env)
    def blk(s, t, env, d):
        q = s.r.random()
        if d <= 0: return s.ex(t, env, 0)
        if q < .4:
            v = s.fresh(); u = s.r.choice("UUNNX")
            if u == "X" and s.p(.7):   # `let (v, w) := …`
                w = s.fresh(); return f"let ({v}, {w}) := {s.call(u, env, d - 1) if s.p(.4) else s.ex(u, env, d - 1)}; {s.blk(t, env + [(v, 'N'), (w, 'U')] * 2, d - 1)}"
            if s.p(.25): return f"let {v} := {s.lit('N') if s.p(.6) else f'if {s.cond(env, 0)} then {s.r.randrange(9)} else {s.r.randrange(9)}'}; {s.blk(t, env + [(v, 'N')] * 2, d - 1)}"
            if s.p(.1): v = s.r.choice([w for w, _ in env if w != "x"] or [v])   # shadows
            if u != "X" and s.p(.4):   # `let v : Nat := …`, `let v : UInt64 := …`, also of a block (3d)
                w = u
                if s.bad and s.p(.15): w = "N" if u == "U" else "U"; s.kind = "annotation"
                e = s.blk(u, env, d - 1) if s.p(.6) else s.lit(u) if s.p(.3) else s.ex(u, env, d - 1); e = f"({e})" if re.search(r"\bmatch\b|\blet\b", e) and s.p(.5) else e
                return f"let {v} : {T[w]} := {e}; {s.blk(t, [e for e in env if e[0] != v] + [(v, u)] * 2, d - 1)}"
            return f"let {v} := {s.call(u, env, d - 1) if s.p(.5) else s.ex(u, env, d - 1)}; {s.blk(t, [e for e in env if e[0] != v] + [(v, u)], d - 1)}"
        if q < .55:
            u = s.r.choice("UNN"); return f"match {s.var(u, env)} with | {s.r.choice('0123')} => {s.ex(t, env, d - 1)}{f' | {s.r.choice([4, 5, 9])} => {s.ex(t, env, d - 1)}' if s.p(.4) else ''} | _ => {s.ex(t, env, d - 1)}"
        if q < .7: return f"if {s.cond(env, d - 1)} then {s.blk(t, env, d - 1)} else {s.blk(t, env, d - 1)}"
        return s.ex(t, env, d)
    def loop(s):
        r = s.r; n = f"l{len(s.lp)}"; k = r.choice([1, 2, 2, 3, 3, 4]); ts = [r.choice("UUNNNX") for _ in range(k)]; c = r.randrange(k); ts[c] = "N"; res = r.choice("UUNNX")
        if k == 1: ts.append("U"); k = 2
        S = [f"s{i}" for i in range(k)]; Z = [f"z{i}" for i in range(k)]; P = "j"; bad = r.choice(["swap", "other", "lit", "two", "place", "shadow", "succ", "litpat"]) if s.bad and s.p(.7) else ""
        if bad and ("N" in ts[:c] + ts[c + 1:] or bad in ("shadow", "succ", "lit")): s.kind = bad
        else: bad = ""
        o = [i for i in range(k) if i != c and ts[i] == "N"]; oc = r.choice(o) if o else None
        envz = [(Z[i], ts[i]) for i in range(k) if i != c]; envs = [(S[i], ts[i]) for i in range(k) if i != c] + [] if bad == "shadow" or s.p(.3) else [(S[i], ts[i]) for i in range(k) if i != c] + [(P, "N")] * 2   # j as a value (3b)
        a = [P if i == c else s.at(ts[i], envs, 1) for i in range(k)]
        if bad == "swap": a[c], a[oc] = S[oc], P
        if bad == "other": a[c] = S[oc]
        if bad == "lit": a[c] = "2"
        rec = f"{n} {' '.join(a)}"
        if bad == "shadow": rec = f"let j := {r.choice(['3', S[oc] if o else '2'])}; {rec}"
        elif s.p(.3): v = s.fresh(); u = r.choice("UNX"); rec = f"let {v} := {s.ex(u, envs, 1)}; {rec}"
        if s.p(.3): rec = f"if {s.cond(envs, 0)} then {s.ex(res, envs, 1)} else {rec}"
        z = s.blk(res, envz, 1); z = f"({z})" if "match" in z else z; rec = f"({rec})" if rec.startswith("match") else rec; pz = [("0" if i == c else Z[i]) for i in range(k)]; ps = [(f"{P} + 1" if i == c else S[i]) for i in range(k)]
        if bad == "two": pz[oc], ps[oc] = "0", "i + 1"; z = s.lit(res)
        if bad == "place": ps[c], ps[oc] = S[oc], f"{P} + 1"; ps = [S[c] if i == c else p for i, p in enumerate(ps)]
        if bad == "succ": rec = re.sub(r"\bj\b", "(j)", rec, count=1) if rec.startswith(n) and c == 0 else rec.replace(f" {P} ", " (j + 1) ", 1)   # not the bare predecessor
        if bad == "litpat": pz[oc] = "3"
        cl = [f"  | {', '.join(pz)} => {z}\n", f"  | {', '.join(ps)} => {rec}\n"]
        if s.p(.2): cl.reverse()
        if not bad and s.p(.3):   # the `match` form
            w = lambda t, X: re.sub(r"\b(z\d+)\b", lambda q: S[int(q[1][1:])], t); q = f"def {n} {' '.join(f'({S[i] if i != c else chr(110)} : {T[ts[i]]})' for i in range(k))} : {T[res]} :=\n  match n with\n  | 0 => {w(z, 0)}\n  | {P} + 1 => {rec}\n"
        else: q = f"def {n} : {' → '.join(T[t] for t in ts)} → {T[res]}\n{''.join(cl)}"
        s.lp.append((n, ts, c, res)); return q
    def prog(s):
        L = "".join(s.loop() for _ in range(s.r.choice([1, 1, 2]))); s.lpi = False; t = s.r.choice("UUNNX"); env = [("a", "U"), ("b", "U"), ("n", "N"), ("k", "N")]
        g = f"def g (a b : UInt64) (n k : Nat) : {T[t]} :=\n  {s.blk(t, env, s.r.choice([1, 2, 3]))}\n"; c = "g (rd x 0) (rd x 1 <<< 57) (sel (rd x 2)) (if rd x 3 < 9 then len' x else 1)"
        call = [" ".join([n] + [{"U": "(rd x 1)", "N": "(sel (rd x 0))", "X": "(sel (rd x 1), rd x 2)"}[u] if i != q else s.r.choice(["3", "5"]) for i, u in enumerate(ts)]) for n, ts, q, _ in s.lp]
        tot = " + ".join([{"U": f"({c})", "N": f"nout ({c})", "X": f"xout ({c})"}[t]] + [{"U": f"({e}) * 7", "N": f"nout ({e})", "X": f"xout ({e})"}[l[3]] for e, l in zip(call, s.lp)])
        return L + g, HELP + L + g + MAIN % tot, s.kind
INS = [[0, 0, 0, 0], [1, 2, 3, 4], [3, 1, 63, 1], [60, 255, 7, 200], [200, 5, 0, 255], [9, 64, 100, 2, 1, 1, 1]]
def job(z):
    check, D, seed, k = z; P = [G(random.Random(f"{seed}/{i}")).prog() for i in range(k, k + B)]; F = f"{D}/{k}"
    open(F + ".ins", "w").write("\n".join(" ".join(map(str, i)) for i in INS) + "\n")
    for i, (_, t, _) in enumerate(P): open(f"{F}.{i}.lean", "w").write(t)
    open(F + ".list", "w").write("".join(f"{F}.{i}.lean\n" for i in range(len(P))))
    R = [l.split(" ", 1)[1].replace(" CODE DIFFERS", " DIFF" if os.environ.get("CODE") else "") for l in subprocess.run([check, F + ".list", F + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(R) == len(P)
    s = PRE; rng = []
    for i, (g, t, _) in enumerate(P):
        a = s.count("\n") + 1; s += f"namespace P{i}\n{t}" + "".join(f"#eval IO.println (\"@{i} {j} \" ++ \" \".intercalate ((m {x}).map fun b => toString b.toNat))\n" for j, x in enumerate(INS)) + f"end P{i}\n"; rng.append((a, s.count("\n")))
    open(F + ".all.lean", "w").write(s); o = subprocess.run([LEAN, "-DmaxErrors=1000000", F + ".all.lean"], capture_output=True, text=True, timeout=900); o = o.stdout + o.stderr; assert "PANIC" not in o, F
    err = {int(x) for x in re.findall(r"all\.lean:(\d+):\d+: error", o)}; val = {(int(a), int(b)): c for a, b, c in re.findall(r"(?m)^@(\d+) (\d+) ([\d ]+)$", o)}; res = []; bad = []
    for i, (g, t, kind) in enumerate(P):
        rej = any(rng[i][0] <= e <= rng[i][1] for e in err); r = R[i]; res.append((r.split(" ")[0], rej, kind))
        if not rej: assert all((i, j) in val for j in range(len(INS))), (F, i, o[:500])
        if "DIFF" in r: bad.append(("CODE DIFFERS FROM THE RULE", g, r[:40]))
        if r.startswith("emit"): bad.append(("THE TERM WRITER REFUSES WHAT THE PARSER ACCEPTS", g, kind))   # proved impossible (EmitSome): the two disagree on a type
        if r.startswith("ok"):
            if rej: bad.append(("LEAN REJECTS", g, re.findall(rf"all\.lean:(?:{'|'.join(str(e) for e in err if rng[i][0] <= e <= rng[i][1])}):\d+: error:? ?(.*)", o)[:1]))
            else:
                v = r.split(" = ", 1)[1].split(";"); d = [(INS[j], v[j], val[i, j]) for j in range(len(INS)) if v[j] != val[i, j]]
                if d: bad.append(("WRONG VALUE", g, d[:1]))
        elif not rej and os.environ.get("NARROW"): bad.append(("NARROW " + r, g, kind))
    return res, bad
if __name__ == "__main__":
    check, D, seed, n = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3], int(sys.argv[4]); os.makedirs(D, exist_ok=True)
    with Pool(int(os.environ.get("JOBS", "4"))) as p: out = p.map(job, [(check, D, seed, k) for k in range(0, n, B)], chunksize=1)
    res = [x for o, _ in out for x in o]; bad = [x for _, b in out for x in b]; c = lambda f: sum(map(f, res)); ok = c(lambda r: r[0] == "ok"); K = collections.Counter(r[2] for r in res if r[1])
    print(f"{len(res)} programs; Lean accepts {c(lambda r: not r[1])}; the rules accept {ok}, refuse valid ones: {dict(collections.Counter(r[0] for r in res if r[0] != 'ok' and not r[1]))}; Lean refuses, by planted mistake: {dict(K)}; "
          f"wrong accepts {sum(b[0] == 'LEAN REJECTS' for b in bad)}, wrong values {sum(b[0] == 'WRONG VALUE' for b in bad)}, parser and term writer disagree {sum('WRITER' in b[0] for b in bad)}")
    for b in sorted(bad, key=lambda b: len(b[1]))[:int(os.environ.get("SHOW", "6"))]: print(b[0], b[2]); print(b[1])
    assert ok * 4 >= len(res) or os.environ.get("NARROW"), "too few accepted"; sys.exit(bool(bad))
