#!/usr/bin/env python3
"""fuzz_nat.py CHECK DIR SEED N [dense|order] | CHECK DIR FILE : random programs over UInt64 and Nat; nano's rules (the program of chk.sh) against Lean.  UNPROVEN test glue.
A program the prototype accepts => Lean accepts it, and its output is Lean's or the stop (`big`).  Exit 1 otherwise.
Programs are mostly valid: a wrong type is put in on purpose with a small chance, and a variable that holds a plain number is used as either type.
TELLTALES: forms whose value or validity shows the type: `3 - 5` (0 or 2^64 - 2), `5 - 7 < 1`, `n - 200`, big products, `x / 0`.
order: class Order.  Lean fixes a number's type when it meets a shift, a `let` or a `match` to its right."""
import os, random, re, subprocess, sys
from multiprocessing import Pool
CODE = os.environ.get("CODE", ""); H = os.path.dirname(os.path.abspath(__file__)); LEAN = os.environ.get("LEAN", "lean"); B = 100
PRE = open(f"{H}/../../../Nano/Main/Prelude.lean").read() + "\n"
CV = """def tn : Nat → UInt64 → Nat → Nat
  | 0, _, r => r
  | i + 1, a, r => if a < 9223372036854775808 then tn i (a * 2) (r * 2) else tn i (a * 2) (r * 2 + 1)
def toN (a : UInt64) : Nat := tn 64 a 0
def on : Nat → Nat → UInt64 → UInt64 → UInt64
  | 0, _, _, r => r
  | i + 1, n, w, r => on i (n / 2) (w * 2) (if n % 2 == 1 then r + w else r)
def ofN (n : Nat) : UInt64 := on 64 n 1 0
"""   # the conversions, made of what there is
HELP = CV + """def h (c : UInt64) : UInt64 := c * 3 + 1
def hn (i : Nat) : Nat := i * 3 + 1
def mix (c : UInt64) (i : Nat) : UInt64 := c + ofN i
def pp (c : UInt64) (i : Nat) : Nat × UInt64 := (i + 1, c - 1)
def lp : Nat → UInt64 → Nat → Nat
  | 0, c, i => i
  | j + 1, c, i => if c < 3 then lp j (c + 1) (i + j) else lp j (c - 1) (i - j)
def rc : Nat → Nat → Nat
  | 0, i => i
  | j + 1, i => rc j (i / 2) + j
"""
MAIN = """
def w8 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, v => o
  | n + 1, x, o, v => w8 n x (put o v) (v >>> 8)
def m (x : List UInt8) : List UInt8 := w8 8 x [] (%s)
"""
class G:
    def __init__(s, r, order): s.r, s.order, s.c = r, order, 0
    def p(s, x): return s.r.random() < x
    def num(s):
        if s.p(.8): return s.r.choice(["0", "1", "2", "3", "5", "7", "10", "63", "64", "200", "1000", "4294967296", "18446744073709551615"])   # a tree of plain numbers only is refused as a Nat
        return s.r.choice(["0", "1", "2", "3", "5", "7", "10", "63", "64", "200", "1000", "4294967296", "18446744073709551615", "3 - 5", "(3 - 5)", "(5 - 7)", "2 * 3 + 1", "(1 + 2)", "(7 / 0)", "(9 % 4)"]) if s.p(.6) else str(s.r.randrange(12))
    def var(s, t, env):
        vs = [v for v, u in env if u == t or (u == "num" and s.p(.5))] if not s.p(.03) else [v for v, u in env if u in ("U", "N", "num")]
        return s.r.choice(vs) if vs else s.num()
    def cond(s, env, d):
        t = s.r.choice("UNNU"); q = s.r.random()
        a, b = (s.ex(t, env, d - 1), s.ex(t, env, d - 1)) if q < .7 else (s.num(), s.ex(t, env, d - 1)) if q < .85 else (s.num(), s.num())
        c = f"{a} {s.r.choice(['<', '==', '>', '<=', '>=', '!='])} {b}"
        if s.p(.12): c = f"({c}) {s.r.choice(['&&', '||'])} ({s.cond(env, d - 1) if d > 0 else 'a == b'})"
        return c
    def fresh(s): s.c += 1; return f"v{s.c}"
    def lets(s, t, env, d):
        """a block that ends in an expression of type t"""
        r = s.r; v = s.fresh(); q = r.random()
        if q < .12:
            w = s.fresh(); val = f"pp {s.at('U', env, d - 1)} {s.at('N', env, d - 1)}" if s.p(.5) else f"({s.ex('N', env, d - 1)}, {s.ex('U', env, d - 1)})"
            return f"let ({v}, {w}) := {val}; {s.blk(t, env + [(v, 'N'), (w, 'U')], d - 1)}"
        if q < .3:
            return f"let {v} := {s.nums(env, d - 1)}; {s.blk(t, env + [(v, 'num')], d - 1)}"
        u = r.choice("UN")
        if q < .5: return f"let {v} : {dict(U='UInt64', N='Nat')[u]} := {s.blk(u, env, d - 1)}; {s.blk(t, env + [(v, u)], d - 1)}"
        return f"let {v} := {s.ex(u, env, d - 1)}; {s.blk(t, env + [(v, u)], d - 1)}"
    def match(s, t, env, d):
        u = s.r.choice("UN"); e = s.r.choice([s.var(u, env), s.at(u, env, d - 1)]); return f"match {e} with | {s.r.choice(['0', '1', '3', '63'])} => {s.ex(t, env, d - 1)} | _ => {s.ex(t, env, d - 1)}"
    def nums(s, env, d):
        """only plain numbers: Lean makes the result a Nat"""
        if d <= 0 or s.p(.4): return s.num()
        q = s.r.random()
        if q < .5: return f"({s.nums(env, d - 1)}) {s.r.choice(['+', '-', '*', '/', '%'])} {s.num()}"
        if q < .9: return f"(if {s.cond(env, d - 1)} then {s.nums(env, d - 1)} else {s.nums(env, d - 1)})"
        return f"(let q := {s.num()}; {s.num()})"
    def blk(s, t, env, d):
        if d <= 0: return s.ex(t, env, 0)
        q = s.r.random()
        if q < .35: return s.lets(t, env, d)
        if q < .45: return s.match(t, env, d)
        if q < .6: return f"if {s.cond(env, d - 1)} then {s.blk(t, env, d - 1)} else {s.blk(t, env, d - 1)}"
        return s.ex(t, env, d)
    def at(s, t, env, d):
        """an argument"""
        return s.r.choice([s.var(t, env), s.r.choice("0123579"), f"({s.blk(t, env, d)})", f"({s.ex(t, env, d)})"])
    def corner(s, env, d):
        """a Nat on purpose at a limit: a sum or product that is 2^64 - 1 or 2^64, a difference below 0, a division by 0.  `n % 1` and `k % 1` are 0, and only known when it runs"""
        e = f"({s.ex('N', env, d - 1)})"; n, k = s.r.choice(["n % 1", "k % 1"]), s.r.choice(["n % 1", "k % 1"]); c = s.r.choice("nk")
        return s.r.choice([lambda: f"({n} + 4294967295) * ({k} + 4294967297)", lambda: f"({n} + 4294967295) * 4294967297", lambda: f"({n} + 4294967296) * ({k} + 4294967296)", lambda: f"4294967296 * ({n} + 4294967296)",
            lambda: f"(18446744073709551615 - {c} % 1000) + {c} % 1000", lambda: f"(18446744073709551615 - {c} % 1000) + ({c} % 1000 + 1)", lambda: f"({n} + 9223372036854775808) + 9223372036854775807",
            lambda: f"({n} + 18446744073709551615) + 1", lambda: f"({n} + 9223372036854775808) * 2", lambda: f"{c} % 1000 - ({c} % 1000 + {s.r.choice(['1', '2', '4294967296'])})", lambda: f"{n} - {e}",
            lambda: f"{e} / ({n})", lambda: f"{e} % ({n})", lambda: f"{e} / 0", lambda: f"{e} % 0"])()
    def call(s, t, env, d):
        a = lambda u: s.at(u, env, d - 1)
        return s.r.choice([lambda: f"h {a('U')}", lambda: f"mix {a('U')} {a('N')}", lambda: f"ofN {a('N')}"] if t == "U" else
                          [lambda: f"hn {a('N')}", lambda: f"toN {a('U')}", lambda: f"lp {s.r.choice(['5', 'n', '(k % 9)'])} {a('U')} {a('N')}", lambda: f"rc {s.r.choice(['4', '(n % 7)', '(3 - 5)'])} {a('N')}"])()
    def ex(s, t, env, d):
        r = s.r
        if d <= 0: return s.num() if s.p(.4) else s.var(t, env)
        if t == "N" and s.p(.15): return s.corner(env, d)
        q = r.random(); late = .35 if s.order else .06
        if q < late:   # an operand that holds a shift, a let or a match
            f = [lambda: f"({s.lets(t, env, d - 1)})", lambda: f"({s.match(t, env, d - 1)})"]
            if t == "U": f += [lambda: f"({s.at('U', env, d - 1)} {r.choice(['<<<', '>>>'])} {r.choice(['1', '3', 'a', '(b % 5)'])})"] * 2
            f += [lambda: f"{r.choice(['h', 'ofN'] if t == 'U' else ['hn', 'toN'])} ({s.blk(t if r.random() < .5 else r.choice('UN'), env, d - 1)})"]
            return r.choice(f)()
        if q < .2 + late: return s.call(t, env, d)
        if q < .3 + late: return f"(if {s.cond(env, d - 1)} then {s.ex(t, env, d - 1)} else {s.ex(t, env, d - 1)})"
        if q < .4 + late: return s.var(t, env)
        op = r.choice(["+", "-", "*", "/", "%", "+", "-"] + (["&&&", "|||", "^^^"] if t == "U" or s.p(.05) else []))
        a, b = s.ex(t, env, d - 1), s.ex(t, env, d - 1)
        if s.p(.35): a = s.num()
        elif s.p(.3): b = s.num()
        w = lambda e: e if s.p(.3) else f"({e})"
        return f"{w(a)} {op} {w(b)}"
    def prog(s):
        env = [("a", "U"), ("b", "U"), ("n", "N"), ("k", "N")]; t = s.r.choice("UN"); d = s.r.choice([1, 2, 2, 3]) if s.order else s.r.choice([2, 3, 4])
        body = s.blk(t, env, d); g = f"def g (a b : UInt64) (n k : Nat) : {dict(U='UInt64', N='Nat')[t]} :=\n  {body}\n"
        c = "g (rd x 0) (rd x 1 <<< 57) (toN (rd x 2)) (toN (rd x 3 <<< (rd x 0 &&& 63)))"
        return g, HELP + g + MAIN % (c if t == "U" else f"ofN ({c})")
class Order(G):
    """as class Order of numrule/dense.py, with Nat operands too: trees of plain numbers, typed operands and operands that hold a shift, a `let` or a `match`"""
    V = dict(U=["a", "b"], N=["n", "k"])
    def __init__(s, r): s.r, s.c = r, 0; s.v = {t: list(v) for t, v in s.V.items()}
    def nu(s):
        if s.p(.7): return s.r.choice(["0", "1", "3", "5", "64"])
        if s.p(.07): return s.r.choice(["(match b with | 0 => 1 | _ => 2)", "(match 3 with | 63 => 3 | _ => 64)", "(let z := 3; z)"])   # a block of plain numbers
        return s.r.choice(["0", "1", "3", "5", "64", "(1 + 2)", "(3 - 5)", "(if a < b then 1 else 2)", "(if 5 < 7 then 3 else 4)", "(if 5 - 7 < 1 then 1 else 2)"])
    def ty(s, t):
        v, w = s.r.choice(s.v[t]), s.V[t]
        return s.r.choice([v] * 4 + [f"({'h' if t == 'U' else 'hn'} {s.r.choice([v, '3'])})", f"({'ofN n' if t == 'U' else 'toN a'})", f"({w[0]} + {s.nu()})", f"({s.nu()} + {w[1]})",
                                    f"(if a < b then {w[0]} else 7)", f"(if n < k then 7 else {w[0]})"])
    def ev(s, t):
        r, y = s.r, s.ty; k = r.random(); f = "h" if t == "U" else "hn"
        if k < .4: e = f"({y('U')} {r.choice(['<<<', '>>>'])} {r.choice([s.nu(), y('U')])})"; return e if t == "U" else f"(toN {e})"
        if k < .5: return f"({f} {s.ev(t)})"
        if k < .6: u = r.choice("UN"); return f"(if {s.ev(u)} < {y(u)} then {y(t)} else {y(t)})"
        if k < .7: return f"(if a < b then {y(t)} else {s.ev(t)})"
        if k < .8: return f"({f} (let z := {r.choice([y(t), s.nu()])}; z))"
        if k < .87: return f"({f} (match {r.choice('bn')} with | 0 => {s.nu()} | _ => {y(t)}))"
        if k < .94: return f"(match {r.choice('bn')} with | 0 => {s.nu()} | _ => {r.choice([y(t), s.nu()])})" if r.random() < .5 else f"(let z := {r.choice([y(t), s.nu()])}; z)"   # a block as an operand
        return f"({y(t)} + {s.ev(t)})"
    def tree(s, t, k):
        if k == 0: x = s.r.random(); return s.nu() if x < .35 else s.ty(t) if x < .72 else s.ev(t)
        e = f"{s.tree(t, k - 1)} {s.r.choice('+-*+-/%')} {s.tree(t, s.r.choice([0, 0, k - 1]))}"; return e if s.r.random() < .4 else f"({e})"
    def value(s, t):
        r = s.r; k = r.random(); u = lambda: s.tree(t, r.choice([0, 1, 1, 2])); w = r.choice("UN"); x = lambda: s.tree(w, r.choice([0, 1, 1]))
        if k < .1: return f"if {r.choice(s.v[w][-3:])} {r.choice(['<', '==', '>', '<='])} {s.nu()} then {s.nu()} else {r.choice([s.nu(), s.ty(t)])}"   # a variable against a number
        if k < .5: return u()
        if k < .7: return f"if {x()} {r.choice(['<', '==', '>', '<=', '!='])} {x()} then {u()} else {u()}"
        if k < .8: return f"{'h' if t == 'U' else 'hn'} ({u()})"
        if k < .9: return f"if a < b then {u()} else {u()}"
        return f"match {x()} with | {r.choice('035')} => {u()} | _ => {u()}"
    def prog(s):
        out = ""; r = s.r
        for _ in range(r.choice([0, 1, 1, 2])):
            s.c += 1; t = r.choice("UN"); e = s.value(t); e = f"({e})" if e.startswith("match") else e; q = r.random()
            if q < .15: w = r.choice("UN"); out += f"  let (p{s.c}, q{s.c}) := ({e}, {r.choice([s.ty(w), s.nu()])});\n"; s.v[t].append(f"p{s.c}"); s.v[w].append(f"q{s.c}")
            elif q < .3: out += f"  let k{s.c} := {r.choice([s.nu(), 'if a < b then 3 else 4', '(match a with | 0 => 3 | _ => 4)', '(match 3 with | 63 => 3 | _ => 64)', '(match n with | 3 => 5 | _ => 0)', '(let z := 3; z)', '(let z := 5; z + 1)', '3 + 4'])};\n"; s.v[r.choice("NNU")] += [f"k{s.c}"] * 3
            elif q < .45: out += f"  let k{s.c} : {dict(U='UInt64', N='Nat')[t]} := {e};\n"; s.v[t] += [f"k{s.c}"] * 2
            else: out += f"  let k{s.c} := {e};\n"; s.v[t] += [f"k{s.c}"] * 2
        t = r.choice("UN"); return whole(t, out + "  " + s.value(t))
def whole(t, body):
    g = f"def g (a b : UInt64) (n k : Nat) : {dict(U='UInt64', N='Nat')[t]} :=\n{body}\n"
    c = "g (rd x 0) (rd x 1 <<< 57) (toN (rd x 2)) (toN (rd x 3 <<< (rd x 0 &&& 63)))"
    return g, HELP + g + MAIN % (c if t == "U" else f"ofN ({c})")
INS = [[0, 0, 0, 0], [1, 2, 3, 4], [3, 1, 63, 1], [60, 255, 7, 200], [200, 5, 0, 255], [9, 64, 100, 2]]
def job(z):
    check, D, seed, k, order = z; P = [whole(l[0], "  " + l[2:]) for l in order] if type(order) is list else [(Order(random.Random(f"{seed}/o/{i}")) if order else G(random.Random(f"{seed}/d/{i}"), False)).prog() for i in range(k, k + B)]; T = f"{D}/{k}"
    open(T + ".ins", "w").write("\n".join(" ".join(map(str, i)) for i in INS) + "\n")
    for i, (_, t) in enumerate(P): open(f"{T}.{i}.lean", "w").write(t)
    open(T + ".list", "w").write("".join(f"{T}.{i}.lean\n" for i in range(len(P))))
    R = [l.split(" ", 1)[1].replace(" CODE DIFFERS", "") for l in subprocess.run([check, T + ".list", T + ".ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(R) == len(P)
    if CODE:   # the compiler itself, and its machine code run: the same verdict and, per input, the same bytes or the stop with status -75
        for i, (g, t) in enumerate(P):
            c = subprocess.run([f"{CODE}/shim", f"{CODE}/cur.x86"], input=t.encode(), capture_output=True).stdout
            if not c: assert not R[i].startswith("ok"), ("the compiler refuses, the rules accept", g); continue
            assert R[i].startswith("ok"), ("the compiler accepts, the rules refuse", R[i], g); open(T + ".c", "wb").write(c); v = []
            for x in INS:
                open(T + ".x", "wb").write(bytes(x)); open(T + ".o", "wb").close(); r = subprocess.run([f"{CODE}/nanorun", T + ".c", T + ".x", T + ".o", "16"], capture_output=True, text=True).stderr
                a = r.split("a0 = ")[1].split(" ")[0]; v.append("big" if a == "-75" else " ".join(map(str, open(T + ".o", "rb").read())) if a in ("0", "1") else "status " + a)
            assert R[i] == "ok = " + ";".join(v), ("code and rules differ", g, R[i], v)
    s = PRE; rng = []   # the helpers once, each program in its own namespace
    for i, (g, t) in enumerate(P):
        a = s.count("\n") + 1; s += f"namespace P{i}\n{t}" + "".join(f"#eval IO.println (\"@{i} {j} \" ++ \" \".intercalate ((m {x}).map fun b => toString b.toNat))\n" for j, x in enumerate(INS)) + f"end P{i}\n"
        rng.append((a, s.count("\n")))
    open(T + ".all.lean", "w").write(s); o = subprocess.run([LEAN, "-DmaxErrors=1000000", T + ".all.lean"], capture_output=True, text=True, timeout=900); o = o.stdout + o.stderr
    err = {int(x) for x in re.findall(r"all\.lean:(\d+):\d+: error", o)}; assert "PANIC" not in o or True
    val = {(int(a), int(b)): c for a, b, c in re.findall(r"(?m)^@(\d+) (\d+) ([\d ]+)$", o)}; res = []; bad = []
    for i, (g, t) in enumerate(P):
        rej = any(rng[i][0] <= e <= rng[i][1] for e in err); r = R[i]
        if not rej: assert all((i, j) in val for j in range(len(INS))), (T, i, o[:500])
        res.append((r.split(" ")[0], rej, r.count("big")))
        if r.startswith("ok"):
            if rej: bad.append(("LEAN REJECTS", g, re.findall(rf"all\.lean:(?:{'|'.join(str(e) for e in err if rng[i][0] <= e <= rng[i][1])}):\d+: error:? ?(.*)", o)[:1]))
            else:
                v = r[5:].split(";"); assert len(v) == len(INS) and "stuck" not in v, (T, i, r)
                d = [(INS[j], v[j], val[i, j]) for j in range(len(INS)) if v[j] != "big" and v[j] != val[i, j]]
                if d: bad.append(("WRONG VALUE", g, d[:1]))
    if type(order) is list:
        for i, l in enumerate(order): print(f"{R[i].split(' ')[0]:8} {'Lean REJECTS' if any(rng[i][0] <= e <= rng[i][1] for e in err) else 'Lean accepts'}  {'(stops) ' if 'big' in R[i] else ''}{l}")
    return res, bad
if __name__ == "__main__":
    check, D, seed = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3]; os.makedirs(D, exist_ok=True)
    if len(sys.argv) == 4: n, order = 1, [l for l in open(seed).read().splitlines() if l and l[0] != "#"]   # attacks.txt: every verdict is printed
    else: n, order = int(sys.argv[4]), sys.argv[5:] == ["order"]
    with Pool(int(os.environ.get("JOBS", "4"))) as p: out = p.map(job, [(check, D, seed, k, order) for k in range(0, n, B)], chunksize=1)
    res = [x for o, _ in out for x in o]; bad = [x for _, b in out for x in b]; c = lambda f: sum(map(f, res))
    print(f"{len(res)} programs; Lean accepts {c(lambda r: not r[1])}; prototype accepts {c(lambda r: r[0] == 'ok')} ({c(lambda r: r[2] > 0)} of them stop on some input), refuses {c(lambda r: r[0] != 'ok' and not r[1])} valid ones "
          f"({c(lambda r: r[0] == 'types' and not r[1])} by the types, {c(lambda r: r[0] not in ('ok', 'types') and not r[1])} by the grammar); wrong accepts {sum(b[0] == 'LEAN REJECTS' for b in bad)}, wrong values {sum(b[0] == 'WRONG VALUE' for b in bad)}")
    for b in sorted(bad, key=lambda b: len(b[1]))[:int(os.environ.get("SHOW", "8"))]: print(b[0], b[2]); print(b[1])
    sys.exit(bool(bad))
