#!/usr/bin/env python3
"""pairs.py CHECK DIR : is the planned rewriting of enums safe?  (Testing/notes/ENUM_DESIGN.md)  As boolnative/grid.py: every program is written as the user writes it and as the parser
would get it (a constructor is its number in `I ( )`, a match a chain of tests).  If the front end (numrule/check.lean, built as CHECK) accepts the second text, Lean must accept the
FIRST one and both must compute the same on 4 inputs.  Exit 1 otherwise.  NORULES=1: without RULES, which must find wrong accepts."""
import collections, os, re, subprocess, sys
from multiprocessing import Pool
c = lambda i: f"(I ({i}))"
V = {  # a value of type C: (Lean, nano)
 "c": ("c", "c"), "F a": ("F a", "F a"), "F k": ("F k", "F k"), "F(b+1)": ("F (b + 1)", "F (b + 1)"), "F(k+1)": ("F (k + 1)", "F (k + 1)"), "C.green": ("C.green", c(1)), ".green": (".green", c(1)), "N .red": ("N .red", f"N {c(0)}"), "N c": ("N c", "N c"),
 "if C.": ("(if a < b then C.red else C.blue)", f"(if a < b then {c(0)} else {c(2)})"), "if .": ("(if a < b then .red else .blue)", f"(if a < b then {c(0)} else {c(2)})"), "if .C": ("(if a < b then .red else C.blue)", f"(if a < b then {c(0)} else {c(2)})"),
 "if C.k": ("(if k < 5 then C.red else c)", f"(if k < 5 then {c(0)} else c)"), "if .c": ("(if k < 5 then .red else c)", f"(if k < 5 then {c(0)} else c)"), "ifcall": ("(if a < 3 then F k else F (b + 1))", "(if a < 3 then F k else F (b + 1))")}
def mt(s, *arms):
    """a match in both languages; arms: (constructors or None for `_`, value), the last one needs no test"""
    le = " ".join("| " + (" | ".join(p) if p else "_") + " => " + a[0] for p, a in arms)
    no = arms[-1][1][1]
    for p, a in reversed(arms[:-1]):
        for q in reversed(p): no = f"if {['red', 'green', 'blue'].index(q.split('.')[-1])} == z then {a[1]} else {no}"
    return f"match {s[0]} with {le}", f"(let z := {s[1]}; {no})"
x = lambda a: (a, a)
v = ("{v}", "{v}"); d = ("d", "d")
def two(l, n): return (l, n)
def let(n, ty, val, dep="d"): return tuple(f"let {n}{(' : ' + t) if t else ''} := {w}; {{u}}" for t, w in zip(ty, val))
CT, UT, WT = ("C", "UInt64"), ("", ""), ("UInt64", "UInt64")
P = {"typed": let("d", CT, v), "untyped": let("d", UT, v), "result": let("d", UT, x("R k a b c")), "arg": let("d", UT, x("N ({v})")), "chain": two("let e : C := {v}; let d := e; {u}", "let e : UInt64 := {v}; let d := e; {u}"),
 "matchtyped": let("d", CT, ("match b with | 1 => {v} | _ => c",) * 2), "matchnum": let("d", CT, ("match b + 1 with | 1 => {v} | _ => c",) * 2), "matchuntyped": let("d", UT, ("(match b with | 1 => {v} | _ => c)",) * 2), "iftyped": let("d", CT, ("if a < b then {v} else c",) * 2)}
A3 = lambda a, b, e: [(["C.red"], a), ([".green"], b), ([".blue"], e)]
for n, t, arms in (("m typed C", CT, A3(x("c"), ("C.red", c(0)), x("F a"))), ("m untyped C", UT, A3(x("c"), ("C.red", c(0)), x("F a"))), ("m untyped .", UT, A3(x("c"), (".red", c(0)), x("F a")))):
    m = mt(v, *arms); P[n] = let("d", t, m if t == CT else tuple(f"({y})" for y in m))
for n, arms in (("m num", A3(x("b"), x("a"), x("3"))), ("m numk", A3(x("k"), x("a"), x("b"))), ("m 3-5", A3(x("3 - 5"), x("a"), x("b"))), ("m _", [(["C.red", ".green"], x("b")), (None, x("a"))])):
    m = mt(v, *arms); P[n] = tuple(f"let w : UInt64 := {y}; let d := c; if 1 < w then 9 else {{u}}" for y in m); P[n + " untyped"] = tuple(f"let w := ({y}); let d := c; if w < 1 then 9 else {{u}}" for y in m)
U = {n: mt(d, *arms) for n, arms in (("3", A3(x("a"), x("b"), x("7"))), ("3k", A3(x("k"), x("a"), x("b"))), ("k+a", A3(x("k + a"), x("k"), x("b"))), ("_", [([".blue"], x("a")), (None, x("k"))]), ("or", [([".red", "C.blue"], x("a")), ([".green"], x("3 - 5"))]), ("nested", A3(x("a"), tuple(f"({y})" for y in mt(("F b", "F b"), *A3(x("1"), x("2"), x("3")))), x("k"))))}
U.update({"op": tuple(f"h ({y}) + k" for y in U["3"]), "arg": x("hc d"), "arg k": x("hc d + k"), "N": tuple(y for y in mt(("N d", "N d"), *A3(x("a"), x("b"), x("k")))), "ret": x("k - 5"), "ifk": x("if k - 5 < 1 then hc d else 7")})
K = ("let k := 3; ", "let k : UInt64 := 3; ")
DOT = {".green", "if .", "if .C", "if .c"}   # RULE 1: `.red` only where the type is known from outside
SCR = {"c", "F a", "F k", "F(b+1)", "F(k+1)", "N .red", "N c", "C.green"}   # RULE 2: the scrutinee of a match is a name or a call
NORULES = os.environ.get("NORULES") == "1"
def refused(n, p):
    if NORULES: return False
    return p.startswith("m ") and n not in SCR or n in DOT and p in ("untyped", "matchuntyped") or p == "m untyped ."
IT = [(k, n, p, u) for k in range(2) for n in V for p in P for u in U if not refused(n, p)]
HL = ["inductive C where | red | green | blue\n", "def I (a : UInt64) : UInt64 := a\n", "def h (a : UInt64) : UInt64 := a * 3 + 1\n", "def F (y : UInt64) : C := if y % 3 == 0 then .red else if y % 3 == 1 then .green else .blue\n", "def N (c : C) : C := match c with | .red => .green | .green => .blue | .blue => .red\n", "def hc (c : C) : UInt64 := match c with | .red => 5 | .green => 6 | .blue => 8\n"]
HN = "".join(HL[1:3]) + f"def F (y : UInt64) : UInt64 := if y % 3 == 0 then {c(0)} else if y % 3 == 1 then {c(1)} else {c(2)}\ndef N (c : UInt64) : UInt64 := let z := c; if 0 == z then {c(1)} else if 1 == z then {c(2)} else {c(0)}\ndef hc (c : UInt64) : UInt64 := let z := c; if 0 == z then 5 else if 1 == z then 6 else 8\n"
def text(i, w, s):
    k, n, p, u = IT[i]; ty = ("C", "UInt64")[w]; val = V[n][w]
    return (f"def R{s} (k a b : UInt64) (c : {ty}) : {ty} := {val}\n" if p == "result" else "") + f"def g{s} (a b : UInt64) (c : {ty}) : UInt64 := {K[k]}{P[p][w].replace('{v}', val).replace('{u}', U[u][w])}\n".replace("R k", f"R{s} k")
IN = [(0, 0), (1, 200), (3, 1), (8, 5)]; B = 300
def job(z):
    CH, D, k0 = z; I = range(k0, min(k0 + B, len(IT))); f = f"{D}/{k0}"; H = "".join(HL)
    def lean(name, body): open(name, "w").write(body); r = subprocess.run(["lean", "-DmaxErrors=1000000", "-Dlinter.all=false", name], capture_output=True, text=True); assert r.returncode in (0, 1), r.stderr; return r.stdout
    own = [i for i in I for _ in range(text(i, 0, i).count("\n"))]; er = [int(x) for x in re.findall(r"\.lean:(\d+):\d+: error", lean(f + ".lean", H + "".join(text(i, 0, i) for i in I)))]; assert all(e > len(HL) for e in er), "the header is wrong"
    bad = {own[e - len(HL) - 1] for e in er}
    for i in I: open(f"{D}/p{i}", "w").write(HN + text(i, 1, "") + "def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (F (rd x 0 + rd x 1)))\n")
    open(f + ".list", "w").write("".join(f"{D}/p{i}\n" for i in I)); open(f + ".ins", "w").write("".join(f"{a} {b}\n" for a, b in IN))
    o = subprocess.run([CH, f + ".list", f + ".ins"], capture_output=True, text=True, check=True).stdout; assert "DIFFERS" not in o; r = [l.split(" ", 1)[1].strip() for l in o.splitlines()]; assert len(r) == len(I)
    ok = [i for i in I if i not in bad]; out = lean(f + "v.lean", H + "".join(text(i, 0, i) for i in ok) + "".join(f'#eval IO.println s!"V {i} ' + ";".join(f"{{(g{i} {a} {b} (F ({a} + {b}))).toUInt8}}" for a, b in IN) + '"\n' for i in ok))
    L = {int(a): b for a, b in re.findall(r"^V (\d+) (.*)$", out, re.M)}; assert set(L) == set(ok), out[:500]
    return [(i, L.get(i), x) for i, x in zip(I, r)]
if __name__ == "__main__":
    CH, D = map(os.path.abspath, sys.argv[1:3]); os.makedirs(D, exist_ok=True)
    with Pool(4) as pool: R = [x for l in pool.map(job, [(CH, D, k) for k in range(0, len(IT), B)], chunksize=1) for x in l]
    acc = [(i, l, x[5:]) for i, l, x in R if x.startswith("ok")]; W = [i for i, l, _ in acc if l is None]; X = [i for i, l, x in acc if l is not None and l != x]
    print(f"{len(R)} programs; Lean accepts {sum(l is not None for _, l, _ in R)}; nano would accept {len(acc)}; wrong accepts {len(W)}; wrong values {len(X)}; valid ones refused {dict(collections.Counter(x for _, l, x in R if l is not None and not x.startswith('ok')))}")
    for S in (W, X):
        for n in range(4):
            if S: print("  by", ("k", "value", "place", "use")[n], dict(collections.Counter(IT[i][n] for i in S).most_common(14)))
        for i in S[:4]: print(IT[i], "\n   ", text(i, 0, "").strip().replace("\n", " ⏎ "), "\n   ", text(i, 1, "").strip().replace("\n", " ⏎ "), [(l, x) for j, l, x in acc if j == i])
    n = collections.Counter(IT[i][2] for i, _, _ in acc); print("  accepted by place", dict(n), "; no accepted program:", sorted(set(P) - set(n))); sys.exit(1 if W or X else 0)
