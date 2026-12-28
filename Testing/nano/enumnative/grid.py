#!/usr/bin/env python3
"""grid.py CHECK DIR : matches on an enum in every combination of value x place x later use, against Lean.  CHECK: numrule/check.lean built on this tree (nano's front end as rules).
nano accepts => Lean accepts, with the same results on 4 inputs.  Exit 1 otherwise.  EVERY=n: every n-th program."""
import collections, os, sys
import both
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
V, P, U = ({n: t[0] for n, t in d.items()} for d in (V, P, U))
IT = [(k, n, p, u) for k in range(2) for n in V for p in P for u in U]
HL = ["inductive C where | red | green | blue\n", "def I (a : UInt64) : UInt64 := a\n", "def h (a : UInt64) : UInt64 := a * 3 + 1\n", "def F (y : UInt64) : C := if y % 3 == 0 then .red else if y % 3 == 1 then .green else .blue\n", "def N (c : C) : C := match c with | .red => .green | .green => .blue | .blue => .red\n", "def hc (c : C) : UInt64 := match c with | .red => 5 | .green => 6 | .blue => 8\n"]
def text(i):
    k, n, p, u = IT[i]; val = V[n]
    return (f"def R (k a b : UInt64) (c : C) : C := {val}\n" if p == "result" else "") + f"def g (a b : UInt64) (c : C) : UInt64 := {K[k]}{P[p].replace('{v}', val).replace('{u}', U[u])}\n"
if __name__ == "__main__":
    CH, D = map(os.path.abspath, sys.argv[1:3]); E = int(os.environ.get("EVERY", 1)); I = list(range(0, len(IT), E))
    R = both.run(CH, D, ["".join(HL) + text(i) + "def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (F (rd x 0 + rd x 1)))\n" for i in I])
    W, X = both.report(I and [text(i) for i in I], R)
    for S in (W, X):
        for n in range(4):
            if S: print("  by", ("k", "value", "place", "use")[n], dict(collections.Counter(IT[I[i]][n] for i in S).most_common(14)))
    n = collections.Counter(IT[I[i]][2] for i, (l, v) in enumerate(R) if v.startswith("ok")); print("  accepted by place", dict(n), "; no accepted program:", sorted(set(P) - set(n))); sys.exit(1 if W or X else 0)
