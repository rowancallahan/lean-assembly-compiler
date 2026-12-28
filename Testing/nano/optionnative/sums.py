#!/usr/bin/env python3
"""sums.py CHECK DIR [EVERY] : the same test as grid.py for a user's own type with fields, `inductive Shape | circle (r : UInt64) | rect (w h : UInt64) | dot` (OPTION_DESIGN.md, "one mechanism").
The pairs: the constructor's number, then every field of every constructor, 0 where the constructor has none.  SHARE=1: constructors share the words (two words are enough).  POISON as in grid.py: the unused words are 99."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import grid as G
SH = os.environ.get("SHARE") == "1"; Z = "I (@Z)"; i = lambda e: f"I ({e})"
if SH: T2 = "UInt64 × (UInt64 × UInt64)"; C = {"circle": lambda r: f"({i(0)}, ({i(r)}, {Z}))", "rect": lambda w, h: f"({i(1)}, ({i(w)}, {i(h)}))", "dot": lambda: f"({i(2)}, ({Z}, {Z}))"}; F = {"r": "p", "w": "p", "h": "q"}
else: T2 = "UInt64 × (UInt64 × (UInt64 × UInt64))"; C = {"circle": lambda r: f"({i(0)}, ({i(r)}, ({Z}, {Z})))", "rect": lambda w, h: f"({i(1)}, ({Z}, ({i(w)}, {i(h)})))", "dot": lambda: f"({i(2)}, ({Z}, ({Z}, {Z})))"}; F = {"r": "r", "w": "w", "h": "h"}
SP = lambda v: f" let ({v}t, {v}1) := {v}; let ({v}p, {v}q) := {v}1;" if SH else f" let ({v}t, {v}1) := {v}; let ({v}r, {v}2) := {v}1; let ({v}w, {v}h) := {v}2;"
NM = lambda v: f"({v}t, ({v}p, {v}q))" if SH else f"({v}t, ({v}r, ({v}w, {v}h)))"
def mt(z, c, r, d, own=True):
    """a match with the arms circle, rect, dot; own: the scrutinee is `d`, already split"""
    v = "d" if own else "z"; f = lambda x: v + F[x]
    return (f"match {z[0]} with | .circle r => {c[0]} | .rect w h => {r[0]} | .dot => {d[0]}",
            ("" if own else f"let z := {z[1]};{SP('z')} ") + f"if 0 == {v}t then let r := {f('r')}; {c[1]} else if 1 == {v}t then let w := {f('w')}; let h := {f('h')}; {r[1]} else {d[1]}")
x = lambda a: (a, a); v = ("{v}", "{v}"); d = ("d", NM("d")); par = G.par
c1 = lambda e: C["circle"](e); r2 = lambda a, b: C["rect"](a, b); DOT = C["dot"]()
V = {"o": ("o", NM("o"), 1), "f a": ("f a", "f a", 1), "f (b+1)": ("f (b + 1)", "f (b + 1)", 1), "f (k+1)": ("f (k + 1)", "f (k + 1)", 1), ".dot": (".dot", DOT, 0), "S.dot": ("Shape.dot", DOT, 1), ".circle a": (".circle a", c1("a"), 0), "S.circle a": ("Shape.circle a", c1("a"), 1),
 "S.circle 3": ("Shape.circle 3", c1("3"), 1), "S.circle 3-5": ("Shape.circle (3 - 5)", c1("3 - 5"), 1), "S.rect": ("Shape.rect a 3", r2("a", "3"), 1), ".rect k": (".rect (k + a) b", r2("k + a", "b"), 0), "S.rect 3": ("Shape.rect (3 <<< a) (h (b + 1))", r2("3 <<< a", "h (b + 1)"), 1),
 "S.rect if": ("Shape.rect (if a < b then 3 else a) 7", r2("if a < b then 3 else a", "7"), 1), "if S": ("(if a < b then Shape.circle a else Shape.dot)", f"(if a < b then {c1('a')} else {DOT})", 1), "if .": ("(if a < b then .rect 1 a else .dot)", f"(if a < b then {r2('1', 'a')} else {DOT})", 0), "if o": ("(if k < 5 then o else Shape.rect b b)", f"(if k < 5 then {NM('o')} else {r2('b', 'b')})", 1)}
if G.PLANT == "swap": F0 = F; F = dict(F, w=F["h"], h=F["w"])
def let(ty, val, how): return (f"let d{' : Shape' if ty else ''} := {val[0]}; {{u}}", f"let d := {val[1]};{SP('d')} {{u}}", how)
P = {"typed": let(1, v, 1), "untyped": let(0, v, 0), "result": let(0, ("R k a b o", f"R k a b {NM('o')}"), 1), "arg": let(0, x("n1 ({v})"), 1), "loop": let(0, x("l1 4 ({v}) a"), 1), "chain": ("let e : Shape := {v}; let d := e; {u}", f"let e := {{v}}; let d := e;{SP('d')} {{u}}", 1),
 "if typed": let(1, x("if a < b then {v} else f b"), 1), "if untyped": let(0, x("if a < b then {v} else f b"), 0), "num typed": let(1, x("match b + 1 with | 1 => {v} | _ => f b"), 1), "num untyped": let(0, x("(match b with | 1 => {v} | _ => f b)"), 0),
 "m typed": let(1, mt(("f b", "f b"), v, (".circle (w + h)", c1("w + h")), (".dot", DOT), False), 1), "m untyped": let(0, par(mt(("f b", "f b"), v, x("f w"), x("f 2"), False)), 0),
 "scrut": ("let e : UInt64 := match {v} with | .circle r => r | .rect w h => w + h | .dot => 3; let d := f a; if 1 < e then 9 else {u}", f"let e : UInt64 := {mt(('', '{v}'), x('r'), x('w + h'), x('3'), False)[1]}; let d := f a;{SP('d')} if 1 < e then 9 else {{u}}", 0)}
B = lambda *a: mt(d, *a)
U = {"x": B(x("r"), x("w + h"), x("7")), "k": B(x("r + k"), x("w"), x("a")), "<": B(x("if r < 1 then 5 else r"), x("if 1 < w then h else 2"), x("1")), "64+": B(x("(match 64 + r with | 67 => 1 | _ => r)"), x("w >>> 1"), x("3 - 5")), "arg": ("hc d + 1", f"hc {NM('d')} + 1"), "arg k": ("hc d + k", f"hc {NM('d')} + k"), "nested": B(par(mt(("f r", "f r"), x("r"), x("w * h"), x("1"), False)), x("w - h"), x("k")),
 "swap": ("match d with | .dot => 1 | .rect h w => h * 2 + w | .circle x => x", f"if 2 == dt then 1 else if 1 == dt then let h := d{F['w']}; let w := d{F['h']}; h * 2 + w else let x := d{F['r']}; x"), "_": ("match d with | .rect _ h => h | _ => 4", f"if 1 == dt then let h := d{F['h']}; h else 4"), "name r": ("match d with | .rect r r2 => r + r2 | .circle w => w | .dot => a", f"if 1 == dt then let r := d{F['w']}; let r2 := d{F['h']}; r + r2 else if 0 == dt then let w := d{F['r']}; w else a")}
D = [
 ("f (a : UInt64) : Shape := if a % 3 == 0 then .dot else if a % 3 == 1 then .circle (a - 1) else .rect a (a + 2)", f"f (a : UInt64) : {T2} := if a % 3 == 0 then {DOT} else if a % 3 == 1 then {c1('a - 1')} else {r2('a', 'a + 2')}"),
 ("n1 (d : Shape) : Shape := " + mt(d, (".rect r 1", r2("r", "1")), (".circle (w * h)", c1("w * h")), (".circle 5", c1("5")))[0], f"n1 (d : {T2}) : {T2} :={SP('d')} " + mt(d, (".rect r 1", r2("r", "1")), (".circle (w * h)", c1("w * h")), (".circle 5", c1("5")))[1]),
 ("hc (d : Shape) : UInt64 := " + B(x("r * 2"), x("w + 3 * h"), x("6"))[0], f"hc (d : {T2}) : UInt64 :={SP('d')} " + B(x("r * 2"), x("w + 3 * h"), x("6"))[1]),
 ("l1 : Nat → Shape → UInt64 → Shape\n  | 0, o, _ => o\n  | n + 1, d, a => " + mt(d, ("l1 n (.rect r a) a",) * 2, ("l1 n (.circle (w + h)) (a + 1)",) * 2, ("l1 n (f a) (a + 1)",) * 2)[0], f"l1 : Nat → {T2} → UInt64 → {T2}\n  | 0, o, _ => o\n  | n + 1, d, a =>{SP('d')} " + mt(d, x("l1 n " + r2("r", "a") + " a"), x("l1 n " + c1("w + h") + " (a + 1)"), x("l1 n (f a) (a + 1)"))[1])]
HL = "inductive Shape where\n  | circle (r : UInt64)\n  | rect (w h : UInt64)\n  | dot\ndef h (a : UInt64) : UInt64 := a * 3 + 1\n" + "".join("def " + y[0] + "\n" for y in D)
HN = "def I (a : UInt64) : UInt64 := a\ndef h (a : UInt64) : UInt64 := a * 3 + 1\n" + "".join("def " + y[1] + "\n" for y in D)
def text(n, w):
    k, a, p, u = G.IT[n]; val = V[a][w]; T = ("Shape", T2)[w]; o = ("", SP("o").strip() + " ")[w]
    return (f"def R (k a b : UInt64) (o : {T}) : {T} := {o}{val}\n" if p == "result" else "") + f"def g (a b : UInt64) (o : {T}) : UInt64 := {G.K[k]}{o}{P[p][w].replace('{v}', val).replace('{u}', U[u][w])}\n"
G.V, G.P, G.U, G.HL, G.HN, G.text = V, P, U, HL, HN, text; G.IT = [(k, n, p, u) for k in range(2) for n in V for p in P for u in U]
if __name__ == "__main__": G.main("sum/grid" + (" SHARED words" if SH else ""))
