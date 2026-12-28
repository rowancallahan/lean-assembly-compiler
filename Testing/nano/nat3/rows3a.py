#!/usr/bin/env python3
"""rows3a.py CHECK DIR : hand-made rows for parts 3a and 3b of NAT_STEP3.md; every row is run through nano's rules (CHECK: numrule/check.lean) and through Lean.  UNPROVEN test glue.
Each row: the verdict nano must give (`ok`, or the stage that refuses), then the text.  Exit 1 if the verdict is another, if nano accepts what Lean refuses, or if a value differs.
Condition a..d: the parent's conditions; `pred`: the `j` of `| j + 1` as a value (3b); `late`: a number whose type comes late; `field`: a Nat where a UInt64 is wanted."""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); LEAN = os.environ.get("LEAN", "lean"); PRE = open(f"{H}/../../../Nano/Main/Prelude.lean").read()
HEAD = """def sel (c : UInt64) : Nat := if c < 3 then 2 else if c < 100 then 5 else 9
def mix (c : UInt64) (i : Nat) : UInt64 := if i < 4 then c else c * 3
def hu (c : UInt64) : UInt64 := c + 1
structure P where
  a : UInt64
  b : UInt64
"""
TAIL = "\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (sel (rd x 1)) (sel (rd x 2)))\n"
R = []
def row(k, v, body, pre=""): R.append((k, v, HEAD + pre + "def g (a : UInt64) (n k : Nat) : UInt64 :=\n  " + body + TAIL))
def loop(k, v, text, call="f n k a"): row(k, v, call, text + "\n")
# late: `let q := <plain number>` has the type Nat
for v, b in [("ok", "let q := 3; if q < k then a else 1"), ("ok", "let q := if a < 5 then 3 else 4; if q < k then a else 1"), ("ok", "let q := if a < 5 then 3 else 4; mix a q"), ("ok", "let q := if a < 5 then 3 else k; mix a q"),
             ("ok", "let q := (if a < 5 then 3 else if n < k then 4 else 5); mix a q"), ("ok", "if 3 < k then a else 1"), ("ok", "if k > 3 then a else 1"), ("ok", "if 3 = k then a else 1"), ("ok", "if 3 < 5 then a else 1"),
             ("ok", "if (if a < 5 then 3 else 4) < k then a else 1"), ("ok", "if k < (if a < 5 then 3 else 4) then a else 1"), ("ok", "let q := sel 3; mix a q"), ("ok", "let q := hu 3; a + q"), ("ok", "let q := 3; mix a (sel a)"),
             ("parse", "let q := 3; a + q"), ("parse", "let q := 3; hu q"), ("parse", "let q := if a < 5 then 3 else 4; a + q"), ("parse", "let q := 3; if q < a then 1 else 2"), ("parse", "let q := hu 3; if q < k then 1 else 2"),
             ("parse", "let q := sel 3; hu q"), ("parse", "let q := if a < 5 then a else k; 1"), ("parse", "let q := if a < 5 then 3 else a; if q < k then 1 else 2"),
             ("num", "let q := match a with | 0 => 3 | _ => 4; if a < 3 then 1 else 2"), ("num", "let q := match a with | 0 => 3 | _ => 4; mix a q"), ("num", "let q := match a with | 0 => 3 | _ => k; mix a q"),
             ("ok", "match n with | 0 => 3 | 2 => a | _ => 7"), ("ok", "match n with | 5 => 3 | _ => a"), ("parse", "match n with | 0 => n | _ => a"),
             ("parse", "let (p, q) := (3, a); mix q p"), ("num", "let (p, q) := (3, a); q"), ("num", "let (p, q) := (3, a); q + p"), ("ok", "let (p, q) := (k, a); q"), ("desugar", "let q := (3 : UInt64); a + q"), ("ok", "let q : UInt64 := 3; a + q")]: row("late", v, b)
# ann (3d): `let q : Nat := …`
for v, b in [("ok", "let q : Nat := 3; if q < k then a else 1"), ("ok", "let q : Nat := k; mix a q"), ("ok", "let q : Nat := sel a; mix a q"), ("ok", "let q : Nat := if a < 5 then 3 else 4; mix a q"), ("ok", "let q : Nat := if a < 5 then k else 4; mix a q"), ("ok", "let q : Nat := (n); mix a q"), ("ok", "let q : Nat := 3; let r : Nat := q; mix a r"),
             ("ok", "let q : Nat := (let r : Nat := k; r); mix a q"), ("ok", "let q : Nat := let r : Nat := k; r; mix a q"), ("ok", "let q : Nat := match n with | 0 => k | 2 => n | _ => k; mix a q"), ("ok", "let k : Nat := n; mix a k"), ("ok", "let q : UInt64 := 3; let r : Nat := 3; mix q r"), ("ok", "let q : Nat := sel (let r : UInt64 := a; r + 1); mix a q"), ("ok", "if n < 4 then let q : Nat := n; mix a q else 2"),
             ("ok", "let q : Nat := if n < 3 then (let r : Nat := 4; r) else 7; mix a q"), ("ok", "have q : Nat := k; mix a q"), ("ok", "let q : Nat := 18446744073709551615; mix a q"), ("lex", "let q : Nat := 18446744073709551616; mix a q"), ("ok", "let q : Nat := match n with | 0 => 3 | _ => 4; mix a q"), ("ok", "let s := P.mk a 3; let q : Nat := 3; mix s.a q"),
             # Lean: "typeclass instance problem is stuck"; the same with a `: UInt64` let in the text, where `&` is def 1 (`NumSpec.isAt`)
             ("num", "let q : Nat := match a + 1 with | 0 => 3 | _ => 4; if q < 5 then 1 else 2"), ("num", "let r : UInt64 := a; let q : Nat := match r + 1 with | 0 => 3 | _ => 4; if q < 5 then 1 else 2"), ("num", "let r : Nat := k; let q : UInt64 := match a + 1 with | 0 => 3 | _ => 4; if q < 5 then 1 else 2"),
             ("parse", "let q : Nat := a; 1"), ("parse", "let q : Nat := a + 1; 1"), ("parse", "let q : Nat := hu 3; 1"), ("parse", "let q : Nat := 3; a + q"), ("parse", "let q : Nat := 3; hu q"), ("parse", "let q : UInt64 := k; q"), ("parse", "let q : Nat := if a < 5 then a else 3; 1"), ("parse", "let q : Nat := if a < 5 then 3 else a; 1"), ("parse", "let q : Nat := (3, 4); 1"), ("parse", "let q : Nat := (n, k); 1"), ("parse", "let q : Nat := bnew; 1"),
             ("parse", "let q : Nat := k + 1; mix a q"), ("parse", "let q : UInt64 := let r : Nat := k; r; q"), ("parse", "let q : Nat := let r : UInt64 := a; r; 1"), ("parse", "let q : Nat := let r : Nat := k; hu a; 1"), ("desugar", "let (q : Nat) := k; 1"), ("desugar", "let q : (Nat) := k; mix a q"), ("desugar", "let q : Nat × Nat := (k, k); 1"), ("desugar", "let q : Nat = 3; 1"), ("desugar", "let q Nat := 3; 1"), ("desugar", "let q : Nat; 1"), ("desugar", "let : Nat := 3; 1")]: row("ann", v, b)
# tup (3c): tuples with a Nat in them
A2 = "def ta (a : UInt64) (n : Nat) : UInt64 × Nat := (a, n)\ndef tb (p : Nat × UInt64) : UInt64 := let (i, u) := p; mix u i\ndef tc (p : Nat × Nat × UInt64) (k : Nat) : Nat × UInt64 := let (i, q) := p; let (j, u) := q; if i < k then (j, u) else (i, u + 1)\ndef td (p : (UInt64 × Nat) × Nat) : UInt64 := let (q, k) := p; let (u, j) := q; if j < k then u else mix u j\n"
for v, b in [("ok", "let (p, q) := ta a n; mix p q"), ("ok", "tb (n, a)"), ("ok", "tb (tc (n, k, a) n)"), ("ok", "let (i, u) := tc (n, k, a) k; mix u i"), ("ok", "td ((a, n), k)"), ("ok", "td (ta a k, n)"), ("ok", "let q := (k, a); tb q"), ("ok", "let q := (n, k, a); let (i, u) := tc q n; if i < 4 then u else a"), ("ok", "let (p, q) := (k, a); q"),
             ("ok", "let (p, q) := (n, k); if p < q then a else 1"), ("num", "let (p, q) := if a < 5 then (n, a) else (k, 3); mix q p"), ("num", "let (p, q) := match n with | 0 => (k, a) | _ => (n, a); mix q p"), ("num", "let p := (let q := k; (q, a)); tb p"), ("ok", "tb (if a < 3 then (n, a) else (k, a + 1))"), ("ok", "let (p, q) := (sel a, a); mix q p"), ("ok", "let q := ta a n; let (u, i) := q; td (q, i)"),
             ("ok", "let (p, q) := (if a < 5 then 3 else k, a); mix q p"), ("ok", "let (p, q) := (if a < 5 then k else 3, a); mix q p"), ("ok", "let (p, q) := (if a < 5 then 3 else if a < 9 then 4 else n, k); mix a p"), ("ok", "let q := (if a < 5 then 3 else a, n); td (q, k)"), ("num", "let (p, q) := (if a < 5 then 3 else 4, a); q"),
             ("parse", "tb (3, a)"), ("ok", "tb (n, 3)"), ("parse", "tb (3, 4)"), ("parse", "td ((a, 3), n)"),
             ("parse", "let (p, q) := (3, a); mix q p"), ("num", "let q := (n, 3); tb q"), ("num", "let (p, q) := (n, 3); a + q"), ("parse", "let (p, q) := (n, 3); mix a q"),
             ("parse", "tb (a, n)"), ("parse", "tb (a, a)"), ("parse", "tb (n, k)"), ("parse", "let (p, q) := (n, a); mix p q"), ("parse", "let (p, q) := (n, a); a + p"), ("parse", "let (p, q) := ta a n; p + q"), ("parse", "td (a, n, k)"), ("parse", "td ((n, a), k)"), ("parse", "let q := (n, a); if a < 3 then q else a"), ("parse", "let (p, q) := if a < 5 then (n, a) else (a, n); 1"), ("parse", "let (p, q) := if a < 5 then (n, a) else (n, k); 1"),
             ("parse", "let (p, q) := (n + 1, a); q"), ("parse", "tb (tc (n, a, k) n)"), ("parse", "let (p, q) := match a with | 0 => (n, a) | _ => (a, a); 1"), ("parse", "if (n, a) == (n, a) then 1 else 2")]: row("tup", v, b, A2)
for v, z, s, c in [("ok", "let (i, u) := p; mix u i", "let (i, u) := p; f j (if i < 3 then j else i, u + 1)", "f n (k, a)"), ("ok", "a", "let (i, u) := p; if i < j then u else f j (j, u + 1)", "f n (k, a)"), ("parse", "a", "f j j", "f n (k, a)"), ("parse", "a", "let (i, u) := p; f i p", "f n (k, a)"), ("parse", "a", "let (i, u) := p; f j (u, u)", "f n (k, a)"), ("parse", "a", "f j (j, j)", "f n (k, a)")]:
    loop("tup", v, "def f : Nat → Nat × UInt64 → UInt64\n  | 0, p => %s\n  | j + 1, p => %s" % (z.replace("a", "7") if z == "a" else z, s), c)
loop("tup", "ok", "def f : Nat → UInt64 → Nat × UInt64\n  | 0, u => (4, u)\n  | j + 1, u => if u < 9 then (j, u) else f j (u >>> 1)".replace("(4, u)", "(sel u, u)"), "let (i, u) := f n a; mix u i")
# str (3c): structures with a Nat field
K = "structure K where\n  i : Nat\n  u : UInt64\nstructure L where\n  k : K\n  j : Nat\n  p : P\nstructure M where\n  j : Nat\ndef ka (k : K) : UInt64 := if k.i < 4 then k.u else mix k.u k.i\ndef kb (n : Nat) (u : UInt64) : K := ⟨n, u⟩\ndef kc (l : L) (n : Nat) : L := if l.k.i < n then { l with j := n } else ⟨kb l.j l.p.a, 7, l.p⟩\ndef la (l : L) : UInt64 := ka l.k + mix l.p.b l.j\ndef ma (m : M) : Nat := m.j\n"
for v, b in [("ok", "ka (kb n a)"), ("ok", "ka ⟨n, a⟩"), ("ok", "ka ⟨3, a⟩"), ("ok", "ka ⟨n, 3⟩"), ("ok", "ka (K.mk n a)"), ("ok", "ka (K.mk 3 4)"), ("ok", "ka { i := 3, u := a }"), ("ok", "let k : K := ⟨n, a⟩; ka k"), ("ok", "let k : K := ⟨3, 4⟩; ka k"), ("ok", "let s := K.mk 3 a; s.u + ka s"), ("ok", "let s := K.mk n 3; mix s.u s.i"), ("ok", "let s : K := { i := 300, u := a }; if s.i < 5 then 1 else 2"),
             ("ok", "let s := kb n a; let r : K := { s with i := k }; ka r"), ("ok", "let s := kb n a; ka { s with i := 3 }"), ("ok", "let s := kb n a; ka { s with u := 3 }"), ("ok", "la (kc ⟨⟨n, a⟩, k, ⟨a, 1⟩⟩ 5)"), ("ok", "let l : L := ⟨⟨3, a⟩, 4, ⟨1, 2⟩⟩; la (kc l n)"), ("ok", "let l : L := ⟨⟨3, a⟩, 4, ⟨1, 2⟩⟩; if l.k.i < l.j then l.k.u else 2"), ("ok", "let l : L := ⟨⟨3, a⟩, 4, ⟨1, 2⟩⟩; if l.j == 4 then 1 else 2"),
             ("ok", "let s := kb n a; match s.i with | 0 => 1 | 2 => a | _ => 4"), ("ok", "let s := kb n a; let q := s.i; mix a q"), ("ok", "let s := kb n a; let q : Nat := s.i; mix a q"), ("ok", "let s := kb n a; let (p, q) := (s.i, s.u); mix q p"), ("ok", "mix a (ma ⟨n⟩)"), ("ok", "let m : M := ⟨3⟩; mix a m.j"), ("ok", "mix a (M.mk 3 |> ma)"), ("ok", "ka (if a < 3 then ⟨n, a⟩ else ⟨3, a + 1⟩)"), ("ok", "let s : K := if a < 3 then ⟨n, a⟩ else ⟨3, a + 1⟩; ka s"),
             ("ok", "ka ⟨if a < 3 then 3 else n, a⟩"), ("ok", "ka ⟨if a < 3 then 3 else 4, a⟩"), ("ok", "let s : K := ⟨if a < 3 then 3 else 4, a⟩; if s.i < 4 then 1 else 2"), ("ok", "let s := K.mk (sel a) (a + 1); ka s"), ("ok", "let s := K.mk (sel (a + 3)) (a + 1); ka s"), ("ok", "let s : K := ⟨(n), a⟩; ka s"), ("ok", "let s := kb n a; if s.i = k then 1 else 2"), ("ok", "let s := kb n a; if 3 < s.i then 1 else 2"), ("ok", "let s := kb n a; if s.i > n && s.u < 9 then 1 else 2"),
             ("ok", "match kb n a with | s => ka s"), ("ok", "let s := (kb n a); let t := s; ka t"), ("lex", "ka ⟨18446744073709551616, a⟩"), ("ok", "ka ⟨18446744073709551615, a⟩"),
             # refused by nano, fine in Lean: a block in such a field; arithmetic
             ("desugar", "ka ⟨match n with | 0 => 3 | _ => k, a⟩"), ("desugar", "ka ⟨(let q := n; q), a⟩"), ("desugar", "ka ⟨n + 1, a⟩"), ("desugar", "let s := kb n a; if s.i < s.i + 1 then 1 else 2"),
             ("parse", "ka ⟨a, a⟩"), ("parse", "ka ⟨a, n⟩"), ("parse", "ka ⟨n, n⟩"), ("parse", "ka ⟨3, n⟩"), ("parse", "let s := K.mk a a; 1"), ("parse", "let s := K.mk n n; 1"), ("parse", "let s : K := ⟨a, 3⟩; 1"), ("parse", "let s : K := { i := a, u := a }; 1"), ("parse", "let s := kb n a; let r : K := { s with i := a }; 1"), ("parse", "let s := kb n a; let r : K := { s with u := n }; 1"), ("parse", "let s := kb n a; s.i"), ("desugar", "let s := kb n a; s.i + 1"),
             ("parse", "let s := kb n a; a + s.i"), ("parse", "let s := kb n a; mix s.i s.u"), ("parse", "let s := kb n a; if s.i < s.u then 1 else 2"), ("parse", "let s := kb n a; if s.u < s.i then 1 else 2"), ("parse", "let s := kb n a; if s.i == a then 1 else 2"), ("parse", "let s := kb n a; let q : UInt64 := s.i; q"), ("parse", "let s := kb n a; let q := s.i; q"), ("parse", "let s : K := ⟨if a < 3 then a else 4, a⟩; 1"), ("parse", "let s : K := ⟨hu a, a⟩; 1"),
             ("desugar", "ka (n, a)"), ("desugar", "let l : L := ⟨⟨n, a⟩, k, ⟨n, 1⟩⟩; la l".replace("⟨n, 1⟩", "3")), ("parse", "let l : L := ⟨⟨n, a⟩, k, ⟨n, 1⟩⟩; la l"), ("parse", "let l : L := ⟨⟨n, a⟩, a, ⟨a, 1⟩⟩; la l"), ("parse", "mix a (ma ⟨a⟩)"), ("parse", "let m : M := ⟨3⟩; mix m.j 1"), ("desugar", "let m : M := 3; 1"), ("desugar", "mix a (ma n)"), ("desugar", "let s := kb n a; mix a s")]: row("str", v, b, K)
for v, t in [("ok", "if s.i < j then ka s else f j { s with i := j } (a + 1)"), ("ok", "f j ⟨j, a⟩ s.u"), ("ok", "f j (kb s.i a) (a + 1)"), ("parse", "f s.i s a"), ("parse", "f j ⟨a, a⟩ a"), ("parse", "f j { s with u := j } a")]:
    loop("str", v, K + "def f : Nat → K → UInt64 → UInt64\n  | 0, s, a => ka s\n  | j + 1, s, a => " + t, "f n ⟨k, a⟩ a")
# a constructor with a Nat field, `Option` of a Nat: refused; a structure with a Nat inside of them too
for v, b, q in [("desugar", "a", "inductive I where\n  | x (n : Nat) | y\n"), ("desugar", "match (some n) with | none => 1 | some i => mix a i", "")]: row("str", v, b, K + q)
# field (d)
for v, b in [("ok", "let s := P.mk a 3; s.a + s.b"), ("ok", "let s : P := { a := 3, b := a }; s.a + s.b"), ("parse", "let s := P.mk a k; s.a"), ("parse", "let s : P := { a := k, b := a }; s.a"), ("parse", "let s := P.mk k a; s.a"), ("parse", "let s : P := ⟨a, k⟩; s.a"),
             ("parse", "let s := P.mk a (sel a); s.a"), ("parse", "let s : P := { a := a, b := sel a }; s.a"), ("parse", "let q := 3; let s := P.mk a q; s.a"), ("parse", "let s : P := P.mk a 3; let r : P := { s with b := k }; r.b"), ("parse", "let s : P := P.mk a 3; let r : P := { s with b := sel a }; r.b"), ("ok", "let s : P := P.mk a 3; let r : P := { s with b := 4 }; r.b"),
             ("parse", "fs (P.mk a k)"), ("parse", "fs { a := a, b := k }"), ("parse", "fs ⟨k, a⟩"), ("parse", "fs (P.mk a (sel a))"), ("parse", "(P.mk a k).a"), ("parse", "let s := if a < 3 then P.mk a k else P.mk a 1; s.a")]: row("field", v, b, "def fs (s : P) : UInt64 := s.a\n")
for v, e in [("parse", "P.mk c (len' x)"), ("parse", "{ a := c, b := len' x }"), ("parse", "⟨c, len' x⟩"), ("ok", "P.mk c (len x)")]: row("field", v, "a", f"def mk (x : List UInt8) (c : UInt64) : P := {e}\n")
# a: which places are the counter's
A = "def f : Nat → Nat → UInt64 → UInt64\n"
loop("a", "ok", A + "  | 0, z, a => a\n  | j + 1, i, a => if i < 4 then a + 1 else f j i (a + 1)")
loop("a", "ok", A + "  | z, 0, a => a\n  | i, j + 1, a => if i < 4 then a + 1 else f i j (a + 1)")
loop("a", "ok", A + "  | j + 1, i, a => if i < 4 then a + 1 else f j i (a + 1)\n  | 0, z, a => a")
for v, t in [("desugar", "  | 0, 0, a => a\n  | j + 1, i + 1, a => f j i (a + 1)\n  | z, w, a => 7"), ("desugar", "  | 0, 0, a => a\n  | j + 1, i, a => f j i (a + 1)"), ("desugar", "  | 0, 3, a => a\n  | j + 1, i, a => f j i (a + 1)"), ("desugar", "  | 0, z, a => a\n  | j + 1, i + 1, a => f j i (a + 1)\n  | j + 1, 0, a => a"),
             ("desugar", "  | 0, z, a => a\n  | j + 1, 3, a => f j 3 (a + 1)\n  | j + 1, i, a => f j i (a + 1)"), ("parse", "  | 0, z, a => a\n  | i, j + 1, a => f i j (a + 1)"), ("desugar", "  | 0, z, a => a\n  | j + 2, i, a => f j i (a + 1)\n  | 1, i, a => a"), ("desugar", "  | 1, z, a => a\n  | j + 1, i, a => f j i (a + 1)"),
             ("desugar", "  | z, i, a => a")]: loop("a", v, A + t)
# b: the counter's argument in a recursive call
for v, t in [("parse", "f i j (a + 1)"), ("parse", "f i i (a + 1)"), ("parse", "f 2 i (a + 1)"), ("parse", "f (sel a) i (a + 1)"), ("parse", "let j := i; f j i (a + 1)"), ("parse", "let j := 2; f j i (a + 1)"), ("parse", "let j := sel a; f j i (a + 1)"), ("desugar", "(fun j => f j i (a + 1)) i"),
             ("parse", "f (if a < 3 then j else i) i (a + 1)"), ("parse", "f (j) j (a + 1)"), ("desugar", "f k i (a + 1)"), ("parse", "f j (f j i a) a"), ("parse", "f j i j"), ("ok", "let q := i; f j q (a + 1)"), ("ok", "let i := sel a; f j i (a + 1)"), ("ok", "f j 2 (a + 1)")]: loop("b", v, A + "  | 0, z, a => a\n  | j + 1, i, a => " + t)
# c: `match n with` in the def's body
M = "def f (lim n : Nat) (a : UInt64) : UInt64 :=\n"
for v, t in [("ok", "  match n with\n  | 0 => a\n  | j + 1 => if lim < 4 then a else f lim j (a + 1)"), ("ok", "  match lim with\n  | 0 => a\n  | j + 1 => if n < 4 then a else f j n (a + 1)"), ("parse", "  match n with\n  | 0 => a\n  | j + 1 => f j lim (a + 1)"), ("desugar", "  match n with\n  | 0 => a\n  | j + 1 => f j n (a + 1)"),
             ("desugar", "  match n with\n  | 0 => a\n  | j + 1 => f lim n (a + 1)"), ("ok", "  match n with\n  | 0 => a\n  | 3 => 7\n  | _ => a + 1"), ("ok", "  match lim with\n  | 0 => if n < 4 then a else 1\n  | _ => if n < 4 then 2 else a"), ("desugar", "  match n, lim with\n  | 0, 0 => a\n  | j + 1, i => f i j (a + 1)\n  | 0, i => a")]: loop("c", v, M + t)
# pred (3b): the predecessor `j` as a value.  f: j first; fl: j last; fk: the result is a Nat; fn: the counter is the only Nat
for v, t in [("ok", "if j < 3 then a else f j i (a + 1)"), ("ok", "if j < i then a else f j i (a + 1)"), ("ok", "if i ≥ j then f j i (a + 1) else f j i (a * 3)"), ("ok", "if j == 0 then a + 100 else f j i (a + 1)"), ("ok", "if 2 = j then a + 100 else f j i (a + 1)"), ("ok", "if j ≠ j then 1 else f j i (a + 1)"),
             ("ok", "f j j (a + 1)"), ("ok", "f j i (mix a j)"), ("ok", "f j i (mix (f j j 1) j)"), ("ok", "mix (f j j a) j"), ("ok", "f j (if j < 2 then j else i) (a + 1)"), ("ok", "f j (if j < 2 then 7 else j) (a + 1)"), ("ok", "f j (sel (mix a j)) (a + 1)"), ("ok", "let q := j; f j q (a + 1)"), ("ok", "let q := j; if q < 4 then a else f j i (a + 1)"), ("ok", "let q := j; let j := i; mix (mix a q) j"),
             ("ok", "let i := j; f j i (a + 1)"), ("ok", "let q := if a < 5 then j else 3; f j q (a + 1)"), ("ok", "let q := if a < 5 then 3 else j; f j q (a + 1)"), ("ok", "let q := j; let r := f j q a; f j q (r + mix a j)"), ("ok", "match j with | 0 => a + 7 | 1 => f j i (a + 5) | _ => f j j (a + 1)"), ("num", "(match j with | 0 => a | _ => 3) + f j i (a + 1)"), ("ok", "hl j a"), ("ok", "hl j (hl i a)"), ("ok", "f j i (hl j a)"), ("ok", "f j i (if j < 2 then hl j 5 else a)"),
             ("desugar", "(fun q => mix a q) j"), ("desugar", "f j i (id a)"), ("ok", "let q := (if j < 1 then 5 else if i < j then j else i); f j q (a + 1)"), ("ok", "f j i <| mix a j"), ("ok", "j |> mix (f j i (a + 1))"), ("ok", "if (if j < i then j else 3) < 2 then a else f j j (a + 1)"),
             ("parse", "f j i j"), ("parse", "a + j"), ("parse", "j + 1"), ("parse", "f j (j + 1) a"), ("parse", "f j i (a + j)"), ("parse", "if j < a then a else 1"), ("parse", "if a == j then a else 1"), ("parse", "let q := j; a + q"), ("parse", "let q := j; hu q"), ("ok", "let q : Nat := j; f j q (a + 1)"), ("ok", "let i : Nat := j; mix (f j i a) i"), ("parse", "let q : UInt64 := j; f j i q"), ("parse", "let q : Nat := j; f q i a"), ("parse", "let j : Nat := j; f j i a"), ("parse", "hu j"), ("parse", "sel j"), ("parse", "hl a j"), ("parse", "if a < 3 then j else a"), ("parse", "j"), ("parse", "let q := j; q"),
             ("parse", "f i i (if j < 3 then 1 else 2)"), ("parse", "let q := j; f q i a"), ("parse", "f (if a < 3 then j else j) i a"), ("desugar", "(fun q => f q i a) j"), ("parse", "let j := i; f j j a"), ("parse", "f i j a"), ("parse", "let i := j; f i j a"), ("desugar", "f j j"), ("desugar", "f j"), ("desugar", "let q := f j; a"), ("ok", "let (p, q) := (a, j); p"), ("ok", "let (p, q) := (j, j); a"), ("parse", "let s := P.mk a j; s.a"), ("parse", "let s : P := { a := j, b := a }; s.a"), ("parse", "j <<< 1"), ("parse", "a &&& j")]:
    loop("pred", v, "def hl : Nat → UInt64 → UInt64\n  | 0, a => a + 2\n  | j + 1, a => if j == 3 then a * 5 else hl j (a + 1)\n" + A + "  | 0, z, a => a\n  | j + 1, i, a => " + t)
for v, t in [("ok", "j"), ("ok", "if a < 200 then j else f z' i j (a + 1)"), ("ok", "let q := j; if a < 200 then q else i"), ("ok", "if j < 2 then j else f z' j j (a + 1)"), ("ok", "sel (mix a j)"), ("parse", "f z' i (sel a) a"), ("parse", "mix a j"), ("ok", "f j i j a"), ("ok", "match j with | 0 => 3 | _ => j"), ("ok", "f z' (f z' j j 3) j (a + 1)")]:
    loop("pred", v, "def f : Nat → Nat → Nat → UInt64 → Nat\n  | y, z, 0, a => z\n  | z', i, j + 1, a => " + t, "mix a (f 3 n k a)")
for v, t in [("ok", "if j < 3 then a else fn j (a + 1)"), ("ok", "fn j (mix a j)"), ("ok", "let q := j; fn j (mix a q)"), ("ok", "fn j (a * 3 + (if j == 2 then 5 else fn j a))"), ("parse", "fn j j"), ("parse", "let q := j; fn q a"), ("parse", "fn 3 a")]:
    loop("pred", v, "def fn : Nat → UInt64 → UInt64\n  | 0, a => a\n  | j + 1, a => " + t, "fn k a")
loop("pred", "desugar", A + "  | 0, z, a => mix a j\n  | j + 1, i, a => a"); loop("pred", "desugar", A + "  | j + 1, i, a => a\n  | 0, z, a => mix a j")
loop("pred", "ok", "def f (lim n : Nat) (a : UInt64) : UInt64 :=\n  match n with\n  | 0 => a\n  | j + 1 => if lim < j then f j j (a + 1) else mix a j" .replace("f j j", "f lim j")); loop("pred", "desugar", "def f (lim n : Nat) (a : UInt64) : UInt64 :=\n  match n with\n  | 0 => a\n  | j + 1 => if n < j then a else f lim j (a + 1)")
loop("pred", "ok", "def f (n : Nat) (lim : Nat) (a : UInt64) : UInt64 :=\n  match n with\n  | 0 => a\n  | n + 1 => if n < lim then mix a n else f n n (a + 1)")
# declarations that a program does not use, in front of it: no verdict may change (the def `@` and the helpers of the types stage move the defs' numbers)
FRONT = dict(ns="structure ZZ where\n  i : Nat\ndef zz (n : Nat) : ZZ := let s : ZZ := ⟨n⟩; s\n", tn="def zz (a : Nat) : Nat := let q : Nat := a; q\n", d="def zz (a : UInt64) : UInt64 := a\n", id="def zz (a : Nat) : Nat := a\n", lp="def zz : Nat → Nat → Nat\n  | 0, i => i\n  | n + 1, i => zz n n\n", tl="def zz (a : UInt64) : UInt64 := let q : UInt64 := a; q\n",
             en="inductive ZZ where\n  | u | w\ndef zz (c : ZZ) : Nat := match c with | .u => 3 | .w => 4\n", buf="structure ZZ where\n  b : Buf\n  k : UInt64\ndef zz (s : ZZ) : ZZ := { s with k := 1 }\ndef zy (b : Buf) : ZZ := ⟨b, 3⟩\n",
             st="structure ZZ where\n  k : UInt64\n  l : UInt64\ndef zz (s : ZZ) : ZZ := { s with k := 1 }\n")
INS = [[0, 0, 0], [1, 2, 200], [3, 50, 1], [250, 200, 50]]
def main():
    check, D = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); os.makedirs(D, exist_ok=True); bad = 0; n = len(R); narrow = 0
    open(f"{D}/ins", "w").write("\n".join(" ".join(map(str, i)) for i in INS) + "\n")
    for i, (_, _, t) in enumerate(R): open(f"{D}/{i}.lean", "w").write(t)
    open(f"{D}/list", "w").write("".join(f"{D}/{i}.lean\n" for i in range(n)))
    V = [l.split(" ", 1)[1] for l in subprocess.run([check, f"{D}/list", f"{D}/ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(V) == n
    s = PRE; rng = []
    for i, (_, _, t) in enumerate(R):
        a = s.count("\n") + 1; s += f"namespace Q{i}\n{t}" + "".join(f"#eval IO.println (\"@{i} {j} \" ++ \" \".intercalate ((m {x}).map fun b => toString b.toNat))\n" for j, x in enumerate(INS)) + f"end Q{i}\n"; rng.append((a, s.count("\n")))
    open(f"{D}/all.lean", "w").write(s); p = subprocess.run([LEAN, "-DmaxErrors=1000000", f"{D}/all.lean"], capture_output=True, text=True); o = p.stdout + p.stderr
    err = {int(x) for x in re.findall(r"all\.lean:(\d+):\d+: error", o)}; val = {(int(a), int(b)): c for a, b, c in re.findall(r"(?m)^@(\d+) (\d+) ([\d ]+)$", o)}
    for i, (k, want, t) in enumerate(R):
        rej = any(rng[i][0] <= e <= rng[i][1] for e in err); st = V[i].split(" ")[0]; f = ""
        if st != want: f = f"verdict {st}, expected {want}"
        if st == "ok" and rej: f = "WRONG ACCEPT"
        if st == "ok" and not rej and V[i].split(" = ")[1].split(";") != [val[i, j] for j in range(len(INS))]: f = "WRONG VALUE"
        if os.environ.get("CODE") and "CODE DIFFERS" in V[i]: f = "CODE DIFFERS FROM THE RULE"
        narrow += st != "ok" and not rej; bad += bool(f)
        if f or os.environ.get("ALL"): print(f"{k:5} nano {st:7} Lean {'refuses' if rej else 'accepts'}  {f}\n{t[len(HEAD):-len(TAIL)]}\n")
    fs = [(i, k) for k in FRONT for i in range(n)]
    for i, k in fs: open(f"{D}/{k}{i}.lean", "w").write(FRONT[k] + R[i][2])
    open(f"{D}/list2", "w").write("".join(f"{D}/{k}{i}.lean\n" for i, k in fs)); W = [l.split(" ", 1)[1] for l in subprocess.run([check, f"{D}/list2", f"{D}/ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(W) == len(fs)
    p = subprocess.run([LEAN, "/dev/stdin"], input=PRE + "".join(f"namespace F{k}\n{t}end F{k}\n" for k, t in FRONT.items()), capture_output=True, text=True); assert p.returncode == 0, p.stdout
    for (i, k), v in zip(fs, W):
        a = V[i] if V[i].startswith("ok") else ("refused" if not v.startswith("ok") else V[i])   # a refusal may move to another stage: a text with a type of its own is read by the types stage
        if a != (v if v.startswith("ok") else "refused"): bad += 1; print(f"IN FRONT {k}: {V[i]} becomes {v}\n{R[i][2][len(HEAD):-len(TAIL)]}\n")
    print(f"{n} rows, {sum(v.startswith('ok') for v in V)} accepted, {narrow} valid ones refused; with {len(FRONT)} kinds of declarations in front the same verdicts; {bad} findings"); sys.exit(bool(bad))
main()
