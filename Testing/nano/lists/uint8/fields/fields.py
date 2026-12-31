#!/usr/bin/env python3
"""fields.py CHECK WORKDIR [N [SEED]] : a byte as a field of a structure or of a constructor: nano's rules against Lean.  UNPROVEN test glue.
CHECK: the rules as a program (numrule/check.lean).  Programs written by hand (`must`: accepted and equal; the others: refused, or equal), then N random ones.
A program that nano takes and Lean refuses, or with another value, is WRONG.  Needs lean in PATH."""
import os, random, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H + "/../.."); import both
P = "structure P where\n  b : UInt8\n  x : UInt64\n"; Q = "structure Q where\n  p : P\n  c : UInt8\n"; T = "structure T where\n  a : UInt8\n  b : UInt8\n  c : UInt8\n"
G = "def g (x : List UInt8) (i : UInt64) : UInt8 := (rd x i).toUInt8\n"
def M(e, d=""): return d + G + "def m (x : List UInt8) : List UInt8 := " + e + "\n"
def E(f, d=P): return M("put (put [] (f (rd x 0) (rd x 1))) (f (rd x 1) (rd x 2))", d + "def f (u v : UInt64) : UInt64 := " + f + "\n").replace(G, "", 1)
MK = "let p : P := { b := u.toUInt8, x := v }; "
must = [E(MK + e) for e in ("p.b.toUInt64", "p.b.toUInt64 + p.x", "(p.b + 1).toUInt64", "(1 + p.b).toUInt64", "(p.b * p.b).toUInt64", "(p.b - 7).toUInt64", "(p.b <<< 3).toUInt64", "(p.b >>> 1).toUInt64",
  "(p.b &&& 15).toUInt64 + (p.b ||| 1).toUInt64 + (p.b ^^^ 255).toUInt64", "(p.b / 3).toUInt64 + (p.b % 3).toUInt64", "if p.b == 3 then 1 else p.x", "if p.b < 100 then 1 else p.x", "if p.b ≤ 100 then 1 else p.x", "if 100 < p.b then 1 else p.x",
  "let q := p.b; (q + 1).toUInt64", "let q := p.b + 1; q.toUInt64", "let q : UInt8 := p.b; q.toUInt64", "let q : P := { p with b := p.b + 1 }; q.b.toUInt64 + q.x", "let q : P := { p with b := 7 }; q.b.toUInt64", "let q : P := { p with x := p.b.toUInt64 }; q.x",
  "let q : P := ⟨p.b + 200, 5⟩; q.b.toUInt64", "let q : P := P.mk (p.b * 2) p.x; q.b.toUInt64 + q.x", "let q : P := { b := 255, x := 300 }; (q.b + p.b).toUInt64 + q.x")]
must += [E("(h (P.mk u.toUInt8 v)).toUInt64", P + "def h (p : P) : UInt8 := p.b + 1\n"), E("(h (h (P.mk u.toUInt8 v))).b.toUInt64" if 0 else "let q := h (P.mk u.toUInt8 v); q.b.toUInt64 + q.x", P + "def h (p : P) : P := { p with b := p.b * 3 }\n"),
  E("let q : Q := { p := { b := u.toUInt8, x := v }, c := v.toUInt8 }; (q.p.b + q.c).toUInt64 + q.p.x", P + Q), E("let q : Q := { p := { b := u.toUInt8, x := v }, c := v.toUInt8 }; let r : Q := { q with c := q.p.b }; r.c.toUInt64", P + Q),
  E("let t : T := { a := u.toUInt8, b := v.toUInt8, c := 9 }; (t.a + t.b * t.c).toUInt64", T),
  M("[a.b, a.b + 1]".replace("a.b", "(h (g x 0) 5).b"), P + "def h (a : UInt8) (b : UInt64) : P := { b := a, x := b }\n"), M("let p := h (g x 0) 5; p.b :: (p.b + 1) :: []", P + "def h (a : UInt8) (b : UInt64) : P := { b := a, x := b }\n"),
  M("let p := h (g x 0) 5; [1, p.b] ++ [p.x.toUInt8]", P + "def h (a : UInt8) (b : UInt64) : P := { b := a, x := b }\n")]
SUM = "inductive S where\n  | a (b : UInt8)\n  | c (x : UInt64) (d e : UInt8)\n  | n\n"
must += [E("match h u v with | .a b => (b + 1).toUInt64 | .c x d e => x + (d * e).toUInt64 | .n => 7", SUM + "def h (u v : UInt64) : S := if u < 50 then .n else if u < 128 then .a v.toUInt8 else .c u v.toUInt8 (u.toUInt8 + 1)\n"),
  E("match h u v with | S.a b => b.toUInt64 | S.c _ d _ => d.toUInt64 | S.n => 7", SUM + "def h (u v : UInt64) : S := if u < 128 then S.a 200 else S.c 5 v.toUInt8 255\n")]
other = [E(MK + e) for e in ("p.b", "p.b + p.x", "p.x + p.b", "(p.b + 300).toUInt64", "(p.x + 1).toUInt64", "(p.b <<< 9).toUInt64", "(3 <<< p.b).toUInt64", "p.b.toUInt64 + 1 + p.b", "p.b.toUInt8.toUInt64", "p.x.toUInt64", "p.toUInt64", "p.b.x", "if p.b == p.x then 1 else 2",
  "if p.b == 300 then 1 else 2", "if p.b < p.x then 1 else 2", "p.b.toNat.toUInt64", "(200 + 100 + p.b).toUInt64", "let q := (p.b, 1); q.1.toUInt64", "let (a, c) := (p.b, p.x); a.toUInt64 + c", "let q : P := ⟨p.x, 1⟩; q.x", "let q : P := ⟨p.b, p.b⟩; q.x", "let q : P := P.mk p.x p.x; q.x",
  "let q : P := { p with b := p.x }; q.x", "let q : P := { p with x := p.b }; q.x", "let q : UInt64 := p.b; q", "let q : P := ⟨200 + 100, 1⟩; q.b.toUInt64", "let q : P := ⟨300, 1⟩; q.b.toUInt64", "let q : P := ⟨0 - 1, 1⟩; q.b.toUInt64", "let q : P := ⟨3 - 5 + p.b, 1⟩; q.b.toUInt64", "let q : P := ⟨p.b + (3 - 5), 1⟩; q.b.toUInt64",
  "let q : P := ⟨1 <<< 9, 1⟩; q.b.toUInt64", "let q : P := ⟨(3 * 100) >>> 1, 1⟩; q.b.toUInt64", "let q : P := { b := (3 * 100) >>> 1, x := 3 * 100 >>> 1 }; q.b.toUInt64 + q.x", "let q : P := P.mk (3 * 100 / 2) 1; q.b.toUInt64", "let q : P := { p with b := 3 * 100 / 2 }; q.b.toUInt64",
  "let q := if u < 5 then p.b else 3 * 100; q.toUInt64", "let q := if u < 5 then 3 * 100 / 2 else p.b; q.toUInt64", "(if u < 5 then p.b else 7).toUInt64", "let q := 3; (q + p.b).toUInt64", "let q := 3 * 100; let r : P := ⟨q, 1⟩; r.b.toUInt64", "if 3 * 100 / 2 < p.b then 1 else 2", "if p.b < 3 * 100 / 2 then 1 else 2", "min p.b 3", "p.b + 1", "(p.b, 1).1.toUInt64",
  "let q : P := { b := let z := 5; z, x := 1 }; q.b.toUInt64", "let q : P := { b := let z : UInt8 := 5; z + 250, x := 1 }; (q.b + 1).toUInt64", "let q : P := { b := if u < 9 then 3 else p.b, x := 1 }; q.b.toUInt64")]
other += [E("match h u v with | .a b => b | .c x d e => x | .n => 7", SUM + "def h (u v : UInt64) : S := .n\n"), E("match h u v with | .a b => b.toUInt64 | .c x d e => x | .n => 7", SUM + "def h (u v : UInt64) : S := if u < 9 then .a 300 else .a (3 * 100 / 2)\n"), E("match h u v with | .a b => b.toUInt64 | .c x d e => x + d | .n => 7", SUM + "def h (u v : UInt64) : S := .n\n"),
  E("let l := h u v; match l with | .a b => b.toUInt64 | .c x d e => (d + e).toUInt64 | .n => 7", SUM + "def h (u v : UInt64) : S := if u < 128 then .n else .a u.toUInt8\n"), E("let l := S.n; match l with | .a b => b.toUInt64 | .c x d e => (d + e).toUInt64 | .n => 7", SUM), E("let l := S.a 5; match l with | .a b => b.toUInt64 | .c x d e => x + 1 | .n => 7", SUM),
  # a list in a constructor's structure: its zero must not look like a byte
  E("let l := S.n; match l with | .a p => p.l.toUInt64 | .n => 7", "structure L where\n  x : UInt64\n  l : List UInt8\ninductive S where\n  | a (p : L)\n  | n\n"), E("let l := S.n; match l with | .a p => len p.l | .n => 7", "structure L where\n  x : UInt64\n  l : List UInt8\ninductive S where\n  | a (p : L)\n  | n\n"),
  E("p.b", P.replace("UInt8", "UInt8 := 5") ), E("let p : P := { b := u.toUInt8 }; p.b.toUInt64", "structure P where\n  b : UInt8\n"), E("let p : P := ⟨u.toUInt8⟩; let q : P := { p with b := p.b + 9 }; q.b.toUInt64", "structure P where\n  b : UInt8\n"),
  E("match h u with | some b => b.toUInt64 | none => 3", "def h (u : UInt64) : Option UInt8 := if u < 128 then some u.toUInt8 else none\n"), E("match h u with | some p => p.b.toUInt64 + p.x | none => 3", P + "def h (u : UInt64) : Option P := if u < 128 then some ⟨u.toUInt8, 3⟩ else none\n"),
  E("if ({ b := u.toUInt8, x := v } : P) == { b := v.toUInt8, x := v } then 1 else 2", P.rstrip() + "\n  deriving BEq\n"), M("put (put [] (f (P.mk (g x 0) 3))) 1", P + "def f (p : P) : UInt64 := p.b.toUInt64 + p.x\n"), M("x ++ [(P.mk (g x 0) 3).b]", P)]
# a list taken apart with a structure as the state: refused with UInt64 fields too
other += [M("put [] (s x ⟨0, 0⟩).x", P + "def s : List UInt8 → P → P\n  | [], p => p\n  | b :: t, p => s t { b := p.b + b, x := p.x + p.b.toUInt64 }\n")]
R = random.Random(1)
NUM = ["0", "1", "3", "7", "9", "100", "200", "255"]
BIG = lambda l: l + ["256", "300", "(3 * 100 / 2)"] * (R.random() < .05)   # refused on purpose (UINT8.md): rarely
def b8(d):
    """an expression that is mostly a byte"""
    k = R.random()
    if d == 0 or k < .3: return R.choice(["p.b", "q.b", "t.a", "t.c", "z", "u.toUInt8", "p.x.toUInt8", R.choice(BIG(NUM)), R.choice(NUM)] + ["p.x", "v"] * (R.random() < .08))
    if k < .8: return f"({b8(d - 1)} {R.choice('+ - * / % &&& ||| ^^^ <<< >>>'.split())} {b8(d - 1)})"
    if k < .9: return f"(if {cnd(d - 1)} then {b8(d - 1)} else {b8(d - 1)})"
    return f"({w(d - 1)}).toUInt8"
def w(d):
    k = R.random()
    if d == 0 or k < .3: return R.choice(["u", "v", "p.x", "q.x", "p.b.toUInt64", "t.b.toUInt64", R.choice(NUM)] + ["p.b", "z"] * (R.random() < .08))
    if k < .6: return f"({w(d - 1)} {R.choice('+ - * / % &&& ||| ^^^'.split())} {w(d - 1)})"
    return f"({b8(d - 1)}).toUInt64"
def cnd(d): e = R.choice([b8, b8, w]); return f"{e(d)} {R.choice(['==', '<', '≤', '>', '≥'])} {e(d)}"
def prog():
    d = P + T + SUM + "def h (p : P) (z : UInt8) : P := " + R.choice(["{ p with b := %s }", "⟨%s, p.x⟩", "P.mk %s 3", "{ b := %s, x := z.toUInt64 }"]).replace("%s", b8(2)).replace("q.", "p.").replace("t.a", "z").replace("t.b", "z").replace("t.c", "z").replace("u.toUInt8", "z").replace("u", "p.x").replace("v", "p.x") + "\n"
    s = "let p : P := { b := u.toUInt8, x := v }; let z := v.toUInt8; let t : T := ⟨z, p.b, 5⟩; let q := h p t.b; "
    for _ in range(R.randrange(3)): s += R.choice(["let z := %s; ", "let z : UInt8 := %s; ", "let q : P := ⟨%s, 7⟩; ", "let q : P := { b := %s, x := p.x }; ", "let p : P := { p with b := %s }; ", "let t : T := T.mk %s z 3; ", "let p := h q %s; "]).replace("%s", b8(2))
    if R.random() < .3: s += f"match (if {cnd(1)} then .a {b8(1)} else .c {w(1)} {b8(1)} {b8(0)} : S) with | .a y => (y + p.b).toUInt64 | .c y f g => y + (f ^^^ g).toUInt64 | .n => 0" if R.random() < .3 else f"match k {b8(1)} {w(1)} with | .a y => (y + p.b).toUInt64 | .c y f g => y + (f ^^^ g).toUInt64 | .n => 0"
    else: s += R.choice([w(2), f"({b8(3)}).toUInt64", f"if {cnd(2)} then {w(1)} else {w(1)}"])
    return E(s, d + f"def k (z : UInt8) (v : UInt64) : S := if v < 100 then .a {R.choice(BIG(['z', '(z * 3)', '(200 + z)', '9']))} else if z == 7 then .n else .c v z {R.choice(BIG(['1', '(z >>> 1)', '(z + 255)']))}\n")
def main():
    chk, W, n = sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 0; bad = 0
    os.makedirs(W, exist_ok=True); os.chdir(W); R.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    for name, T_ in (("must", must), ("others", other), ("random", [prog() for _ in range(n)])):
        c = {}
        for t, (a, u), (b, e) in zip(T_, both.nano(chk, name, T_), both.lean(name, T_)) if T_ else []:
            k = "equal" if a is not None and a == b else "WRONG" if a is not None else "refused, right" if b is None else "refused, valid in Lean"; c[k + ("" if a is not None or b is None else ", " + u.split()[0])] = c.get(k + ("" if a is not None or b is None else ", " + u.split()[0]), 0) + 1
            if k == "WRONG" or (name == "must" and k != "equal") or (name in os.environ.get("SHOW", "").split(",") and k == "refused, valid in Lean"): print(k, a, u, b, e[:200], "\n" + t)
            bad += k == "WRONG" or (name == "must" and k != "equal")
        print(name, c)
    print("fields:", "OK" if not bad else f"{bad} BAD"); sys.exit(bad > 0)
if __name__ == "__main__": main()
