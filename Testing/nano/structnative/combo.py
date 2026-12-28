"""Structures together with the newer forms: conditions with `=` `≠` `≤` `≥` `∧` `∨` `¬` on fields, loops `match n with | 0 => … | k + 1 => …` with a structure as
parameter, state or result, and buffers handed on in functions that also have structures.  A line `+` nano must accept, `-` it may refuse although Lean accepts;
in both cases `chk.run` checks: accepted => Lean accepts, before and after lowering, with the values the machine code gives.  Run build.sh first.  Test glue."""
import sys, chk
H = """structure P where
  x : UInt64
  y : UInt64
structure R where
  p : P
  z : UInt64
def mk (a b : UInt64) : P := ⟨a, b⟩
def h (a : UInt64) : UInt64 := a * 3 + 1
"""
M = "def m (i : List UInt8) : List UInt8 := put [] (f (mk (rd i 0) 3) ⟨mk 5 (rd i 1), 7⟩ (rd i 2))\n"
F = lambda e: H + f"def f (p : P) (r : R) (a : UInt64) : UInt64 := {e}\n" + M
L = lambda d, e: H + d + f"\ndef f (p : P) (r : R) (a : UInt64) : UInt64 := {e}\n" + M
COND = """+ if p.x = p.y then 1 else 2
+ if p.x = 3 then 1 else 2
+ if 3 = p.x then 1 else 2
+ if p.x ≠ p.y then 1 else 2
+ if p.x ≤ p.y then 1 else 2
+ if p.x ≥ r.p.x then 1 else 2
+ if p.x < p.y ∧ r.z = 7 then 1 else 2
+ if p.x = 1 ∨ r.p.y = 0 then p.x else r.p.y
+ if ¬ p.x = 1 then p.x else 5
+ if ¬(p.x ≤ r.z) then p.x else 5
+ if (p.x = 1 ∨ p.y = 3) ∧ r.p.x ≠ a then p.x else 5
+ if p.x = p.y && r.z ≤ 7 then 1 else 2
- if (p.x = p.y ∧ a < 3) && r.z ≤ 7 then 1 else 2
+ if h p.x = h (p.y) then 1 else 2
+ let q := P.mk (if p.x = 3 then 1 else a) p.y; if q.x ≤ q.y then q.x else q.y
+ let q : P := if p.x = p.y ∧ a = 0 then p else ⟨a, 1⟩; q.x + q.y
+ let q : P := { p with x := if a ≤ 3 then a else p.x }; q.x * 2 + q.y
+ let q : P := ⟨if p.x = 3 - 5 then 1 else 2, a⟩; q.x * 2 + q.y
+ let q : P := ⟨3 - 5, a⟩; if q.x = q.y ∨ q.x ≥ 4 then 1 else 2
- let k := 3 - 5; let q : P := ⟨k, a⟩; if q.x = q.y then 1 else 2
- (if p.x = a then p else r.p).y
+ match p.x with | 3 => (if p.y = 3 then 1 else 2) | _ => if a ≠ p.y then 3 else 4
- if p = r.p then 1 else 2
- if p.x = p.y = true then 1 else 2""".split("\n")
LOOP = [
 ("+", "def g (n : Nat) (p : P) : UInt64 :=\n  match n with\n  | 0 => p.x\n  | k + 1 => g k (P.mk (p.x + p.y) p.x)", "g 5 p"),
 ("+", "def g (n : Nat) (p : P) : P :=\n  match n with\n  | 0 => p\n  | k + 1 => g k ⟨p.x + p.y, p.x⟩", "let q := g 5 p; q.x - q.y"),
 ("+", "def g (n : Nat) (a : UInt64) (p : P) (r : R) : R :=\n  match n with\n  | 0 => { r with p := p }\n  | k + 1 => g k (a + 1) { p with y := a } { r with z := r.z + p.y }", "let q := g 9 a p r; q.z * 1000 + q.p.y"),
 ("+", "def g (n : Nat) (p : P) (q : P) : UInt64 :=\n  match n with\n  | k + 1 => g k q p\n  | 0 => p.x - q.x", "g 3 p r.p"),
 ("+", "def g (n : Nat) (p q : P) : UInt64 :=\n  match n with\n  | 0 => if p.x = q.x then 1 else p.y\n  | k + 1 => if p.x ≤ q.y ∧ q.x ≠ 0 then g k q p else p.x", "g 3 p r.p"),
 ("+", "def g (n : Nat) (p : P) : UInt64 :=\n  match n with\n  | 0 => p.x\n  | k + 1 => let s : P := ⟨p.y, 3 - p.x⟩; g k s", "g 4 p"),
 ("+", "def g : Nat → P → UInt64\n  | 0, p => p.x\n  | n + 1, p => g n ⟨p.y, if p.x = 3 then 1 else p.x⟩", "g 4 p"),
 ("+", "def g : Nat → P → P\n  | n + 1, p => if p.x ≥ 100 then p else g n ⟨p.x + p.y, p.y⟩\n  | 0, p => p", "(let q := g 40 p; q.x)"),
 ("+", "def g (p : P) (n : Nat) : UInt64 :=\n  match n with\n  | 0 => p.x\n  | k + 1 => g (P.mk (p.x + p.y) p.x) k", "g p 5"),
 ("+", "def g : P → Nat → UInt64\n  | p, 0 => p.x\n  | p, n + 1 => g ⟨p.y, p.x + 1⟩ n", "g p 5"),
 ("+", "def g : P → UInt64 → Nat → R → P\n  | p, a, n + 1, r => g { p with x := a } p.y n { r with p := p, z := r.z + 1 }\n  | p, a, 0, r => if a < r.z then p else r.p", "(let q := g p 2 4 r; q.x * 10 + q.y)"),
 ("+", "def g (p : P) (n : Nat) (q : P) : P :=\n  match n with\n  | k + 1 => g q k ⟨p.x + q.y, p.y⟩\n  | 0 => q", "(let q := g p 6 r.p; q.x - q.y)"),
 ("+", "def g : P → UInt64 → Nat → UInt64\n  | p, a, 0 => p.y + a\n  | p, a, k + 1 => let q : P := ⟨a, p.x⟩; g q (p.y + 1) k", "g p 1 3"),
 ("+", "def g : P → Nat → UInt64\n  | p, 0 => p.1\n  | p, n + 1 => g ⟨p.2, p.1 + 1⟩ n", "g p 5"),
 ("+", "def g (p : P) (n : Nat) : P :=\n  match n with\n  | 0 => p\n  | k + 1 => g ⟨p.y, p.x + p.y⟩ k", "(g p 5).x + (g r.p 2).y"),
 ("+", "def g : R → Nat → P → UInt64\n  | r, n + 1, p => (match p with | ⟨a, b⟩ => g { r with z := a } n ⟨b, a + b⟩)\n  | r, 0, p => r.z + p.x", "g r 4 p"),
 ("-", "def g : Buf → Nat → P → UInt64\n  | o, 0, p => p.x\n  | o, n + 1, p => let q : P := ⟨o, p.x⟩; g o n q", "g bnew 2 p"),
 ("-", "def g : P → Buf → Nat → UInt64\n  | p, o, 0 => let q : P := { p with x := o }; p.x\n  | p, o, n + 1 => g p o n", "g p bnew 2"),
 ("-", "def g : Nat → Buf → P → UInt64\n  | 0, o, p => let q : P := ⟨p.y, o⟩; q.x\n  | n + 1, o, p => g n o p", "g 2 bnew p"),
 ("+", "def g (p : P) (o : Buf) (n : Nat) : Buf :=\n  match n with\n  | 0 => bpush o p.y\n  | k + 1 => g ⟨p.y, p.x⟩ (bpush o p.x) k", "(let o := g p bnew 3; bget o 1)"),
 ("-", "def g : Nat → P → UInt64 := fun n p => match n with\n  | 0 => p.x\n  | k + 1 => g k (P.mk (p.x + p.y) p.x)", "g 5 p"),
 ("-", "def g (n : Nat) (p : P) : UInt64 :=\n  match n with\n  | 0 => (match p.x with | 3 => 1 | _ => p.y)\n  | k + 1 => g k (P.mk (p.x + p.y) (match p.x with | 3 => 3 - 5 | w => w))", "g 5 p"),
]
BUF = [
 ("+", "def w (p : P) (o : Buf) : Buf := bpush (bpush o p.x) p.y\ndef w2 (p : P) (o : Buf) : Buf := w ⟨p.y, p.x⟩ (w p o)", "bget (w2 p bnew) 3 + bsize (w2 p bnew)"),
 ("+", "def w (n : Nat) (p : P) (o : Buf) : Buf :=\n  match n with\n  | 0 => o\n  | k + 1 => w k ⟨p.y, p.x + p.y⟩ (bpush o p.x)", "let o := w 7 p bnew; bget o 6"),
 ("-", "def w (p : P) (o : Buf) : P × Buf := (p, bpush o p.x)", "a"),
 ("+", "def w (p : P) (o : Buf) : UInt64 × Buf := (p.x + bsize o, bpush o p.y)\ndef w2 (p : P) (o : Buf) : Buf := let (a, u) := w p o; bpush u a", "let o := w2 p (w2 r.p bnew); bget o 1 * 7 + bget o 3"),
 ("+", "def w (n : Nat) (r : R) (o : Buf) : UInt64 × Buf :=\n  match n with\n  | 0 => (r.z, o)\n  | k + 1 => if r.p.x ≤ r.z then w k { r with z := r.z - 1 } (bpush o r.z) else (bsize o, bset o 0 r.p.y)", "let (c, o) := w 9 { r with z := 12 } bnew; if bsize o = 0 then c else c * 100 + bget o 0"),
 ("+", "def g (o : Buf) (p : P) : UInt64 := if p.x < bsize o then bget o p.x else p.y\ndef w (p : P) (o : Buf) : Buf := let v := g o p; bset o 0 v", "let o := w p (bpush (bpush bnew 9) 8); bget o 0"),
]
C = [(s[0], f"c{i}", F(s[2:])) for i, s in enumerate(COND)] + [(a, f"l{i}", L(d, e)) for i, (a, d, e) in enumerate(LOOP)] + [(a, f"b{i}", L(d, e)) for i, (a, d, e) in enumerate(BUF)]
if __name__ == "__main__":
    v = chk.run(chk.S + "/combo", [(n, s) for _, n, s in C]); bad = [(n, v[n]) for a, n, _ in C if a == "+" and v[n] != "ACCEPT"]
    print(len(C), "programs,", sum(x == "ACCEPT" for x in v.values()), "accepted"); assert not bad, bad
