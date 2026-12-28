#!/usr/bin/env python3
"""mix.py CHECK DIR : enums and `Bool` together with the short forms of structures (`p.1`, `(f a).x`, `match p with | ⟨a, b⟩`) and with a loop counter at any place, against Lean.
ACC: both accept, same results; REJ: Lean refuses, nano too, or (1) nano alone.  Exit 1 when a verdict differs."""
import os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.append(H + "/../enumnative")
import both
from cases import G, M, F, I, DE
S = "structure S where\n  x : UInt64\n  c : C\n  p : Bool\ndef MS (y : UInt64) : S := ⟨y + 1, F y, y < 4⟩\ndef hc (c : C) : UInt64 := match c with | .red => 5 | .green => 6 | .blue => 8\n"
P = I(DE) + F + S; e = lambda b, d="": P + d + G(b) + M
ACC = {
 ".1 .2 .3": e("let q := MS a; if q.3 then q.1 else hc q.2"), ".2 ==": e("let q := MS a; if q.2 == .red then 1 else 2"), "(f a).p": e("if (MS a).p then 1 else 2"), "(f a).c": e("hc (MS (a + b)).c"), "(f a).c ==": e("if (MS a).c == F b then 1 else 2"), "!(f a).p": e("if !(MS a).p then 1 else 2"),
 "(f a).p &&": e("if (MS a).p && b < 3 then 1 else 2"), "arg (f a).p": e("sh (MS a).p", "def sh (p : Bool) : UInt64 := if p then 1 else 2\n"), "let (f a).p": e("let t : Bool := (MS a).p; if t then 1 else 2"), "pattern": e("match MS a with | ⟨u, v, w⟩ => if w then u else hc v"), "pattern _": e("match MS a with | ⟨_, v, w⟩ => if w && v == .red then 1 else 2"),
 "pattern ==": e("match MS a with | ⟨u, v, _⟩ => if v == F b then u else 0"), "param pattern": e("k (MS a)", "def k (s : S) : UInt64 := match s with | ⟨u, v, w⟩ => if w then u else hc v\n"),
 "counter last": e("k a true 4", "def k (s : UInt64) (p : Bool) (n : Nat) : UInt64 := match n with | 0 => if p then s else 0 | j + 1 => k (s + 2) (!p) j\n"), "counter middle": e("k (F a) 4 b", "def k : C → Nat → UInt64 → UInt64\n  | c, 0, s => if c == .red then s else hc c\n  | c, n + 1, s => k (F (hc c)) n (s + 1)\n"),
 "own dots": e("let c : C := .red; let q := MS a; if q.c == c then 1 else 2"), "match (f a).c by let": e("let c := (MS a).c; match c with | .red => 1 | .green => 2 | .blue => 3"), "deriving next to structure": "structure T where\n  x : UInt64\n  y : UInt64\n" + e("let q : T := ⟨a, b⟩; if q.2 == 1 then q.1 else 0"),
}
REJ = {".1 of an enum": (0, e("(F a).1")), ".1 of c": (0, e("let c := F a; c.1")), ".4": (0, e("let q := MS a; q.4")), "Bool.1": (0, e("(MS a).p.1")), "pattern on enum": (0, e("match F a with | ⟨u⟩ => 1")), "pattern true": (0, e("match MS a with | ⟨u, v, true⟩ => 1")), "pattern .red": (0, e("match MS a with | ⟨u, .red, w⟩ => 1")),
 "pattern short": (0, e("match MS a with | ⟨u, v⟩ => 1")), "(f a).red": (0, e("(MS a).red")), "(a).red": (0, e("(a).red")), ") .x": (0, e("(MS a) .x")), "(f a).p as number": (0, e("(MS a).p + 1")), "(f a).x as cond": (0, e("if (MS a).x then 1 else 2")), "(f a).c == number": (0, e("if (MS a).c == 1 then 1 else 2")), "f .1": (0, e("hc .1")), "Buf for .1": (0, e("let z := bpush bnew a; let q : S := ⟨z, .red, true⟩; hc q.2"))}
if __name__ == "__main__":
    CH, W = map(os.path.abspath, sys.argv[1:3]); N = [("ACC", k, 1, t) for k, t in ACC.items()] + [("REJ", k, l, t) for k, (l, t) in REJ.items()]
    R = both.run(CH, W, [t for *_, t in N]); bad = 0
    for (kind, k, want, t), (l, v) in zip(N, R):
        n = v.startswith("ok"); same = not n or l == v[5:]
        if n != (kind == "ACC") or (l is not None) != bool(want) or not same: bad += 1; print(f"  {kind} {k}: Lean {l}, nano {v[:80]}{'' if same else '  WRONG'}")
    print(f"enumeq/mix: {len(ACC)} accepted, {len(REJ)} refused, {bad} differ"); sys.exit(1 if bad else 0)
