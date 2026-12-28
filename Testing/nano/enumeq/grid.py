#!/usr/bin/env python3
"""grid.py CHECK DIR : every combination of declaration x left x operator x right x place with `==` on enums, against Lean: nano accepts => Lean accepts, with the same results.  Exit 1 otherwise.  EVERY=n: every n-th."""
import itertools, os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + "/../enumnative"]
import both
D = ["", "  deriving BEq", "  deriving DecidableEq", "deriving Repr, BEq, DecidableEq", "  deriving Repr,\n    Inhabited", "  deriving BEq, Inhabited, BEq"]
V = ["F a", "c", ".red", "C.green", "(F (b + 1))", "(if a < b then .red else c)", "(if a < b then F b else c)", "(match b with | 1 => c | _ => .blue)", "a", "O b", "D.on", "p.c", "(a < b)", "true"]
O = ["==", "!=", "=", "≠", "<"]
P = ["if {t} then 1 else 2", "if {t} && a < 3 then 1 else 2", "if b < 5 ∧ {t} then 1 else 2", "let q : Bool := {t}; if q then 1 else 2", "let q := {t}; if q then 1 else 2", "sh ({t})", "if !({t}) then 1 else 2", "match F b with | .red => (if {t} then 1 else 2) | _ => 3"]
T = lambda d, l, o, r, p: (f"inductive C where\n  | red | green | blue\n{d}\ninductive D where | on | off deriving DecidableEq\nstructure S where\n  x : UInt64\n  c : C\ndef F (y : UInt64) : C := if y % 3 == 0 then .red else if y % 3 == 1 then .green else .blue\n"
  "def O (y : UInt64) : D := if y < 3 then .on else .off\ndef sh (p : Bool) : UInt64 := if p then 1 else 2\n" f"def g (a b : UInt64) (c : C) (p : S) : UInt64 := {p.replace('{t}', f'{l} {o} {r}')}\n"
  "def m (x : List UInt8) : List UInt8 := let p : S := ⟨3, F (rd x 1)⟩; put [] (g (rd x 0) (rd x 1) (F (rd x 0 + rd x 1)) p)\n")
if __name__ == "__main__":
    CH, W = map(os.path.abspath, sys.argv[1:3]); N = [T(*z) for z in itertools.product(D, V, O, V, P)][::int(os.environ.get("EVERY", 1))]
    X, Y = both.report(N, both.run(CH, W, N)); sys.exit(1 if X or Y else 0)
