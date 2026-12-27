#!/usr/bin/env python3
"""names.py CHECK DIR : every place that binds a local name, with names that also mean something else (the enum, its constructor, `Bool`, `true`, a structure, a field, a function), and a use of the enum
after it.  Exit 1 on a program nano accepts and Lean refuses, or with another value."""
import os, sys
import both
P = "inductive C where\n  | red | green | blue\nstructure S where\n  x : UInt64\n  c : C\ndef k (y : UInt64) : UInt64 := y + 5\n"
M = "def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n"
NAMES = ["C", "red", "S", "x", "c", "k", "Bool", "true", "false", "UInt64", "Nat", "mk", "q"]
# what follows the binder: N = the name; `a` is a number from outside
USES = ["a", "N", "(let c : C := .red; match c with | .red => 1 | _ => 2)", "(let c : C := C.green; match c with | C.red => 1 | _ => 2)", "(match (⟨a, .blue⟩ : S).c with | .blue => 4 | _ => 2)", "k a", "(let r : S := { x := a, c := .red }; r.x)"]
G = "def g (a b : UInt64) : UInt64 := "
PLACES = {
 "let": G + "let N := b; E\n", "typed let": G + "let N : UInt64 := b; E\n", "enum let": G + "let N : C := .red; E\n", "struct let": G + "let N : S := ⟨b, .red⟩; E\n",
 "param": "def h (N a : UInt64) : UInt64 := E\n" + G + "h b a\n", "enum param": "def h (N : C) (a : UInt64) : UInt64 := E\n" + G + "h .red a\n",
 "tuple": G + "let (N, z) := (b, a); E\n", "tuple 2": G + "let (z, N) := (b, a); E\n", "match var": G + "match b with | 1 => 2 | N => E\n", "pair var": G + "match b, a with | 1, 2 => 2 | N, _ => E\n",
 "enum match var": "def h (d : C) (a : UInt64) : UInt64 := match d with | .red => 7 | N => E\n" + G + "h .green a + b\n",
 "pred": "def l : Nat → UInt64 → UInt64\n  | 0, a => a\n  | N + 1, a => E\n" + G + "l 3 a + b\n", "equation": "def l : Nat → UInt64 → UInt64\n  | 0, N => let a := N; E\n  | n + 1, a => l n (a + 1)\n" + G + "l 3 a + b\n",
 "counter": "def l (N : Nat) (a : UInt64) : UInt64 := match N with | 0 => E | p + 1 => l p (a + 1)\n" + G + "l 3 a + b\n",
 "counter pred": "def l (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | N + 1 => E\n" + G + "l 3 a + b\n",
 # the types written after the binder
 "param, enum type": "def h (N : UInt64) (d : C) (a : UInt64) : UInt64 := E\n" + G + "h b .red a\n", "param, struct type": "def h (N : UInt64) (d : S) (a : UInt64) : UInt64 := E\n" + G + "h b ⟨1, .red⟩ a\n",
 "param, enum result": "def h (N : UInt64) (a : UInt64) : C := if E < 9 then .red else .blue\n" + G + "match h b a with | .red => 1 | _ => 2\n",
 "counter, enum type": "def l (N : Nat) (d : C) (a : UInt64) : UInt64 := match N with | 0 => E | p + 1 => l p d (a + 1)\n" + G + "l 3 .red a + b\n",
 "counter, struct type": "def l (N : Nat) (d : S) (a : UInt64) : UInt64 := match N with | 0 => E | p + 1 => l p d (a + 1)\n" + G + "l 3 ⟨1, .red⟩ a + b\n",
 "counter, enum result": "def l (N : Nat) (a : UInt64) : C := match N with | 0 => .red | p + 1 => l p (a + 1)\n" + G + "match l 3 a with | .red => 1 | _ => 2\n",
 "counter, number type": "def l (N : Nat) (a : UInt64) : UInt64 := match N with | 0 => a | p + 1 => l p (a + 1)\n" + G + "l 3 a + b\n",
 "fun": "def h : UInt64 → UInt64 → UInt64 := fun N a => E\n" + G + "h b a\n", "def": "def N (a : UInt64) : UInt64 := E\n" + G + "N a + b\n",
}
if __name__ == "__main__":
    CH, W = map(os.path.abspath, sys.argv[1:3])
    K = [(p, n, u) for p in PLACES for n in NAMES for u in USES]
    import re
    sub = lambda t, n: re.sub(r"\bN\b", n, t)
    T = [P + sub(PLACES[p].replace("E", u), n) + M for p, n, u in K]
    R = both.run(CH, W, T); w, x = both.report(T, R)
    ok = {(p) for (p, _, _), (_, v) in zip(K, R) if v.startswith("ok")}; print("  no accepted program:", sorted(set(PLACES) - ok))
    for i in w + x: print("  ", K[i])
    sys.exit(1 if w or x else 0)
