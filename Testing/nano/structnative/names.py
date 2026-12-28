"""names.py [STEP] : a local that is named like a structure, a field, a def, … in every place that binds a name, and a use of that structure after it.  Accepted by nano
=> Lean accepts, before and after lowering, with the same values.  A stage that drops a name from the text must refuse it itself: the types stage no longer sees it
(the counter of `match n with | 0 => … | k + 1 => …` was such a hole).  A new way to bind a name adds a row to P.  From Testing/nano/enumnative/names.py.  Test glue."""
import re, grid
H = "structure S where\n  x : UInt64\n  y : UInt64\nstructure R where\n  s : S\n  z : UInt64\ndef k (y : UInt64) : UInt64 := y + 5\ndef g (y : UInt64) : S := ⟨y, 5⟩\n"
N = ["S", "R", "x", "s", "k", "g", "mk", "f", "l", "m", "UInt64", "Nat", "true", "none", "some", "rfl", "q", "B"]
U = ["a", "N", "(let r : S := { x := a, y := 1 }; r.x)", "(let r := S.mk a 2; r.y)", "(let r : S := ⟨a, 2⟩; r.x)", "(let r : R := ⟨⟨a, 1⟩, 2⟩; r.s.x)", "k a", "(let r : S := ⟨a, 2⟩; let t : S := { r with y := 3 }; t.y)", "(g a).x", "(S.mk a 3).y", "(match g a with | ⟨c, d⟩ => c - d)", "(let r := g a; r.2)"]
G = "def f (a b : UInt64) : UInt64 := "
P = {
 "let": G + "let N := b; E", "typed let": G + "let N : UInt64 := b; E", "struct let": G + "let N : S := ⟨b, 1⟩; E", "param": "def h (N a : UInt64) : UInt64 := E\n" + G + "h b a",
 "tuple": G + "let (N, z) := (b, a); E", "tuple 2": G + "let (z, N) := (b, a); E", "match var": G + "match b with | 1 => 2 | N => E", "pair var": G + "match b, a with | 1, 2 => 2 | N, _ => E",
 "pred": "def l : Nat → UInt64 → UInt64\n  | 0, a => a\n  | N + 1, a => E\n" + G + "l 3 a + b", "equation": "def l : Nat → UInt64 → UInt64\n  | 0, N => let a := N; E\n  | n + 1, a => l n (a + 1)\n" + G + "l 3 a + b",
 "struct state": "def l : Nat → S → UInt64 → UInt64\n  | 0, N, a => E\n  | n + 1, d, a => l n d (a + 1)\n" + G + "l 3 ⟨1, 2⟩ a + b",
 "counter": "def l (N : Nat) (a : UInt64) : UInt64 := match N with | 0 => E | p + 1 => l p (a + 1)\n" + G + "l 3 a + b", "counter step": "def l (N : Nat) (a : UInt64) : UInt64 := match N with | 0 => a | p + 1 => l p E\n" + G + "l 3 a + b",
 "counter pred": "def l (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => a | N + 1 => E\n" + G + "l 3 a + b", "counter = pred": "def l (N : Nat) (a : UInt64) : UInt64 := match N with | 0 => a | N + 1 => l N E\n" + G + "l 3 a + b",
 "counter, later type": "def l (N : Nat) (d : S) (a : UInt64) : UInt64 := match N with | 0 => E + d.x | p + 1 => l p d (a + 1)\n" + G + "l 3 ⟨1, 2⟩ a + b",
 "counter, later type 2": "def l (N : Nat) (a : UInt64) (d e : R) : UInt64 := match N with | 0 => a | p + 1 => l p (a + 1) e d\n" + G + "l 3 a ⟨⟨1, 2⟩, 3⟩ ⟨⟨1, 2⟩, 4⟩ + b",
 "counter, result": "def l (N : Nat) (a : UInt64) : S := match N with | 0 => ⟨a, 1⟩ | p + 1 => l p (a + 1)\n" + G + "let r := l 3 a; r.x + b", "counter, fun": "def l : Nat → UInt64 → UInt64 := fun N a => match N with | 0 => E | p + 1 => l p (a + 1)\n" + G + "l 3 a + b",
 "param, later type": "def h (N : UInt64) (d : S) (a : UInt64) : UInt64 := E\n" + G + "h b ⟨1, 2⟩ a", "param, result": "def h (N : UInt64) (a : UInt64) : S := ⟨E, 1⟩\n" + G + "let r := h b a; r.x",
 "fun": "def h : UInt64 → UInt64 → UInt64 := fun N a => E\n" + G + "h b a", "fun, struct": "def h : S → UInt64 → UInt64 := fun N a => E\n" + G + "h ⟨b, 1⟩ a", "pipe fun": G + "b |> fun N => E", "def": "def N (a : UInt64) : UInt64 := E\n" + G + "N a + b",
 "pattern": G + "match g b with | ⟨N, z⟩ => E", "pattern 2": G + "match g b with | ⟨_, N⟩ => E", "pattern type": G + "let N := b; match g N with | ⟨z, w⟩ => E",
 "def, no arg": "def N : UInt64 := 7\n" + G + "E", "later counter": "def l (a : UInt64) (N : Nat) : UInt64 := match N with | 0 => E | p + 1 => l (a + 1) p\n" + G + "l a 3 + b", "later counter step": "def l (a : UInt64) (N : Nat) : UInt64 := match N with | 0 => a | p + 1 => l E p\n" + G + "l a 3 + b",
 "later counter pred": "def l (a : UInt64) (n : Nat) : UInt64 := match n with | 0 => a | N + 1 => E\n" + G + "l a 3 + b", "later counter = pred": "def l (a : UInt64) (N : Nat) : UInt64 := match N with | 0 => a | N + 1 => l E N\n" + G + "l a 3 + b",
 "later counter, state": "def l (N : UInt64) (n : Nat) (a : UInt64) : UInt64 := match n with | 0 => E | p + 1 => l a p N\n" + G + "l b 3 a", "later counter, struct before": "def l (d : S) (N : Nat) (a : UInt64) : UInt64 := match N with | 0 => E + d.x | p + 1 => l d p (a + 1)\n" + G + "l ⟨1, 2⟩ 3 a + b",
 "later counter, struct after": "def l (a : UInt64) (N : Nat) (d : S) : UInt64 := match N with | 0 => E + d.x | p + 1 => l (a + 1) p d\n" + G + "l a 3 ⟨1, 2⟩ + b", "later counter, struct result": "def l (a : UInt64) (N : Nat) : S := match N with | 0 => ⟨a, 1⟩ | p + 1 => l (a + 1) p\n" + G + "let r := l a 3; r.x + b",
 "later pred": "def l : UInt64 → Nat → UInt64\n  | a, 0 => a\n  | a, N + 1 => E\n" + G + "l a 3 + b", "later equation": "def l : UInt64 → Nat → UInt64\n  | N, 0 => let a := N; E\n  | a, n + 1 => l (a + 1) n\n" + G + "l a 3 + b",
 "scope": "namespace N1\ndef l (N : Nat) (d : S) (a : UInt64) : UInt64 := match N with | 0 => a | p + 1 => l p d (a + 1)\nend N1\n" + G + "N1.l 3 ⟨1, 2⟩ a + b"}
B = "structure B where\n"
P |= {   # a field's name is a local in the types of the later fields
 "field": B + "  N : UInt64\n" + G + "let r : B := ⟨b⟩; r.N + E", "field, own type": B + "  N : S\n" + G + "let r : B := ⟨⟨b, 1⟩⟩; r.N.x + E", "field, later type": B + "  N : UInt64\n  c : S\n" + G + "let r : B := ⟨b, ⟨a, 1⟩⟩; r.c.x + r.N",
 "field, later R": B + "  N : UInt64\n  c : R\n" + G + "let r : B := ⟨b, ⟨⟨a, 1⟩, 2⟩⟩; r.c.s.x + r.N", "field, later number": B + "  N : R\n  c : UInt64\n" + G + "let r : B := ⟨⟨⟨a, 1⟩, 2⟩, b⟩; r.c + r.N.z",
 "field between": B + "  c : S\n  N : S\n  d : UInt64\n  e : S\n" + G + "let r : B := ⟨⟨a, 1⟩, ⟨a, 2⟩, b, ⟨a, 3⟩⟩; r.e.y + r.N.y", "field, unused": B + "  N : UInt64\n  c : S\n  d : R\n" + G + "a + b",
 "field before": B + "  c : S\n  d : R\n  N : UInt64\n" + G + "let r : B := ⟨⟨a, 1⟩, ⟨⟨a, 1⟩, 2⟩, b⟩; r.c.x + r.N"}
IT = [(n, p, u) for n in N for p in P for u in U if ("E" in P[p] or u == "a") and not (n in ("true", "none", "some", "rfl") and p == "later counter, state")]   # nano takes `(none : UInt64)` as Lean does, but the lowered clause has the pattern `none`, which Lean reads as a constructor
def text(n, p, u): return H + re.sub(r"\bN\b", n, re.sub(r"\bE\b", u, P[p])) + "\ndef m (x : List UInt8) : List UInt8 := put [] (f (rd x 0) (rd x 1))\n"
if __name__ == "__main__": grid.main(IT, text, "names", ("name", "place", "use"), len(H))
