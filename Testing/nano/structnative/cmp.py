"""cmp.py : every comparison with a structure's fields, structures and literals on both sides, alone, negated, joined and nested; `>` reaches the types stage as a word of its own.
Accepted by nano => Lean accepts, with the same values.  Test glue."""
import grid
H = "structure S where\n  x : UInt64\n  y : UInt64\ndef k (y : UInt64) : UInt64 := y + 5\ndef sw (p : S) : S := ⟨p.y, p.x⟩\n"
OP = [">", "<", ">=", "<=", "==", "!=", "=", "≠", "≤", "≥"]
OPD = ["p.x", "p.y", "a", "3", "(p.x + 1)", "k p.y", "p", "(let q := sw p; q.x)"]
F = {"plain": "if A O B then 1 else 2", "swapped": "if B O A then p.x else p.y", "not": "if !(A O B) then 1 else 2", "and": "if A O B && p.x < 9 then 1 else 2", "or": "if p.y > 2 || A O B then 1 else 2",
     "in a field": "(let q : S := ⟨if A O B then 1 else 2, 7⟩; q.x)", "struct result": "(let q : S := if A O B then p else sw p; q.x)", "nested": "if A O B then if p.x > p.y then 1 else 2 else if B O A then 3 else 4",
     "argument": "k (if A O B then p.x else 0)", "paren": "if (A O B) then 1 else 2"}
IT = [(f, o, a, b) for f in F for o in OP for a in OPD for b in OPD if a != "3" or b != "3"]
def text(f, o, a, b): return H + "def f (p : S) (a : UInt64) : UInt64 := " + F[f].replace("A", a).replace("B", b).replace("O", o) + "\ndef m (x : List UInt8) : List UInt8 := put [] (f ⟨rd x 0, rd x 1⟩ (rd x 1))\n"
if __name__ == "__main__": grid.main(IT, text, "cmp", ("form", "op", "left", "right"), len(H))
