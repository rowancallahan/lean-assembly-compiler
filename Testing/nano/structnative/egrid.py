"""egrid.py [STEP] : enums in every combination of scrutinee x arms x place x later use.  Accepted by nano => Lean accepts the program and nano's text of it,
and both give the same results.  Exit 1 on a finding.  `C` and `D` share the constructor `red` at different places, so `.red` alone does not say which is meant.
S has the ways to write a value of `C`; those with `.red` hidden inside (call argument, `if`, match, parentheses, typed let) are what Lean may postpone.
A new form of a value adds a row to S, a new place one to P.  Run build.sh first.  Test glue, proves nothing."""
import grid
S = ["c", "(c)", "g b", "g (b + 1)", "g (3 - 5)", "s.c", "C.red", ".red", "(.red)", "(.red : C)", "(C.red)", "n c", "n .red", "n C.red", "n (.red)", "n (n .red)", "n (if b < 3 then .red else .blu)",
     "if b < 3 then C.red else C.blu", "if b < 3 then .red else C.blu", "if b < 3 then C.red else .blu", "if b < 3 then .red else .blu", "(if b < 3 then .red else C.blu)", "(if b < 3 then .red else .blu)",
     "(if b < 3 then c else .red)", "(if b < 3 then .red else c)", "(if b < 3 then (if b < 1 then .red else c) else C.gre)", "(if b < 3 then g (b + 1) else .red)",
     "(match b with | 1 => C.red | _ => c)", "(match b with | 1 => .red | _ => c)", "(match b with | 1 => c | _ => .red)", "(match c with | .red => .blu | .gre => C.red | .blu => .red)", "(match c with | .red => C.blu | _ => c)",
     "(match b + 1 with | 1 => C.red | _ => c)", "(let z := C.red; z)", "(let z : C := .red; z)", "(let z : C := if b < 3 then .red else .blu; z)", "(let z : C := match b + 1 with | 1 => .red | _ => c; z)", "(let z := .red; z)", "(let z := c; z)",
     "(let z := b + 1; if z < 3 then .red else c)", "(let z := b + 1; g z)", "(b |> g)", "(c |> n)", "(.red |> n)", "D.red", "n2 c", "b", "0", "s"]
A = {"all": "| .red => {0} | .gre => {1} | .blu => {2}", "full": "| C.red => {0} | C.gre => {1} | C.blu => {2}", "perm": "| .blu => {0} | C.red => {1} | .gre => {2}", "wild": "| .gre => {0} | _ => {1}", "or": "| .red | .blu => {0} | .gre => {1}",
     "orw": "| .red | C.gre => {0} | _ => {1}", "var": "| .red => {0} | w => n3 w", "miss": "| .red => {0} | .blu => {1}", "twice": "| .red => {0} | .red => {1} | _ => {2}", "extra": "| .red => {0} | .gre => {1} | .blu => {2} | _ => {0}",
     "other": "| .red => {0} | .yel => {1} | _ => {2}", "D": "| D.red => {0} | _ => {1}", "num": "| 0 => {0} | _ => {1}", "nodot": "| red => {0} | _ => {1}", "wfirst": "| _ => {0}", "blk": "| .red => (let q := 3; q - {0}) | .gre => if {1} < 5 then 1 else 2 | .blu => {2} <<< 60"}
R = [("1", "2", "3"), ("3 - 5", "b", "b + 1"), ("b", "3 - 5", "(b <<< 3)"), ("if b < 3 then 3 - 5 else 1", "k", "s.x")]
P = {"typed": "let v : UInt64 := {m}; {u}", "untyped": "let v := {m}; {u}", "paren": "let v := ({m}) - 3; {u}", "result": "{m}", "arg": "let v := h ({m}); {u}", "field": "let p := T.mk c ({m}); let v := p.x; {u}", "anon": "let p : T := ⟨c, ({m})⟩; let v := p.x; {u}",
     "scrlet": "let z := {s}; let v : UInt64 := match z with {a}; {u}", "scrty": "let z : C := {s}; let v : UInt64 := match z with {a}; {u}", "scrfld": "let p := T.mk ({s}) 5; let v : UInt64 := match p.c with {a}; {u}", "loop": "lo 3 b c s",
     "eq1": "let v : UInt64 := if {s} == C.red then {r} else 7; {u}", "eq2": "let v : UInt64 := if C.gre == {s} then {r} else 7; {u}", "eq3": "let v : UInt64 := if ({s}) = .red then {r} else 7; {u}"}
U = {"sum": "v + 1", "cmp": "if 1 < v then 9 else b", "shift": "(v >>> 1) + (3 <<< v)", "match": "match v with | 1 => b | _ => 3 - 5", "prop": "if v = 3 - 5 ∨ b ≤ v then v else 0"}
H = """inductive C where
  | red | gre | blu
inductive D
  | yel
  | red
structure T where
  c : C
  x : UInt64
def g (a : UInt64) : C := if a < 2 then C.red else if a < 5 then C.gre else C.blu
def n (c : C) : C := match c with | .red => .gre | .gre => .blu | .blu => .red
def n2 (c : C) : D := match c with | C.red => .red | _ => .yel
def n3 (c : C) : UInt64 := match c with | .red => 10 | .gre => 20 | .blu => 30
def h (a : UInt64) : UInt64 := a * 3 + 1
"""
IT = [(s, a, p, u, (i + j) % 4) for i, s in enumerate(S) for j, a in enumerate(A) for p in P for u in U if not (p[:2] == "eq" and a != "all") and not (p in ("result", "loop") and u != "sum")]
def text(s, a, p, u, r):
    r = R[r]; m = f"match {s} with " + A[a].format(*r)
    lo = f"def lo (n0 : Nat) (b : UInt64) (c : C) (s : T) : UInt64 :=\n  match n0 with\n  | 0 => (let k := 5; {m})\n  | j + 1 => lo j (b + 1) ({s}) s\n" if p == "loop" else ""
    return H + lo + "def f (b : UInt64) (c : C) (s : T) : UInt64 := let k := 5; " + P[p].format(m=m, s=s, a=A[a].format(*r), u=U[u], r=r[0]) + \
        "\ndef m (i : List UInt8) : List UInt8 := put (put [] (f (rd i 0) (g (rd i 1)) (T.mk (g (rd i 2)) (rd i 0)))) (f 1 C.blu ⟨.red, 3⟩)\n"
if __name__ == "__main__":
    grid.main(IT, text, "egrid", ("scrutinee", "arms", "place", "use", "numbers"), len(H))
