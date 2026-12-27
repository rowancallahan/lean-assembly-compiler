import sys; import chk, egrid
H=egrid.H+"def tx (t : T) (a : UInt64) : UInt64 := t.x + a\n"; M="\ndef m (i : List UInt8) : List UInt8 := put [] (f (rd i 0) (g (rd i 1)) (T.mk (g (rd i 2)) (rd i 0)))\n"
D="def f (b : UInt64) (c : C) (s : T) : UInt64 := {}"
T="""match c with | .red => 1 | w => n3 w
match c with | .red => 1 | w => n3 (n w)
let v : UInt64 := match c with | .red => 1 | w => n3 w; v + 1
let v := h (match c with | .red => 1 | w => n3 w); v + 1
let z : C := n c; match z with | .red => b | .gre => 2 | .blu => 3
match n c with | .red => b | .gre | .blu => 3
match c with | .red | .gre | .blu => b
let p : T := { s with c := .red }; n3 p.c
let p := T.mk .blu 3; n3 p.c
let p : T := ⟨.blu, 3⟩; n3 p.c + p.x
n3 (T.mk .red 3).c
match s with | ⟨c, x⟩ => n3 c + x
let q := (if b < 3 then c else C.red); n3 q
let q : C := if b < 3 then .gre else .red; n3 q
match s.c with | .red => 1 | _ => b
match (n c) with | C.red => (match c with | .gre => 7 | _ => 8) | _ => b
match (g b) with | .red => (match b with | 3 => 1 | _ => 2) | .gre => b | .blu => 9
if n3 c = 10 ∧ b < 3 then 1 else 2
let ⟨a, y⟩ := s; y
c.1
n3 ⟨1⟩
n3 (C.mk 1)
n3 { c with }
c
n3 c.red
n3 C.yel
n3 .yel
n3 (n .red .gre)
n3 (n.red)
n3 (.red)
n3 D.red
match c with | .red => 1 | .gre => 2
match c with | red => 1 | .gre => 2
match b with | 1 => 2 | .red => 3
match c with | 0 => 1 | _ => 2
match c with | .red => 1 | .red => 3 | _ => 2
match c, b with | .red, 1 => 1 | _, _ => 2
match c with | .red => 1 | .gre => 2 | .blu => 3 | _ => 4
match c with | .red | _ => 1
match c with | _ | .red => 1
match c with | .red => match b with | 1 => 2 | _ => 3 | .gre => 1 | .blu => 4
match c with | .red => 1 | .gre => 2 | .blu => match b with | 1 => 2 | _ => 3
let d := match c with | .red => C.gre | x => n x; n3 d
let d : C := match c with | .red => .gre | x => n x; n3 d
c + 1
if c < 1 then 1 else 2
h c
n3 b
n3 0
n3 1
let c : UInt64 := .red; c
let c := .red; n3 c
let c := C.red; n3 c
let red := C.gre; n3 red
let C := b; C
n3 (if b < 3 then .red else c)
.red
n3 C.red + n3 (C.red)
(n3 C.red)
n3 .rec
n3 .mk
h .red
let p : T := .mk c 3; p.x
let p : T := .x; p.x
(n s.c |> n3) + (T.mk c 3).x + tx .x 3
n3 (C.red |> n)
b |> g |> n3""".split("\n")
X=[(f"e{i}",H+D.format(t)+M) for i,t in enumerate(T)]
P=lambda i,u="1": i+"\ndef f (c : C) : UInt64 := "+u+"\ndef m (i : List UInt8) : List UInt8 := put [] (f (if rd i 0 < 3 then .a else .b))\n"
DD=["inductive C where | a | b","inductive C | a | b","inductive C where\n| a\n| b","inductive C where\n  | a | b\n  | a","inductive C where\n  | a | b | rec","inductive C where\n  | a | b | mk","inductive C where\n  | a | b | ctorElim","inductive C where\n  | a | b | match","inductive C where\n  | a | b | ofNat | below | elim",
 "/-- doc -/\ninductive C where\n  | a | b","inductive C where\n  | a | b | c","inductive C where\n  | a | b | C","inductive C : Type where\n  | a | b","inductive C where\n  | a (x : UInt64) | b","inductive C where\n  | a | b | c.d","structure C where\n  x : UInt64\ninductive C where\n  | a | b","def C : UInt64 := 3\ninductive C where\n  | a | b",
 "inductive C where\n  | a | b\ninductive D where\n  | b | a","inductive C where\n  | a | b\ninductive C where\n  | a | b","inductive C where\n  | a | b\ndef C.a : UInt64 := 3","inductive C where\n  | a | b\ndef C.d : UInt64 := 3","inductive C where\n  | a | b\ndef a : UInt64 := 3\ndef b : UInt64 := 3","inductive Bool where\n  | a | b","inductive Nat2 where\n  | a | b\ninductive C where\n  | a | b", "inductive C where\n  | a\n  | b\n def z : UInt64 := 3","inductive C where\n  | a\n | b","inductive C where\n    | a\n  | b","inductive C where"]
X+=[(f"d{i}",P(d,"match c with | .a => 5 | _ => 7")) for i,d in enumerate(DD)]
names={**{f"e{i}":t for i,t in enumerate(T)},**{f"d{i}":t for i,t in enumerate(DD)}}
import io,contextlib,re
b=io.StringIO()
try:
    with contextlib.redirect_stdout(b): v=chk.run(chk.S+"/hand",X)
finally:
    for l in b.getvalue().split("\n"):
        m=re.match(r"(narrow|BAD) (\S+) (.*)",l); print(m[1],m[2],repr(names[m[2]]),m[3][:300]) if m else print(l[:160])
