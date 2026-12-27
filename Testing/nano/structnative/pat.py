"""`match p with | ⟨a, b⟩ => …`: 73 hand texts: nano accepts => Lean accepts, with the same values.  Run build.sh first.  Test glue."""
import chk, proj
H=proj.H+"structure T3 where\n  x : UInt64\n  y : UInt64\n  z : UInt64\ndef m3 (a : UInt64) : T3 := ⟨a, a + 1, 3⟩\nstructure O1 where\n  x : UInt64\ndef m1 (a : UInt64) : O1 := ⟨a⟩\n"; F=proj.F
C="""match p with | ⟨b, c⟩ => b + c * 3
match p with | ⟨a, c⟩ => a + c * 3
match p with | ⟨p, c⟩ => p + c * 3
match p with | ⟨c, p⟩ => p + c * 3
match p with | ⟨b, _⟩ => b
match p with | ⟨_, b⟩ => b
match p with | ⟨_, _⟩ => 3
match p with | ⟨b, b⟩ => b
match p with | ⟨b⟩ => 3
match p with | ⟨b, c, d⟩ => b
match r with | ⟨q, d⟩ => q.x + d
match r with | ⟨p, r⟩ => p.x + r + p.y
match r with | ⟨b, c, d⟩ => b
match r with | ⟨⟨b, c⟩, d⟩ => b
match m3 a with | ⟨b, c, d⟩ => b * 100 + c * 10 + d
match m3 a with | ⟨b, c⟩ => b
match m3 a with | ⟨b, c, d, e⟩ => b
match m1 a with | ⟨b⟩ => b + 1
match mk a with | ⟨b, c⟩ => b + c
match (mk a) with | ⟨b, c⟩ => b + c
match r.p with | ⟨b, c⟩ => b + c
match r.1 with | ⟨b, c⟩ => b + c
match (mr a).p with | ⟨b, c⟩ => b + c
match P.mk 3 a with | ⟨b, c⟩ => b + c
match P.mk (3 - 5) a with | ⟨b, c⟩ => b + c
let z := match P.mk (3 - 5) a with | ⟨b, c⟩ => b + c; z + 1
let z := match P.mk (3 - 5) a with | ⟨b, c⟩ => b - 9; z + 1
let z := match p with | ⟨b, c⟩ => 3 - 5; if z < 4 then 1 else 2
let z := match p with | ⟨b, c⟩ => b + 3 - 5; if z < 4 then 1 else 2
let z := match p with | ⟨b, c⟩ => c; if z < 4 then 1 else 2
let z : UInt64 := match p with | ⟨b, c⟩ => 3 - 5; if z < 4 then 1 else 2
let z := match p with | ⟨b, c⟩ => P.mk c b; z.x - z.y
let z : P := match p with | ⟨b, c⟩ => ⟨c, b⟩; z.x - z.y
(match p with | ⟨b, c⟩ => b + c) + 1
h (match p with | ⟨b, c⟩ => b + c)
match p with | ⟨b, c⟩ => match r with | ⟨p, d⟩ => p.x + b + d + c
match p with | ⟨b, c⟩ => match b with | 3 => c | _ => b
match a with | 3 => match p with | ⟨b, c⟩ => b | _ => 5
match a with | 3 => (match p with | ⟨b, c⟩ => b) | _ => 5
match p with | ⟨b, c⟩ => b | _ => 3
match p with | _ => 3 | ⟨b, c⟩ => b
match p with | ⟨3, c⟩ => 3
match p with | ⟨b, c⟩ => if b < c then b else c
if a < 3 then match p with | ⟨b, c⟩ => b else 3
match if a < 3 then p else mk a with | ⟨b, c⟩ => b * 2 + c
match (if a < 3 then p else mk a) with | ⟨b, c⟩ => b * 2 + c
match (let q := mk a; q) with | ⟨b, c⟩ => b * 2 + c
match ⟨a, a⟩ with | ⟨b, c⟩ => b
match { p with x := 3 } with | ⟨b, c⟩ => b
match a with | ⟨b, c⟩ => b
match a with | ⟨b⟩ => b
match p with | ⟨p.x, c⟩ => 3
match p with | ⟨b, c⟩ => b + c + a
match p, r with | ⟨b, c⟩, ⟨d, e⟩ => b
match lp 3 a with | ⟨b, c⟩ => b - c
match p with | ⟨b, c,⟩ => b
match p with | ⟨⟩ => 3
match p with | (b, c) => 3
match p with | ⟨h, mk⟩ => h + mk
match p with | ⟨if', c⟩ => c
match p with | ⟨x, y⟩ => x - y
match p with | P.mk b c => b + c
match p with | .mk b c => b + c
match mq a with | ⟨b, c⟩ => let q : P := ⟨b, c⟩; q.x - q.y
match idp p with | ⟨b, c⟩ => idp ⟨c, b⟩ |> fun q => q.x
let ⟨b, c⟩ := p; b + c""".split("\n")
X=[(str(i),H+F.format(c)) for i,c in enumerate(C)]
X+=[("eq",H+"def e : P → UInt64\n  | ⟨a, b⟩ => a * 3 + b\n"+F.format("e p")),("eq2",H+"def e : P → UInt64 → UInt64\n  | ⟨a, b⟩, c => a * 3 + b\n"+F.format("e p a")),("eq3",H+"def e : R → UInt64 := fun r => match r with\n  | ⟨a, b⟩ => a.x * 3 + b\n"+F.format("e r")),
("eq4",H+"def e : P → UInt64 := fun ⟨a, b⟩ => a * 3 + b\n"+F.format("e p")),("fuel",H+"def e : Nat → P → UInt64\n  | 0, p => match p with | ⟨a, b⟩ => a - b\n  | n + 1, p => match p with\n    | ⟨a, b⟩ => e n ⟨b, a⟩\n"+F.format("e 3 p")),
("nine","structure P where\n"+"".join(f"  x{i} : UInt64\n" for i in range(9))+"def g (p : P) : UInt64 := match p with | ⟨a, b, c, d, e, f, g, h, i⟩ => a + b * 2 + c * 3 + d * 5 + e * 7 + f * 11 + g * 13 + h * 17 + i * 23\ndef m (x : List UInt8) : List UInt8 := put [] (g ⟨rd x 0, 1, 2, 3, rd x 1, 5, 6, 7, 8⟩)\n"),
("ten","structure P where\n"+"".join(f"  x{i} : UInt64\n" for i in range(10))+"def g (p : P) : UInt64 := match p with | ⟨a, b, c, d, e, f, g, h, i, j⟩ => a + j\ndef m (x : List UInt8) : List UInt8 := put [] (g ⟨rd x 0, 1, 2, 3, rd x 1, 5, 6, 7, 8, 9⟩)\n")]
if __name__=="__main__":
    r=chk.run(chk.S+"/pat",X); assert list(r.values()).count("ACCEPT")>=34   # nano must not get narrower unnoticed
