"""`(f a).x`: a field of a result, 87 hand texts: nano accepts => Lean accepts, with the same values.  Run build.sh first.  Test glue."""
import chk, collections
H="structure P where\n  x : UInt64\n  y : UInt64\nstructure R where\n  p : P\n  z : UInt64\nstructure Q where\n  x : UInt64\n  y : UInt64\ndef k0 : P := ⟨3, 4⟩\ndef mk (a : UInt64) : P := ⟨a, 2⟩\ndef mk2 (a b : UInt64) : P := ⟨a, b⟩\ndef mq (a : UInt64) : Q := ⟨a, 2⟩\ndef mr (a : UInt64) : R := ⟨mk a, 2⟩\ndef idp (p : P) : P := p\ndef h (a : UInt64) : UInt64 := a * 3 + 1\ndef lp : Nat → UInt64 → P\n  | 0, a => ⟨a, 9⟩\n  | n + 1, a => lp n (a * 3)\ndef lq : Nat → UInt64 → P → UInt64\n  | 0, a, p => p.x + a\n  | n + 1, a, p => lq n (idp p).y (mr a).p\n"
F="def f (p : P) (r : R) (a : UInt64) : UInt64 := {}\ndef m (x : List UInt8) : List UInt8 := put [] (f (mk (rd x 0)) (mr 2) (rd x 1))\n"
C="""(mk a).x
(mk a).y + (mk 3).x
(mk (mk a).x).y
(mk2 (mk a).x (mk a).y).x
(mk2 (3 - 5) a).x
(idp (mr a).p).x
(mr a).z
let q := (mr a).p; q.x + q.y
let q : P := (mr a).p; q.x + q.y
let q : Q := (mr a).p; q.x + q.y
(P.mk 3 a).x
(P.mk (3 - 5) a).x
(P.mk (3 - 5) a).x + 1
let z := (P.mk (3 - 5) a).x; z - 9
let z := (P.mk (3 - 5) a).x - 9; z
let z : UInt64 := (P.mk (3 - 5) a).x - 9; z
(R.mk (mk a) 3).z
idp (R.mk (mk a) 3).p |>.x
(idp (R.mk (mk a) 3).p).x
(k0).x
(p).x
(r.p).x
(k0).x + a
if (mk a).x < 3 then (mk a).y else (mr a).z
if (mk a).x == (mk 3).x && 3 < (mk a).x then 1 else 2
match (mk a).x with | 3 => 1 | _ => (mk a).y
match (mk a).x + 1 with | 3 => 1 | w => w
match a, (mk a).x with | 3, 4 => 1 | _, _ => 7
(mk a).x |> h
a |> fun z => (mk z).x
h (mk a).x
h (mk a).x + 1
h ((mk a).x)
h <| (mk a).x
(mk a).x + 3 * (mk a).y - 5
max (mk a).x (mk a).y
min 3 (mk a).y
UInt64.add (mk a).x 3
~~~ (mk a).x
~~~(mk a).x
-(mk a).x
(mk a).x <<< 3 >>> (mk 1).x
(lp 3 a).x
(lp 3 a).x + (lp 0 a).y
(lp a.toNat a).x
(mq a).x
let q := (mk a).x; q
let q : UInt64 := (mk a).x; q
let q : P := { p with x := (mk a).x }; q.x + q.y
let q : P := ⟨(mk a).x, (mk a).y⟩; q.x + q.y
let q : P := ⟨(P.mk 3 a).x, (P.mk a (3 - 5)).y⟩; q.x + q.y
let q := P.mk (P.mk 3 a).x (P.mk a (3 - 5)).y; q.x - q.y
(P.mk (let z := 3; z - 5) a).x
let w := (P.mk (let z := 3; z - 5) a).x; w - 1
(P.mk (match a with | 3 => 3 - 5 | _ => 1) a).x
(mk a) .x
(mk a). x
(mk a).w
(mk a).x.y
(mr a).p.x
(mk a).1
(mk a).mk
(h a).x
(a).x
(a + 1).x
(let q := mk a; q).x
(if a < 3 then p else p).x
(mk).x
(mk a a).x
(nope a).x
(P.mk a).x
(Z.mk a a).x
let mk := p; (mk).x
let mk := mq a; (mk).x
let h := p; (h).x
((mk a)).x
((mk a).x)
(3).x
(mk a).x a
(mq (mk a).y).y + (mr (h (mk a).x)).z
((mr a).p).x""".split("\n")
X=[(str(i),H+F.format(c)) for i,c in enumerate(C)]
X+=[("lq",H+F.format("lq 5 a p")),("ns","namespace N\n"+H+"end N\nopen N in\n"+F.format("(mk a).x")),("un","structure P where\n  x : UInt64\n  y : UInt64\ndef m (x : List UInt8) : List UInt8 := put [] (3).x\n"),
 ("three","structure P where\n  x : UInt64\n  y : UInt64\n  z : UInt64\ndef mk (a : UInt64) : P := ⟨a, a + 1, 3⟩\ndef m (x : List UInt8) : List UInt8 := put (put [] (mk (rd x 0)).z) (mk 5).y\n"),
 ("one","structure P where\n  x : UInt64\ndef mk (a : UInt64) : P := ⟨a⟩\ndef m (x : List UInt8) : List UInt8 := put [] (mk (rd x 0)).x\n"),
 ("par2","structure P where\n  x : UInt64\n  y : UInt64\ndef mk (P' : P) (y : UInt64) : P := ⟨y, P'.x⟩\ndef m (x : List UInt8) : List UInt8 := put [] (mk ⟨3,4⟩ 5).y\n")]
if __name__=="__main__":
    r=chk.run(chk.S+"/proj",X); assert list(r.values()).count("ACCEPT")>=52   # nano must not get narrower unnoticed
