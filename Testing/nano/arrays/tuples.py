#!/usr/bin/env python3
"""tuples.py CHECK W N SEED: step 1b of ARRAYS.md, enums, `Bool`, `Option` and structures inside a tuple type; rules against Lean, verdicts and values.  UNPROVEN test glue.
N right programs from a grammar of types, and N of them spoiled (parts swapped, dropped, doubled, another type in the head)."""
import collections,os,random,re,sys; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H+"/../lists"); import both
both.INP=[[],[1,2,3],[7,7,7],[200,3,9],[0,255,1]]
D="inductive C where | r | g | b\nstructure P where\n  a : UInt64\n  b : Bool\n"
EN="inductive C where | r | g | b\nderiving DecidableEq\n"
HAND={ # by hand

"bool pair":"def f (a : UInt64) : UInt64 × Bool := (a + 1, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"bool triple":"def f (a : UInt64) : UInt64 × UInt64 × Bool := (a, a + 1, true)\ndef m (x : List UInt8) : List UInt8 := let (p, q, r) := f (rd x 0); put (put [] (if r then p else 77)) q\n",
"bool first":"def f (a : UInt64) : Bool × UInt64 := (a == 2, a + 5)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if p then q else 9)\n",
"bool twice":"def f (a : UInt64) : Bool × Bool := (a < 5, a < 2)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if p then (if q then 1 else 2) else 3)\n",
"bytes and bool":"def f (x : List UInt8) (a : UInt64) : List UInt8 × Bool := (put [] a, a < 5)\ndef m (x : List UInt8) : List UInt8 := let (o, q) := f x (rd x 0); put o (if q then 1 else 2)\n",
"buf bytes bool":"def f (b : Buf) (o : List UInt8) (a : UInt64) : Buf × List UInt8 × Bool := (bpush b a, put o (a + 1), a < 5)\ndef m (x : List UInt8) : List UInt8 := let (b, o, q) := f bnew [] (rd x 0); put (put o (bget b 0)) (if q then 1 else 2)\n",
"loop result":"def f : Nat → UInt64 → Buf → Buf × UInt64 × Bool\n  | 0, i, b => (b, i, false)\n  | n + 1, i, b => if i < 4 then f n (i + 1) (bpush b (i * i)) else (b, i, true)\ndef m (x : List UInt8) : List UInt8 := let (b, i, q) := f 9 (rd x 0) (bpush bnew 7); put (put (put [] (bget b 0)) i) (if q then 1 else 2)\n",
"if in tuple":"def f (a : UInt64) : UInt64 × Bool := (if a < 2 then 5 else 6, if a < 2 then true else a < 9)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"tuple in if":"def f (a : UInt64) : UInt64 × Bool := if a < 2 then (a, true) else (a + 1, false)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"enum":EN+"def f (a : UInt64) : UInt64 × C := (a, if a < 2 then .r else C.g)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (match q with | .r => p | .g => p + 10 | .b => 0)\n",
"struct":"structure P where\n  a : UInt64\n  b : UInt64\ndef f (a : UInt64) : P × UInt64 := (⟨a, a + 1⟩, 9)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put (put [] (p.a + q)) p.b\n",
"param of tuple type":"def g (t : UInt64 × Bool) : UInt64 := let (a, b) := t; if b then a else a + 1\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0, true))\n",
"param dots":"def g (t : UInt64 × Bool) : UInt64 := if t.2 then t.1 else t.1 + 1\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0, true))\n",
"let typed":"def m (x : List UInt8) : List UInt8 := let t : UInt64 × Bool := (rd x 0, true); let (a, b) := t; put [] (if b then a else 3)\n",
"let untyped":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let t := f (rd x 0); let (a, b) := t; put [] (if b then a else 3)\n",
"structure field":"structure Q where\n  t : UInt64 × Bool\n  z : UInt64\ndef f (a : UInt64) : Q := ⟨(a, a < 3), 4⟩\ndef m (x : List UInt8) : List UInt8 := let q := f (rd x 0); let (a, b) := q.t; put [] (if b then a else q.z)\n",
"nested right parens":"def f (a : UInt64) : UInt64 × (UInt64 × Bool) := (a, (a + 1, a < 3))\ndef m (x : List UInt8) : List UInt8 := let (a, b, c) := f (rd x 0); put [] (if c then a else b)\n",
"nested left":"def f (a : UInt64) : (UInt64 × Bool) × UInt64 := ((a, a < 3), a + 1)\ndef m (x : List UInt8) : List UInt8 := let (t, b) := f (rd x 0); let (a, c) := t; put [] (if c then a else b)\n",
"plain beside":"def g (a : UInt64) : UInt64 × UInt64 := (a, a + 1)\ndef f (a : UInt64) : UInt64 × Bool := let (b, c) := g a; (b + c, b < c)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"option":"def f (a : UInt64) : UInt64 × Option UInt64 := (a, if a < 2 then none else some (a + 3))\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (match q with | none => p | some y => y)\n",
"rename the pair":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g (a : UInt64) : UInt64 × Bool := let (p, q) := f a; (p + 1, q)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := g (rd x 0); put [] (if q then p else 77)\n",
"wrong order":"def f (a : UInt64) : UInt64 × Bool := (a < 3, a)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"too few":"def f (a : UInt64) : UInt64 × UInt64 × Bool := (a, true)\ndef m (x : List UInt8) : List UInt8 := let (p, q, r) := f (rd x 0); put [] (if r then p else q)\n",
"too many":"def f (a : UInt64) : UInt64 × Bool := (a, a, true)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"left as right":"def f (a : UInt64) : (UInt64 × Bool) × UInt64 := (a, a < 3, a + 1)\ndef m (x : List UInt8) : List UInt8 := let (t, b) := f (rd x 0); let (a, c) := t; put [] (if c then a else b)\n",
"anonymous brackets":"def f (a : UInt64) : UInt64 × Bool := ⟨a, true⟩\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"same as another struct":"structure P where\n  a : UInt64\n  b : Bool\ndef f (a : UInt64) : P := (a, true)\ndef m (x : List UInt8) : List UInt8 := let p := f (rd x 0); put [] (if p.b then p.a else 3)\n",
"let into parts of struct":"structure P where\n  a : UInt64\n  b : Bool\ndef f (a : UInt64) : P := ⟨a, true⟩\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 3)\n",
"Bool as number":"def f (a : UInt64) : UInt64 × Bool := (a, 1)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"buf bool triple swapped":"def f (b : Buf) (a : UInt64) : Buf × Bool × UInt64 := (b, a, true)\ndef m (x : List UInt8) : List UInt8 := let (b, q, a) := f bnew (rd x 0); put [] (if q then a else 1)\n",
}
TM="\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); "
# a number, a `Bool` and an enum are the same word for the parser: only the types stage tells them apart
HAND|={"number as first Bool":"def f (a : UInt64) : Bool × UInt64 := (1, a)"+TM+"put [] (if p then q else 9)\n",
"variable as first Bool":"def f (a : UInt64) : Bool × UInt64 := (a, a)"+TM+"put [] (if p then q else 9)\n",
"number as first enum":EN+"def f (a : UInt64) : C × UInt64 := (a, a)"+TM+"put [] (match p with | .r => q | .g => 7 | .b => 8)\n",
"enum as first number":EN+"def f (a : UInt64) : UInt64 × C := (C.g, .r)"+TM+"put [] (match q with | .r => p | .g => 7 | .b => 8)\n",
"Bool read as number":"def f (a : UInt64) : UInt64 × Bool := (a, true)"+TM+"put [] (q + 1)\n",
"Bool returned as number":"def f (a : UInt64) : UInt64 × Bool := (a, true)"+TM+"put [] q\n",
"number read as Bool":"def f (a : UInt64) : UInt64 × Bool := (a, true)"+TM+"put [] (if p then 1 else 2)\n",
"number read as Bool, first":"def f (a : UInt64) : Bool × UInt64 := (true, a)"+TM+"put [] (if q then 1 else 2)\n",
"number matched as enum":EN+"def f (a : UInt64) : UInt64 × C := (a, .r)"+TM+"put [] (match p with | .r => 1 | .g => 7 | .b => 8)\n",
"two enums swapped":EN+"def f (a : UInt64) : Bool × C := (true, .g)"+TM+"put [] (match p with | .r => 1 | .g => 7 | .b => 8)\n"}
# the pairs of a text with such types (`SmlSpec.prs`)
HAND|={"match with a pair pattern":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := match f (rd x 0) with | (p, q) => put [] (if q then p else 77)\n",
"match, a second arm":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := match f (rd x 0) with | (p, q) => put [] (if q then p else 77) | _ => []\n",
"match in a loop, the next clause":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g : Nat → UInt64 → UInt64\n  | 0, a => match f a with\n    | (p, q) => if q then p else 7\n  | n + 1, a => g n (a + 1)\ndef m (x : List UInt8) : List UInt8 := put [] (g 2 (rd x 0))\n",
"match in a loop, last":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => match f a with\n    | (p, q) => if q then p else g n (p + 1)\ndef m (x : List UInt8) : List UInt8 := put [] (g 2 (rd x 0))\n",
"match with three names":"def f (a : UInt64) : UInt64 × UInt64 × Bool := (a, a + 1, a < 3)\ndef m (x : List UInt8) : List UInt8 := match f (rd x 0) with | (p, q, r) => put [] (if r then p else q)\n",
"match, the same name twice":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := match f (rd x 0) with | (p, p) => put [] p\n",
"let, the same name twice":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, p) := f (rd x 0); put [] p\n",
"let with holes":"def f (a : UInt64) : UInt64 × UInt64 × Bool := (a, a + 1, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (_, q, _) := f (rd x 0); put [] q\n",
"let, all holes":"def f (a : UInt64) : UInt64 × UInt64 × Bool := (a, a + 1, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (_, _, _) := f (rd x 0); put [] 4\n",
"numbers swapped beside":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (a, b) := (rd x 0, rd x 1); let (b, a) := (a, b); let (p, q) := f a; put [] (if q then p else b)\n",
"let in the value":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := (let c := rd x 0; f c); put [] (if q then p else 77)\n",
"let in the value, no brackets":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := let c := rd x 0; f c; put [] (if q then p else 77)\n",
"let pair in the value":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := (let (c, d) := f (rd x 0); f (if d then c + 1 else 0)); put [] (if q then p else 77)\n",
"the value uses the same names":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); let (p, q) := f (if q then p + 2 else 1); put [] (if q then p else 77)\n",
"list with commas":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g (t : UInt64 × Bool) (o : List UInt8) : List UInt8 := let (a, b) := t; if b then put o a else o\ndef m (x : List UInt8) : List UInt8 := g (rd x 0, true) [1, 2, 3]\n",
"list in a pair":"def f (a : UInt64) : List UInt8 × Bool := ([1, 2], a < 3)\ndef m (x : List UInt8) : List UInt8 := let (o, q) := f (rd x 0); put o (if q then 5 else 77)\n",
"struct in a pair":"structure P where\n  a : UInt64\n  b : UInt64\ndef f (a : UInt64) : P × Bool := ({ a := a, b := 2 }, true)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p.a + p.b else 77)\n",
"pair in a struct":"structure P where\n  a : UInt64 × Bool\n  b : UInt64\ndef f (a : UInt64) : P := { a := (a, true), b := 2 }\ndef m (x : List UInt8) : List UInt8 := let p := f (rd x 0); put [] (if p.a.2 then p.a.1 + p.b else 77)\n",
"a struct is no pair":"structure P where\n  a : UInt64\n  b : Bool\ndef f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g (a : UInt64) : P := (a, true)\ndef m (x : List UInt8) : List UInt8 := let p := g (rd x 0); put [] (if p.b then p.a else 77)\n",
"a pair is no struct":"structure P where\n  a : UInt64\n  b : Bool\ndef f (a : UInt64) : UInt64 × Bool := { a := a, b := true }\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"struct taken apart":"structure P where\n  a : UInt64\n  b : Bool\ndef f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g (a : UInt64) : P := ⟨a, true⟩\ndef m (x : List UInt8) : List UInt8 := let (p, q) := g (rd x 0); put [] (if q then p else 77)\n",
"struct as pair type":"structure P where\n  a : UInt64\n  b : Bool\ndef f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g (a : UInt64) : P := f a\ndef m (x : List UInt8) : List UInt8 := let p := g (rd x 0); put [] (if p.b then p.a else 77)\n",
"fst and snd":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let t := f (rd x 0); put [] (if t.snd then t.fst else 77)\n",
"comparison of pairs":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := put [] (if f 1 == f 2 then 1 else 2)\n",
"projection of a pair":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := put [] (if (rd x 0, true).2 then 1 else 2)\n",
"projection of a call":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := put [] (if (f (rd x 0)).2 then (f 4).1 else 2)\n",
"buf in a pair":"def f (b : Buf) (a : UInt64) : Buf × Bool := (bpush b a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (b, q) := f bnew (rd x 0); let (b, r) := f b 2; put [] (bget b 0 + bget b 1 + (if r then 1 else 0) + (if q then 1 else 0))\n",
"buf used twice":"def f (b : Buf) (a : UInt64) : Buf × Bool := (bpush b a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let t := f bnew (rd x 0); let (b, q) := t; let (c, r) := t; put [] (bget b 0 + bget c 0)\n",
"pair in a match arm":"def f (a : UInt64) : UInt64 × Bool := match a with | 0 => (1, true) | 1 => (a, false) | b => (b + 1, b < 9)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then p else 77)\n",
"two scrutinees":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef g (a b : UInt64) : UInt64 := match a, b with | 0, c => c | d, 1 => d | d, c => d + c\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] (if q then g p 1 else g 0 p)\n",
"unclosed":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0; put [] p\n",
"closed twice":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0)); put [] p\n",
"wrong bracket":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0]; put [] p\n",
"comma at the end":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3, )\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); put [] p\n",
"no semicolon":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0)\n  put [] (if q then p else 77)\n",
"min of pairs":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (min (rd x 0) (rd x 1 + 2)); put [] (if q then p else 77)\n",
"comparison in the value":"def f (a : UInt64) : UInt64 × Bool := (a, a < 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (rd x 0); let c := p < 2; put [] (if c && q then p else 77)\n"}
R=random.Random(0)
def ty(k):
    if k==0 or R.random()<.35: return R.choice(["UInt64","UInt64","Bool","Bool","C","P","Option UInt64","Buf"])
    return (ty(k-1) if R.random()<.7 else ty(0),ty(k-1))
def show(t,left=False): return t if isinstance(t,str) else ("(%s)" if left or R.random()<.15 else "%s")%(show(t[0],not isinstance(t[0],str))+" × "+show(t[1]))
def num(v): return R.choice([f"({R.choice(v)} + {R.randint(1,9)})",R.choice(v),str(R.randint(0,300)),f"({R.choice(v)} * {R.choice(v)})"])
def val(t,v,right=False,top=False):
    """a value of type `t`; `right`: it stands last in a `( , )`, where a tuple needs no parentheses of its own"""
    if not isinstance(t,str):
        s=val(t[0],v)+", "+val(t[1],v,True); return s if right and R.random()<.6 else f"({s})"
    if R.random()<.2 and not top and t!="Buf": return f"(if {cmp(v)} then {val(t,v,top=True)} else {val(t,v,top=True)})"
    return {"UInt64":lambda:num(v),"Bool":lambda:R.choice(["true","false",f"({cmp(v)})"]),"C":lambda:R.choice([".r",".g","C.b"]),"P":lambda:f"⟨{num(v)}, {R.choice(['true','false'])}⟩",
      "Option UInt64":lambda:R.choice(["none",f"(some {num(v)})"]),"Buf":lambda:f"(bpush bnew {num(v)})"}[t]()
def cmp(v): return f"{R.choice(v)} {R.choice(['<','>','==','≤'])} {num(v)}"
def rows(t): return [t] if isinstance(t,str) else [t[0]]+rows(t[1])
class Take:
    """`let`s that take a value of type `t` named `n` apart; the numbers in it"""
    def __init__(s): s.i=0; s.l=[]; s.o=[]
    def new(s): s.i+=1; return f"y{s.i}"
    def go(s,t,n):
        if isinstance(t,str):
            s.o.append({"UInt64":n,"Bool":f"(if {n} then 1 else 2)","C":f"(match {n} with | .r => 3 | .g => 4 | .b => 5)","P":f"(if {n}.b then {n}.a else {n}.a + 1)","Option UInt64":f"(match {n} with | none => 6 | some z => z)","Buf":f"bget {n} 0"}[t]); return
        r=rows(t); k=R.randint(2,len(r)) if R.random()<.3 else len(r); ts=r[:k-1]+[t]
        for _ in range(k-1): ts[-1]=ts[-1][1]
        ns=[s.new() for _ in ts]; s.l.append(f"  let ({', '.join(ns)}) := {n}\n")
        for a,b in zip(ts,ns): s.go(a,b)
def prog():
    t=(ty(1),ty(2)); T=show(t); v=["a","b"]; s=D; r=R.random()
    if r<.4: s+=f"def f (a b : UInt64) : {T} := {val(t,v,top=True)}\n"
    elif r<.6: s+=f"def f (a b : UInt64) : {T} :=\n  if {cmp(v)} then {val(t,v)} else {val(t,v)}\n"
    elif r<.75: s+=f"def f (a b : UInt64) : {T} :=\n  let r : {T} := {val(t,v)}\n  r\n"
    else: s+=f"def h : Nat → UInt64 → UInt64 → {T}\n  | 0, a, b => {val(t,v)}\n  | n + 1, a, b => if {cmp(v)} then {val(t,v)} else h n (b + 1) a\ndef f (a b : UInt64) : {T} := h 4 a b\n"
    k=Take(); k.go(t,"t" if R.random()<.5 else "g (f (rd x 0) (rd x 1))"); s+=f"def g (t : {T}) : {T} := t\n"
    body="".join(k.l); body=("  let t := f (rd x 0) (rd x 1)\n" if ":= t\n" in body else "")+body
    o="[]"
    for i in range(0,len(k.o)): o=f"(put {o} {k.o[i] if re.fullmatch('y[0-9]+',k.o[i]) or k.o[i][0]=='(' else '('+k.o[i]+')'})"
    return s+"def m (x : List UInt8) : List UInt8 :=\n"+body+"  "+o+"\n"
def spoil(s):
    L=s[len(D):].split("\n"); i=R.randrange(len(L)-1); w=re.findall(r"\w+|:=|=>|→|[^\w\s]|\s+",L[i]); j=[k for k,x in enumerate(w) if x.strip()]; a=R.choice(j); b=R.choice(j); k=R.random()
    if k<.35: w[a],w[b]=w[b],w[a]
    elif k<.55: w[a]=""
    elif k<.7: w[a]+=" "+w[a]
    else: w[a]=R.choice(["Bool","UInt64","C","P","(",")",",","×","true","1","y1","y2","t"])
    L[i]="".join(w); return D+"\n".join(L)
if __name__=="__main__":
    chk,W=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]); n=int(sys.argv[3]); R=random.Random(int(sys.argv[4])); T=[("right",prog()) for _ in range(n)]; T+=[("spoiled",spoil(s)) for _,s in T]+[("hand",s) for s in HAND.values()]; X=[s for _,s in T]
    A,B=both.nano(chk,W,X),both.lean(W,X); c=collections.Counter(); g=collections.Counter()
    for (k,s),(a,u),(b,e) in zip(T,A,B):
        z="WRONG" if a is not None and a!=b else "both refuse" if a is None and b is None else "same" if a is not None else "gap"; c[k+" "+z]+=1
        if z=="gap" and k=="right": g[u]+=1; open(f"{W}/gap_{u.split()[0]}_{g[u]}.txt","w").write(s)
        if k=="right" and b is None: print("RIGHT PROGRAM REFUSED BY LEAN:",e,"\n"+s)
        if z=="WRONG": print("WRONG",a,b,e,"\n"+s)
    w=sum(v for k,v in c.items() if "WRONG" in k); print("tuples:",dict(sorted(c.items())),"gaps by stage",dict(g),"wrong",w); assert c["right same"]>n//20,"almost no right program is taken"; sys.exit(1 if w else 0)
