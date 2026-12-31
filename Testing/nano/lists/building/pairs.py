#!/usr/bin/env python3
"""pairs.py CHECK FREE W: every new form (F: lists that are built) with every older feature (G), as rules, as machine code, and against Lean.  UNPROVEN test glue.
A feature gives: D declarations and defs, TY a parameter's type, VAL its value in `m`, E a UInt64 expression of `q`, C a condition of `q`, M a match on `q` with list arms (or none).
A form has holes {E} {C} {M} {TY} {VAL}.  A program that Lean takes and nano refuses is counted per form and feature; a wrong one fails."""
import collections,sys; sys.argv=[sys.argv[0]]+sys.argv[1:]
CHK,FREE,W=sys.argv[1:4]; import gen; from gen import both
sys.argv=["bin.py",FREE,W,"1","1"]; import bin
IF="if {c} then {a} else {b}"
G={
"plain":dict(D="",TY="UInt64",VAL="77",E="q",C="q < 80",M="match q with\n    | 7 => [1]\n    | _ => [2, 3]"),
"enum":dict(D="inductive Co where\n  | red | green | blue\nderiving DecidableEq\ndef co (c : Co) : UInt64 := match c with | .red => 1 | .green => 2 | .blue => 300\n",TY="Co",VAL=".blue",E="co q",C="q = .blue",M="match q with\n    | .red => [1]\n    | .green => []\n    | .blue => [2, 3]"),
"enum fields":dict(D="inductive Sh where\n  | ci (r : UInt64)\n  | re (a b : UInt64)\ndef sz (s : Sh) : UInt64 := match s with | .ci r => r | .re a b => a + b\n",TY="Sh",VAL="(.re 70 9)",E="sz q",C="sz q < 80",M="match q with\n    | .ci r => [r.toUInt8]\n    | .re a c => a.toUInt8 :: [c.toUInt8]"),
"structure":dict(D="structure Pt where\n  a : UInt64\n  b : UInt64\n",TY="Pt",VAL="{ a := 70, b := 9 }",E="q.a + q.b",C="q.a < q.b",M=""),
"structure new":dict(D="structure Pt where\n  a : UInt64\n  b : UInt64\ndef up (q : Pt) : Pt := { q with a := q.a + 1 }\n",TY="Pt",VAL="⟨70, 9⟩",E="(up q).a",C="(up q).a = 71",M=""),
"Bool":dict(D="def ev (a : UInt64) : Bool := a % 2 == 0\ndef bo (a : Bool) : UInt64 := if a then 1 else 2\n",TY="Bool",VAL="(ev 8)",E="bo q",C="q",M="match q with\n    | true => [1]\n    | false => [2, 3]"),
"Bool &&":dict(D="def ev (a : UInt64) : Bool := a % 2 == 0\ndef bo (q : UInt64) : UInt64 := if ev q && q < 80 then 1 else 2\n",TY="UInt64",VAL="78",E="bo q",C="ev q && !(q == 3)",M=""),
"and or":dict(D="def bo (q : UInt64) : UInt64 := if q < 80 ∧ ¬ q = 3 then 1 else 2\n",TY="UInt64",VAL="78",E="bo q",C="q = 3 ∨ q ≥ 78",M=""),
"Option":dict(D="def ge (o : Option UInt64) : UInt64 := match o with | none => 65 | some a => a\n",TY="Option UInt64",VAL="(some 66)",E="ge q",C="ge q ≠ 65",M="match q with\n    | none => []\n    | some a => a.toUInt8 :: [3]"),
"Option none":dict(D="def ge (o : Option UInt64) : UInt64 := match o with | none => 65 | some a => a\n",TY="Option UInt64",VAL="none",E="ge q",C="ge q ≠ 65",M="match q with\n    | none => [9]\n    | some a => [a.toUInt8]"),
"pair":dict(D="def pr (a : UInt64) : UInt64 × UInt64 := (a + 1, 3)\ndef su (q : UInt64) : UInt64 := let (c, d) := pr q; c + d\n",TY="UInt64",VAL="77",E="su q",C="su q = 81",M=""),
"text":dict(D='def tx (o : Bytes) : List UInt8 := puts o "ab%r"\n',TY="UInt64",VAL="77",E="len (tx []) + q",C="len (tx []) = 4",M=""),
"char":dict(D="",TY="UInt64",VAL="97",E="q + 'a'.val.toUInt64",C="q = 'a'.val.toUInt64",M=""),
"section":dict(D="section\ndef k (a : UInt64) : UInt64 := a + 1\nend\n",TY="UInt64",VAL="77",E="k q",C="k q < 80",M=""),
"loop":dict(D="def lo : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => lo n (a + 2)\n",TY="UInt64",VAL="77",E="lo 5 q",C="lo 2 q = 81",M=""),
"Buf":dict(D="def bu (a : UInt64) : Buf := bpush (bpush bnew a) 5\n",TY="UInt64",VAL="77",E="bget (bu q) 0",C="bsize (bu q) = 2",M=""),
"list taken apart":dict(D="def su : List UInt8 → UInt64\n  | [] => 0\n  | b :: t => b.toUInt64 + su t\n",TY="UInt64",VAL="77",E="q + 1",C="q < 80",M=""),
"read built":dict(D="def rb (o : Bytes) : UInt64 := rd o 0 + len o\n",TY="UInt64",VAL="77",E="rb (put (put [] q) 5)",C="rb (put [] q) = 78",M=""),
"def by put":dict(D="def dp (o : Bytes) (a : UInt64) : Bytes := put (put o a) 7\n",TY="UInt64",VAL="77",E="len (dp [] q)",C="len (dp [] q) = 2",M=""),
"pipe":dict(D="def k (a : UInt64) : UInt64 := a + 1\n",TY="UInt64",VAL="77",E="(q |> k)",C="(q |> k) = 78",M=""),
"let pair":dict(D="def pr (a : UInt64) : UInt64 × UInt64 := (a + 1, 3)\ndef k (a : UInt64) : UInt64 :=\n  let (c, d) := pr a;\n  c + d\n",TY="UInt64",VAL="77",E="k q",C="k q = 81",M=""),
"names":dict(D="def v (p : UInt64) : UInt64 := p\ndef o (e : UInt64) : UInt64 := e\n",TY="UInt64",VAL="77",E="v q + o q",C="v q = o q",M=""),
}
TA="def f : List UInt8 → {TY} → List UInt8\n  | [], q => %s\n  | b :: t, q => %s\ndef m (x : List UInt8) : List UInt8 := f x {VAL}\n"
PL="def f (x : List UInt8) (q : {TY}) : List UInt8 :=\n  %s\ndef m (x : List UInt8) : List UInt8 := f x {VAL}\n"
F={
"e :: f t":TA%("[]","({E}).toUInt8 :: b :: f t q"),
"let; e :: f t":TA%("[1]","let c := {E};\n    c.toUInt8 :: f t q"),
"if in arm":TA%("[]","if {C} then b :: f t q else 13 :: f t q"),
"drop":TA%("[({E}).toUInt8]","if {C} then t else f t q"),
"f t ++ [e]":TA%("[]","f t q ++ [({E}).toUInt8]"),
"[a, b] ++ f t":TA%("[]","[b, ({E}).toUInt8] ++ f t q"),
"(if) ++ f t":TA%("[]","(if {C} then [13, 10] else [b]) ++ f t q"),
"match in arm":TA%("[]","{M}"),
"[a, b]":PL%"[({E}).toUInt8, 10]",
"e :: x":PL%"({E}).toUInt8 :: x",
"x ++ [e]":PL%"x ++ [({E}).toUInt8]",
"if":PL%"if {C} then x else [1] ++ x",
"let y; y ++ x":PL%"let c := {E};\n  let y := [c.toUInt8] ++ x;\n  y ++ x",
"let y; if":PL%"let y := x ++ [1, 2];\n  if {C} then y else 3 :: y",
"let c; if":PL%"let c := {E};\n  if c < 9 then c.toUInt8 :: x else x ++ [c.toUInt8]",
"match":PL%"{M}",
"x ++ (def)":"def g (q : {TY}) : List UInt8 := [({E}).toUInt8]\n"+PL%"x ++ g q ++ g q",
"count":"def g : Nat → {TY} → List UInt8\n  | 0, q => []\n  | n + 1, q => ({E}).toUInt8 :: g n q\n"+PL%"g 3 q ++ x",
}
N=[];T=[]
for k,g in G.items():
    for n,f in F.items():
        if "{M}" in f and not g["M"]: continue
        N.append((k,n)); T.append(g["D"]+f.replace("{E}",g["E"]).replace("{C}",g["C"]).replace("{M}",g["M"]).replace("{TY}",g["TY"]).replace("{VAL}",g["VAL"]))
A=both.nano(CHK,W,T); B=both.lean(W,T); bad=0; C=collections.Counter(); gap=collections.defaultdict(list); no=collections.defaultdict(list)
for i,(n,(a,w),(b,e)) in enumerate(zip(N,A,B)):
    s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; C[s]+=1
    if s=="WRONG": bad+=1; print("WRONG",n,f"{W}/{i}.lean",a,b or e)
    if s=="gap": gap[n[0]].append(n[1]+" <"+w[:12]+">")
    if s=="both refuse": no[n[0]].append((n[1],e[:60]))
for k,v in gap.items(): print("refused, valid:",k,v)
for k,v in no.items(): print("Lean refuses:",k,len(v),v[0])
bin.small("pairs",T)
# the same machine code with a scope or comments around it (a namespace may only stand around everything, and `m` in it is out of reach for the harness)
wrap=0
for t in T:
    c=bin.nano("new",t)
    if c:
        for u in ("namespace A1\n"+t+"end A1\n","section\n"+t+"end\n","namespace A1\nsection\n"+t+"end\nend A1\n",t.replace("::"," -- a :: b\n        ::"),t.replace("++","/- ++ -/ ++")):
            wrap+=1
            if bin.nano("new",u)!=c: bin.BAD.append(("OTHER CODE",u))
print("the same code in a namespace, a section, with comments:",wrap)
print("building, pairs: rules",dict(C),"machine code",dict(bin.C),"bad",bad+len(bin.BAD)); print(*bin.BAD[:9],sep="\n"); assert C["same"]>1,C; sys.exit(1 if bad or bin.BAD else 0)
