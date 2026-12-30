import sys; sys.path.insert(0,"/home/user/lean-assembly-compiler/Testing/nano/lists"); import both,os
S="/tmp/claude-0/s/312860961646/scratchpad/"
M="def m (x : List UInt8) : List UInt8 := f x\n"
g="def g (o : Option UInt64) : UInt64 :=\n  match o with\n  | none => 65\n  | some a => a\n"
h="def g (o : UInt64) : UInt64 := o\n"
F="def f (x : List UInt8) : List UInt8 :="
P=[("letn",h+F+"\n  let c := g 1\n  c.toUInt8 :: x\n"),("letx",h+F+"\n  let c := g 1\n  c.toUInt8 :: [10]\n"),("consx",F+" 65 :: x\n"),("appx",F+" [65] ++ x\n"),("elx",h+F+" (g 1).toUInt8 :: x\n"),
("oplain",g+F+"\n  let c := g none\n  c.toUInt8 :: [10]\n"),("odot",g+F+" (g Option.none).toUInt8 :: [10]\n"),("onone",g+F+" (g none).toUInt8 :: [10]\n"),
("omatch","def f (x : List UInt8) (o : Option UInt64) : List UInt8 :=\n  match o with\n  | none => x\n  | some a => a.toUInt8 :: x\n"+"def m (x : List UInt8) : List UInt8 := f x (some 66)\n"),
("olet",F+"\n  let o : Option UInt64 := some 66\n  match o with\n  | none => [1]\n  | some a => a.toUInt8 :: [10]\n"),
("tlet",F+"\n  let o : UInt64 := 66\n  o.toUInt8 :: [10]\n"),
("bmatch","def f (x : List UInt8) (o : Bool) : List UInt8 :=\n  match o with\n  | true => x\n  | false => 66 :: x\ndef m (x : List UInt8) : List UInt8 := f x false\n"),
("enum","inductive C where\n  | red\n  | green\ndef k (c : C) : List UInt8 :=\n  match c with\n  | .red => [1]\n  | .green => [2, 3]\ndef m (x : List UInt8) : List UInt8 := k .green ++ x\n"),
("enumdot","inductive C where\n  | red\n  | green\ndef k (c : C) : List UInt8 :=\n  match c with\n  | C.red => [1]\n  | C.green => [2, 3]\ndef m (x : List UInt8) : List UInt8 := k C.green ++ x\n"),
("struct","structure Q where\n  a : UInt64\n  b : UInt64\ndef k (q : Q) : List UInt8 := q.a.toUInt8 :: q.b.toUInt8 :: []\ndef m (x : List UInt8) : List UInt8 := k { a := 65, b := 66 } ++ x\n"),
("struct2","structure Q where\n  a : UInt64\n  b : UInt64\ndef k (q : Q) : List UInt8 := [q.a.toUInt8, q.b.toUInt8]\ndef m (x : List UInt8) : List UInt8 := k ⟨65, 66⟩ ++ x\n"),
]
T=[both.text(p if "def m " in p else p+M) for _,p in P]
os.makedirs(S+"lay/ow",exist_ok=True)
A=both.nano(S+"bpk/.lake/build/bin/check",S+"lay/ow",T); B=both.lean(S+"lay/ow",T)
for (n,_),(a,w),(b,e) in zip(P,A,B): print("BAD" if a is not None and a!=b else "ok ",n,"| nano",(a if a is not None else "X "+str(w))[:60],"| Lean",(b if b is not None else "X "+str(e))[:60])
