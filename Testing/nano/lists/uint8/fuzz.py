#!/usr/bin/env python3
"""fuzz.py CHECK W N SEED: `UInt8` as a type: programs by hand next to every older feature, and N random ones (two thirds spoiled), rules against Lean, verdicts and values.  UNPROVEN test glue."""
import os,random,re,sys,collections; H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H+"/../building",H+"/.."]; import gen; from gen import both
both.INP=[[200,100,3],[7,9,8],[0,255,1],[255,3,255],[129,8,64]]
M="def m (x : List UInt8) : List UInt8 := "
HAND={ # name: program
"field":"structure P where\n  a : UInt8\n  b : UInt64\ndef f (p : P) : UInt8 := p.a + 1\n"+M+"[f { a := (rd x 0).toUInt8, b := 3 }]",
"field get":"structure P where\n  a : UInt8\n  b : UInt64\n"+M+"let p : P := { a := 200, b := 3 }; [p.a + 100, p.b.toUInt8]",
"field 300":"structure P where\n  a : UInt8\n  b : UInt64\n"+M+"let p : P := ⟨300, 300⟩; [p.a, (p.b >>> 8).toUInt8]",
"field u64":"structure P where\n  a : UInt64\n  b : UInt64\ndef f (p : P) (c : UInt8) : UInt8 := p.a.toUInt8 + c\n"+M+"[f ⟨300, 1⟩ (rd x 0).toUInt8]",
"field mix":"structure P where\n  a : UInt64\n  b : UInt64\ndef f (p : P) (c : UInt8) : UInt8 := p.a + c\n"+M+"[f ⟨300, 1⟩ (rd x 0).toUInt8]",
"field from":"structure P where\n  a : UInt64\n  b : UInt64\ndef f (c : UInt8) : P := { a := c.toUInt64 + 300, b := 1 }\n"+M+"let p := f 255; [(p.a >>> 8).toUInt8, p.a.toUInt8]",
"field from mix":"structure P where\n  a : UInt64\n  b : UInt64\ndef f (c : UInt8) : P := { a := c, b := 1 }\n"+M+"let p := f 255; [(p.a >>> 8).toUInt8, p.a.toUInt8]",
"option":"def f (o : Option UInt8) : UInt8 := match o with\n  | none => 1\n  | some b => b + 100\n"+M+"[f none, f (some 200)]",
"option 64":"def f (o : Option UInt64) : UInt8 := match o with\n  | none => 1\n  | some b => b.toUInt8 + 100\n"+M+"[f none, f (some 200)]",
"option mix":"def f (o : Option UInt64) : UInt8 := match o with\n  | none => 1\n  | some b => b\n"+M+"[f none, f (some 200)]",
"option of byte":"def f (b : UInt8) : Option UInt64 := if b < 100 then none else some b.toUInt64\n"+M+"match f (rd x 0).toUInt8 with\n  | none => [1]\n  | some c => [c.toUInt8, 2]",
"enum":"inductive C where\n  | r | g\ndef f (c : C) (b : UInt8) : UInt8 := match c with\n  | .r => b + 100\n  | .g => b >>> 9\n"+M+"[f .r (rd x 0).toUInt8, f .g (rd x 0).toUInt8]",
"enum field":"inductive C where\n  | r (b : UInt8)\n  | g\ndef f (c : C) : UInt8 := match c with\n  | .r b => b + 100\n  | .g => 5\n"+M+"[f (.r 200), f .g]",
"to enum":"inductive C where\n  | r | g\ndef f (b : UInt8) : C := if b < 100 then .r else .g\ndef g (c : C) : UInt8 := match c with\n  | .r => 1\n  | .g => 2\n"+M+"[g (f (rd x 0).toUInt8), g (f (rd x 1).toUInt8)]",
"pair":"def f (b : UInt8) (c : UInt64) : UInt8 × UInt64 := (b + 100, c + 100)\n"+M+"let (p, q) := f (rd x 0).toUInt8 (rd x 1); [p, q.toUInt8, (q >>> 8).toUInt8]",
"pair lit":"def f (b : UInt8) : UInt8 × UInt8 := (300, b)\n"+M+"let (p, q) := f 7; [p, q]",
"pair swapped":"def f (b : UInt8) (c : UInt64) : UInt64 × UInt8 := (b, c)\n"+M+"let (p, q) := f 7 300; [p.toUInt8, q]",
"pair of three":"def f (b : UInt8) : UInt8 × UInt64 × UInt8 := (b, b.toUInt64 + 300, b * 2)\n"+M+"let (p, q) := f (rd x 0).toUInt8; let (r, s) := q; [p, (r >>> 8).toUInt8, s]",
"pair let":M+"let (p, q) := ((rd x 0).toUInt8, 300); [p + 100, p]",
"loop":"def f : Nat → UInt8 → UInt8\n  | 0, b => b\n  | n + 1, b => f n (b * 3 + 1)\n"+M+"[f 9 (rd x 0).toUInt8]",
"loop two":"def f : Nat → UInt8 → UInt64 → UInt8\n  | 0, b, c => b\n  | n + 1, b, c => f n (b + c.toUInt8) (c + 300)\n"+M+"[f 9 (rd x 0).toUInt8 5]",
"loop mix":"def f : Nat → UInt8 → UInt64 → UInt8\n  | 0, b, c => b\n  | n + 1, b, c => f n c b\n"+M+"[f 9 (rd x 0).toUInt8 5]",
"loop not tail":"def f : Nat → UInt8 → UInt8\n  | 0, b => b\n  | n + 1, b => f n b + 100\n"+M+"[f 9 (rd x 0).toUInt8]",
"loop then div":"def f : Nat → UInt8 → UInt8\n  | 0, b => b\n  | n + 1, b => (f n b + 100) / 3\n"+M+"[f 9 (rd x 0).toUInt8]",
"list sum":"def f : List UInt8 → UInt8\n  | [] => 0\n  | b :: t => b + f t\n"+M+"[f x]","list max":"def f : List UInt8 → UInt8 → UInt8\n  | [], a => a\n  | b :: t, a => f t (if a < b then b else a)\n"+M+"[f x 0]",
"list acc mix":"def f : List UInt8 → UInt64 → UInt64\n  | [], a => a\n  | b :: t, a => f t (a + b)\n"+M+"[(f x 0).toUInt8]",
"Bool":"def f (b : UInt8) : Bool := b < 100 && 7 ≤ b\n"+M+"if f (rd x 0).toUInt8 then [1] else [2]","Bool wrap":"def f (b : UInt8) : Bool := b + 100 < 100\n"+M+"if f (rd x 0).toUInt8 then [1] else [2]",
"and or":"def f (b c : UInt8) : UInt8 := if b < 100 ∧ ¬ c = 9 ∨ b + c = 44 then 1 else 2\n"+M+"[f (rd x 0).toUInt8 (rd x 1).toUInt8]",
"text":"def f (o : Bytes) (b : UInt8) : List UInt8 := put (puts o \"ab\") b.toUInt64\n"+M+"f [] ((rd x 0).toUInt8 + 100)","put byte":M+"put [] (rd x 0).toUInt8","put lit":M+"put [] (300 : UInt8)",
"rd index":M+"let i : UInt8 := 1; put [] (rd x i)","buf":M+"let b : UInt8 := 255; let o := bpush bnew (b + 1); [(bget o 0).toUInt8]",
"match lit":"def f (b : UInt8) : UInt8 := match b with\n  | 7 => 1\n  | 200 => 2\n  | _ => b\n"+M+"[f (rd x 0).toUInt8]","match 263":"def f (b : UInt8) : UInt8 := match b with\n  | 263 => 1\n  | _ => b\n"+M+"[f (rd x 0).toUInt8]",
"match expr":"def f (b : UInt8) : UInt8 := match b + 100 with\n  | 44 => 1\n  | c => c\n"+M+"[f (rd x 0).toUInt8]",
"pipe":"def g (b : UInt8) : UInt8 := b + 100\n"+M+"[(rd x 0).toUInt8 |> g |> g]","constant":"def k : UInt8 := 200\n"+M+"[k + 100, k]","constant 300":"def k : UInt8 := 300\n"+M+"[k]",
"section":"section\ndef g (b : UInt8) : UInt8 := b - 100\nend\n"+M+"[g (rd x 0).toUInt8]","element word 0":"def b (x : List UInt8) : UInt64 := rd x 1\n"+M+"[rd x 0]","element word 1":"def b (x : List UInt8) : UInt64 := rd x 1\n"+M+"[b x, 1]","element word 2":"def b (x : List UInt8) : UInt64 := rd x 1\n"+M+"rd x 0 :: []","element word 3":"def b (x : List UInt8) : UInt64 := rd x 1\n"+M+"b x :: [3]","element word 4":"def b (x : List UInt8) : UInt64 := rd x 1\n"+M+"[3] ++ [b x + 1]","element word 5":"def b (x : List UInt8) : UInt64 := rd x 1\n"+M+"[rd x 0 + 1, rd x 1 * 3]","bytes as nat":"def f (b : UInt8) : Nat := b.toNat\n"+M+"[1]","named toUInt8":"def f (toUInt8 : UInt8) : UInt8 := toUInt8\n"+M+"[f 3]",
"neg":"def f (b : UInt8) : UInt8 := 0 - b\n"+M+"[f (rd x 0).toUInt8]","compare mix":"def f (b : UInt8) (c : UInt64) : UInt8 := if b < c then 1 else 2\n"+M+"[f 3 300]","to twice":M+"[(rd x 0).toUInt8.toUInt64.toUInt8]","shadow":"def f (b : UInt8) (c : UInt64) : UInt64 := let b := c; b + c\n"+M+"[(f 3 300).toUInt8]",
"number compare":"def f (b : UInt8) : UInt8 := if b < 300 then 1 else 2\n"+M+"[f (rd x 0).toUInt8]","number divided":"def f (b : UInt8) : UInt8 := 300 / (b ||| 1)\n"+M+"[f (rd x 0).toUInt8]",
"numbers to byte":M+"[(5 - 7).toUInt8]","numbers to byte 2":"def f (b : UInt8) : UInt8 := (5 - 7).toUInt8 + b\n"+M+"[f 1]","numbers let":M+"let y := (5 - 7).toUInt8; [y]",
"result mix":"def g (b : UInt8) : UInt8 := b + 100\ndef h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) (c : UInt64) : UInt64 := c + g b\n"+M+"[(f (rd x 0).toUInt8 (rd x 1)).toUInt8]","result mix 2":"def g (b : UInt8) : UInt8 := b + 100\ndef h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) (c : UInt64) : UInt8 := b + h c\n"+M+"[f (rd x 0).toUInt8 (rd x 1)]","result mix 3":"def g (b : UInt8) : UInt8 := b + 100\ndef h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) (c : UInt64) : UInt64 := h (g b)\n"+M+"[(f (rd x 0).toUInt8 (rd x 1) >>> 8).toUInt8]",
"result mix 4":"def g (b : UInt8) : UInt8 := b + 100\ndef h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) (c : UInt64) : UInt8 := h c\n"+M+"[f (rd x 0).toUInt8 (rd x 1)]","result good":"def g (b : UInt8) : UInt8 := b + 100\ndef h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) (c : UInt64) : UInt64 := h (g b).toUInt64\n"+M+"[(f (rd x 0).toUInt8 (rd x 1) >>> 8).toUInt8]","argument mix":"def g (b : UInt8) : UInt8 := b + 100\ndef h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) (c : UInt64) : UInt64 := h b\n"+M+"[(f (rd x 0).toUInt8 (rd x 1)).toUInt8]",
"argument mix 2":"def g (b : UInt8) : UInt8 := b + 100\ndef h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) (c : UInt64) : UInt8 := g c\n"+M+"[f (rd x 0).toUInt8 (rd x 1)]","late type":"def h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) : UInt64 := h (3 + (b >>> 1)).toUInt64\n"+M+"[(f 9).toUInt8]","late type if":"def h (c : UInt64) : UInt64 := c + 300\ndef f (b : UInt8) : UInt64 := h (if b < 9 then 3 else b >>> 1).toUInt64\n"+M+"[(f 9).toUInt8]","late type if 2":"def f (b : UInt8) : UInt64 := (if b < 9 then 3 else (b >>> 1)).toUInt64\n"+M+"[(f 9).toUInt8]","late type if 3":"def f (b : UInt8) : UInt64 := (let c := b; c).toUInt64\n"+M+"[(f 9).toUInt8]","late type 2":"def f (b : UInt8) : UInt64 := (3 + (b >>> 1)).toUInt64\n"+M+"[(f 9).toUInt8]","late type 3":"def f (c : UInt64) : UInt8 := (3 + (c >>> 1)).toUInt8\n"+M+"[f 9]","let in if":"def f (b : UInt8) : UInt8 := if b < 100 then (let c := b + 200; c / 2) else b\n"+M+"[f (rd x 0).toUInt8]"}
F="def f (b : UInt8) : UInt8 := "; F2="def f (b c : UInt8) : UInt8 := "; T=M+"[f (rd x 0).toUInt8]"; T2=M+"[f (rd x 0).toUInt8 (rd x 1).toUInt8]"
# operators on two plain numbers (nano would compute them as words: they must stay refused), division by 0, shifts by 8 and more, comparison after a wrap
HAND.update({'one '+e:F+e+'\n'+T for e in ["(200 + 100) / 2", "b + (200 + 100) / 2", "b + (3 - 5) / 2", "(200 + 100) / 2 + b", "b / 0", "b % 0", "b / (b - b)", "b % (b - b)", "b <<< 8", "b >>> 9", "b <<< 200", "b >>> b", "b <<< b", "~~~b", "-b", "let y := 200 + 100; b + y", "let y : UInt8 := (200 + 100) / 2; b + y", "if b == (200 + 100) / 2 then 1 else 2", "min b (200 + 100)", "(200 + 100 : UInt8) / 2 + b", "if (200 + 100) / 2 < b then 1 else 2", "(3 - 5) % 7 * b", "(1 <<< 9) + b"]})
HAND.update({'two '+e:F2+e+'\n'+T2 for e in ["if b + c < b then 1 else 2", "if b - c == 254 then 1 else 2", "if b * c = 0 then 1 else 2", "if b <<< 1 ≤ c then 1 else 2", "(b + c) / 3", "(b - c) >>> 1", "(b * c) % 7"]})
HAND.update({f'named {i}':p for i,p in enumerate(["def m (x : List UInt8) : List UInt8 := [(200 + 100) / 2]", "def m (x : List UInt8) : List UInt8 := (200 + 100) / 2 :: x", "def m (x : List UInt8) : List UInt8 := [3 - 5]", "def f (c : UInt8) : UInt8 := if c < (200 + 100) / 2 then 1 else 2\ndef m (x : List UInt8) : List UInt8 := [f (rd x 0).toUInt8]", "def f (c : UInt8) : UInt8 := if c < 3 - 5 then 1 else 2\ndef m (x : List UInt8) : List UInt8 := [f (rd x 0).toUInt8]", "def f (b : UInt8) : UInt8 := b\ndef m (x : List UInt8) : List UInt8 := [f (3 - 5)]", "def f (b : UInt8) : UInt8 := b\ndef m (x : List UInt8) : List UInt8 := [f ((200 + 100) / 2)]", "def f (c : UInt8) : UInt8 := match c with\n  | 300 => 1\n  | _ => 2\ndef m (x : List UInt8) : List UInt8 := [f (rd x 0).toUInt8]", "def f (b : UInt8) : UInt64 := b.toUInt64 * 300\ndef m (x : List UInt8) : List UInt8 := [(f 200).toUInt8, (f 200 >>> 8).toUInt8]", "def m (x : List UInt8) : List UInt8 := [(70000 : UInt64).toUInt8, (rd x 0 * 257).toUInt8]", "def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => (if b == 200 then 1 else b + 100) :: f t\ndef m (x : List UInt8) : List UInt8 := f x", "def f : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => (if b + 100 == 44 then b <<< 9 else b - 101) :: f t\ndef m (x : List UInt8) : List UInt8 := f x"])})
R=random.Random(0)
def B(e,k):  # a byte
    r=R.random(); v=[n for n,t in e if t=="b"]
    if k<=0 or r<.25: return R.choice(v) if v and R.random()<.8 else str(R.choice([0,1,3,7,100,200,255,300]))
    if r<.65: return f"({B(e,k-1)} {R.choice('+ - * / % &&& ||| ^^^ <<< >>>'.split())} {B(e,k-1)})"
    if r<.75: return f"{B(e,k-1)} {R.choice('+ * - / >>> <<< &&&'.split())} {B(e,k-1)}"
    if r<.85: return f"({W_(e,k-1)}).toUInt8"
    if r<.93: return f"(if {C_(e,k-1)} then {B(e,k-1)} else {B(e,k-1)})"
    return f"g ({B(e,k-1)})"
def W_(e,k):
    r=R.random(); v=[n for n,t in e if t=="w"]
    if k<=0 or r<.3: return R.choice(v) if v and R.random()<.8 else str(R.choice([0,1,3,300,1000]))
    if r<.7: return f"({W_(e,k-1)} {R.choice('+ - * / % &&& <<< >>>'.split())} {W_(e,k-1)})"
    if r<.9: return f"({B(e,k-1)}).toUInt64"
    return f"h ({W_(e,k-1)})"
def C_(e,k): f=R.choice([B,W_]); return f"{f(e,k)} {R.choice(['<','==','≤','='])} {f(e,k)}"
def prog():
    e=[("b","b"),("c","w"),("d","b")]; s=""
    for y in R.sample("yzuv",R.choice([0,1,1,2])):
        t=R.choice("bbw"); a=R.choice([""," : UInt8" if t=="b" else " : UInt64"]); s+=f"let {y}{a} := {(B if t=='b' else W_)(e,2)}; "; e.append((y,t))
    T=R.choice(["UInt8","UInt8","UInt64","List UInt8"]); x={"UInt8":lambda:B(e,3),"UInt64":lambda:W_(e,3),"List UInt8":lambda:R.choice([f"[{B(e,2)}, {B(e,1)}]",f"({B(e,2)}) :: [{B(e,1)}]",f"[{B(e,1)}] ++ [{B(e,2)}]"])}[T]()
    a="(rd x 0).toUInt8 (rd x 1 * 5) (rd x 2).toUInt8"; o={"UInt8":f"[f {a}]","UInt64":f"[(f {a}).toUInt8, (f {a} >>> 8).toUInt8]","List UInt8":f"f {a}"}[T]
    return f"def g (a : UInt8) : UInt8 := a + 1\ndef h (a : UInt64) : UInt64 := a + 1\ndef f (b : UInt8) (c : UInt64) (d : UInt8) : {T} := {s}{x}\n{M}{o}\n"
def hurt(t):
    w=re.findall(r"\w+|::|\+\+|:=|<<<|>>>|&&&|[^\w\s]|\s+",t); i=[j for j,x in enumerate(w) if x.strip() and x!="def"]; a=R.choice(i); k=R.choice(["swap","drop","dup","rep","rep","rep","type","type"])
    if k=="swap": b=R.choice(i); w[a],w[b]=w[b],w[a]
    elif k=="drop": w[a]=""
    elif k=="dup": w[a]+=" "+w[a]
    elif k=="rep": w[a]=R.choice(["b","c","d","x","g","h","3","300","+","/","toUInt8","toUInt64","(b)","b.toUInt64","c.toUInt8","(3 : UInt8)","_"])
    else:
        j=[n for n in i if w[n] in ("UInt8","UInt64","toUInt8","toUInt64")]; n=R.choice(j); w[n]={"UInt8":"UInt64","UInt64":"UInt8","toUInt8":"toUInt64","toUInt64":"toUInt8"}[w[n]]
    return "".join(w)
def programs(N,seed):
    R.seed(seed); T=[]
    for i in range(N):
        p=prog()
        if i%3: p=hurt(p)
        if i%6==5: p=hurt(p)
        # no number shifted by a number: as a `Nat` it can have 10^32 bits, and Lean's evaluation gives up without a word
        T.append(re.sub(r"(\d+\)*\s*)<<<(?=[\s(]*\d)",r"\1+",p))
    return T
if __name__=="__main__":
    CHK,W,N,SEED=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); n=list(HAND); T=[HAND[k]+"\n" for k in n]+programs(N,SEED); C=collections.Counter(); bad=0; G={}
    for i,(t,(a,w),(b,e)) in enumerate(zip(T,both.nano(CHK,W,T),both.lean(W,T))):
        s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; C[("hand " if i<len(n) else "right " if (i-len(n))%3==0 else "spoiled ")+s]+=1; bad+=s=="WRONG"
        if s=="WRONG" and bad<9: print("WRONG",n[i] if i<len(n) else f"{W}/{i}.lean",repr(a)[:60],repr(b or e)[:80])
        if s=="gap" and i<len(n): G.setdefault(w[:8],[]).append(n[i])
    print("hand, refused, valid:",G); print("UInt8:",dict(sorted(C.items())),"wrong",bad); assert C["right same"]*6>N//3 or N<100,"too few accepted"; sys.exit(1 if bad else 0)
