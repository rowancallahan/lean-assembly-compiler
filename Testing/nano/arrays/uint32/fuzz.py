#!/usr/bin/env python3
"""fuzz.py CHECK W N SEED: step 2 of ARRAYS.md, `UInt32` as a type: programs by hand (`P` must be taken) and N random ones that mix UInt32, UInt64 and UInt8 (two thirds spoiled); rules against Lean, verdicts and values.  UNPROVEN test glue."""
import collections,os,random,re,sys; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H+"/../../lists"); import both
both.INP=[[],[1,2,3,4],[255,255,255,255],[200,3,9,31],[0,255,1,128]]
W="def w (x : List UInt8) (i : UInt64) : UInt32 := ((rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24))).toUInt32\ndef o (a : UInt32) : List UInt8 := [a.toUInt8, (a >>> 8).toUInt8, (a >>> 16).toUInt8, (a >>> 24).toUInt8]\n"
def F(e,ty="UInt32"): return W+f"def f (a b : UInt32) (c : UInt64) (d : UInt8) : {ty} :=\n  {e}\ndef m (x : List UInt8) : List UInt8 := "+{"UInt32":"o (f (w x 0) (w x 1) (rd x 2) (rd x 3).toUInt8)","UInt64":"o (f (w x 0) (w x 1) (rd x 2) (rd x 3).toUInt8).toUInt32 ++ o ((f (w x 0) (w x 1) (rd x 2) (rd x 3).toUInt8) >>> 32).toUInt32","UInt8":"[f (w x 0) (w x 1) (rd x 2) (rd x 3).toUInt8]"}[ty]+"\n"
P={f"op {q}":F(f"a {q} b") for q in "+ - * / % &&& ||| ^^^ <<< >>>".split()}
P|={f"op {q} number":F(f"a {q} 35") for q in "+ - * / % &&& ||| ^^^ <<< >>>".split()}
P|={f"number {q}":F(f"4000000000 {q} b") for q in "+ - * / % &&& ||| ^^^ <<< >>>".split()}
# the bits above 32 of a result: seen only by what is computed from it
for q in "+ - * <<<".split(): P|={f"over {q} /":F(f"(a {q} b) / 3"),f"over {q} >>>":F(f"(a {q} b) >>> 1"),f"over {q} <":F(f"if a {q} b < 5 then 1 else 2"),f"over {q} to 64":F(f"(a {q} b).toUInt64","UInt64"),f"over {q} let":F(f"let y := a {q} (b + 1)\n  y % 1000")}
P|={"over toUInt32":F("(c * 77777777777).toUInt32 / 3"),"over toUInt8":F("a.toUInt8 / 3","UInt8"),"over >>> 40":F("a >>> (b ||| 33)"),"over <<< 40":F("(a <<< (b ||| 33)) / 3")}
P|={f"cmp {q}":F(f"if a {q} b then 1 else 4294967295") for q in "< ≤ == != > ≥".split()}
P|={"to 64":F("a.toUInt64 + 4294967295","UInt64"),"to 64 paren":F("(a + b).toUInt64","UInt64"),"to 8":F("(a >>> 3).toUInt8","UInt8"),"to 8 name":F("a.toUInt8 + d","UInt8"),"byte to 32":F("d.toUInt32 <<< 24"),"64 to 32":F("(c * 99999999999).toUInt32"),"64 name to 32":F("c.toUInt32 - 1"),
"let typed":F("let x : UInt32 := a + 1\n  let y : UInt32 := 16777216\n  x * y"),"let big":F("let y : UInt32 := 4294967295\n  a * y"),"ascr":F("a + (4000000000 : UInt32)"),"neg":F("-a"),"compl":F("~~~a"),"min":F("min a (max b 7)"),"0-1":F("0 - 1 + a"),
"loop":W+"def f : Nat → UInt32 → UInt32 → UInt32\n  | 0, a, b => a\n  | n + 1, a, b => f n (a * 33 ^^^ b) (b + 1)\ndef m (x : List UInt8) : List UInt8 := o (f 50 (w x 0) 5381)\n",
"pair":W+"def f (a : UInt32) : UInt32 × UInt32 := (a + 1, a * 3)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (w x 0); o p ++ o q\n","def const":W+"def K : UInt32 := 3988292384\ndef m (x : List UInt8) : List UInt8 := o (K ^^^ w x 0)\n",
"in a list":F("a","UInt32").replace("o (f","[").split("def m")[0]+"def m (x : List UInt8) : List UInt8 := [(w x 0).toUInt8, (w x 0 >>> 8).toUInt8, 3]\n",
"rowStart":W+"def r (K c i p : UInt32) : UInt32 :=\n  let SH : UInt32 := 1048576\n  let a := if p > 0 then p - 1 else 0\n  let b := if i + c < SH then SH - (i + c) else 0\n  min K (max a b)\ndef m (x : List UInt8) : List UInt8 := o (r 15 (1048576 - w x 0) 1 0)\n",
"adler":W+"def f : Nat → List UInt8 → UInt64 → UInt32 → UInt32 → UInt32\n  | 0, x, i, a, b => (b <<< 16) ||| a\n  | n + 1, x, i, a, b => let a2 := (a + (rd x i).toUInt32) % 65521; f n x (i + 1) a2 ((b + a2) % 65521)\ndef m (x : List UInt8) : List UInt8 := o (f (len' x) x 0 1 0)\n",
"crc":W+"def k : Nat → UInt32 → UInt32\n  | 0, c => c\n  | n + 1, c => k n (if c &&& 1 == 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1)\ndef f : Nat → List UInt8 → UInt64 → UInt32 → UInt32\n  | 0, x, i, c => c\n  | n + 1, x, i, c => f n x (i + 1) (k 8 (c ^^^ (rd x i).toUInt32))\ndef m (x : List UInt8) : List UInt8 := o ((f (len' x) x 0 0xFFFFFFFF) ^^^ 0xFFFFFFFF)\n"}
X={"mix 64":F("a + c"),"mix 8":F("a + d"),"mix cmp":F("if a < c then 1 else 2"),"mix if":F("if a < b then a else c"),"huge":F("a + 4294967296"),"huge cmp":F("if a < 4294967296 then 1 else 2"),"huge let":F("let y : UInt32 := 4294967296\n  y"),"huge const":F("5000000000"),
"put 32":W+"def m (x : List UInt8) : List UInt8 := put [] (w x 0)\n","rd by 32":W+"def m (x : List UInt8) : List UInt8 := put [] (rd x (w x 0))\n","element 32":W+"def m (x : List UInt8) : List UInt8 := [w x 0]\n","element 32 cons":W+"def m (x : List UInt8) : List UInt8 := w x 0 :: []\n","element 32 sum":W+"def m (x : List UInt8) : List UInt8 := [w x 0 + 1]\n","element 32 let":W+"def m (x : List UInt8) : List UInt8 := let a := w x 0; [a]\n",
"result 64":F("a","UInt64"),"result 8":F("a","UInt8"),"32 to 32":F("a.toUInt32"),"64 to 64":F("c.toUInt64","UInt64"),"8 to 8":F("d.toUInt8","UInt8"),"arg":F("a").replace("(rd x 2) (rd","(w x 2) (rd"),"bpush":W+"def m (x : List UInt8) : List UInt8 := put [] (bget (bpush bnew (w x 0)) 0)\n","nat":F("let y := 3\n  a + y"),"nat big":F("let y := 300\n  a + y"),
"struct":W+"structure P where\n  a : UInt32\n  b : UInt64\ndef f (p : P) : UInt32 := p.a\ndef m (x : List UInt8) : List UInt8 := o (f ⟨w x 0, 1⟩)\n","tuple Bool":W+"def f (a : UInt32) : UInt32 × Bool := (a, true)\ndef m (x : List UInt8) : List UInt8 := let (p, q) := f (w x 0); if q then o p else []\n",
"match":F("match a with | 0 => b | 300 => 5 | _ => a"),"shift of number":F("1 <<< a"),"late type":F("(3 + (a >>> 1)).toUInt64","UInt64"),"late type 2":F("(3 + (c >>> 1)).toUInt32"),"numbers to 32":F("(5 - 7).toUInt32"),"number to 32":F("(5).toUInt32"),"toNat":F("if a.toNat < 5 then 1 else 2"),"ofNat":F("UInt32.ofNat 5 + a"),"name UInt32":"def UInt32 (a : UInt64) : UInt64 := a\ndef m (x : List UInt8) : List UInt8 := put [] (UInt32 3)\n","var toUInt32":W+"def toUInt32 (a : UInt64) : UInt64 := a\ndef m (x : List UInt8) : List UInt8 := put [] (toUInt32 3)\n"}
# valid, refused like the same text with `UInt8`: a number as the left side of a shift, two numbers in front, `-a`, `~~~a`
KNOWN=["number <<<","number >>>","neg","compl","0-1"]
R=random.Random(0)
Y={"a":"UInt32","c":"UInt64","d":"UInt8"}
NUM={"a":[0,1,3,31,33,255,300,65521,16777216,4294967295,4294967296],"c":[0,1,3,40,300,4294967295,4294967297,2**64-1],"d":[0,1,3,9,200,255,256]}
def E(t,e,k):
    """an expression of type `t`: `a` UInt32, `c` UInt64, `d` UInt8; `e`: the names with their types"""
    r=R.random(); v=[n for n,u in e if u==t]
    if k<=0 or r<.25: return R.choice(v) if v and R.random()<.75 else str(R.choice(NUM[t]))
    if r<.7: o=R.choice('+ - * / % &&& ||| ^^^ <<< >>>'.split()); s=f"{E(t,e,k-1)} {o} {E(t,e,0 if o=='<<<' else k-1)}"; return f"({s})" if r<.62 else s
    if r<.85: u=R.choice([x for x in Y if x!=t]); w=[n for n,z in e if z==u]; return f"{R.choice(w)}.to{Y[t]}" if w and R.random()<.4 else f"({E(u,e,k-1)}).to{Y[t]}"
    if r<.93: u=R.choice("acd"); return f"(if {E(u,e,k-1)} {R.choice(['<','==','≤','=','≥'])} {E(u,e,k-1)} then {E(t,e,k-1)} else {E(t,e,k-1)})"
    return f"(g{t} ({E(t,e,k-1)}))" if R.random()<.7 else f"({R.choice(['min','max'])} {R.choice(v) if v else 3} ({E(t,e,k-1)}))"
def prog():
    e=[("a","a"),("b","a"),("c","c"),("d","d")]; s=""
    for y in R.sample("yzuv",R.choice([0,1,1,2])):
        t=R.choice("aaacd"); s+=f"let {y}{R.choice(['',' : '+Y[t]])} := {E(t,e,2)}; "; e.append((y,t))
    t=R.choice("aaacd"); A="(w x 0) (w x 1) (rd x 2 * 77777777777) (rd x 3).toUInt8"; G="".join(f"def g{u} (n : {Y[u]}) : {Y[u]} := n * 3 + 1\n" for u in Y)
    f=f"def f (a b : UInt32) (c : UInt64) (d : UInt8) : {Y[t]} := {s}{E(t,e,3)}\n"
    if R.random()<.25: f=f"def f : Nat → UInt32 → UInt32 → UInt64 → UInt8 → {Y[t]}\n  | 0, a, b, c, d => {s}{E(t,e,2)}\n  | n + 1, a, b, c, d => {s}f n ({E('a',e,2)}) ({E('a',e,1)}) ({E('c',e,1)}) ({E('d',e,1)})\n"; A="4 "+A
    o={"a":f"o (f {A})","c":f"let r := f {A}; o r.toUInt32 ++ o (r >>> 32).toUInt32","d":f"[f {A}]"}[t]
    return W+G+f+"def m (x : List UInt8) : List UInt8 := "+o+"\n"
def hurt(t):
    h,t=t[:len(W)],t[len(W):]; w=re.findall(r"\w+|::|\+\+|:=|<<<|>>>|&&&|[^\w\s]|\s+",t); i=[j for j,x in enumerate(w) if x.strip() and x!="def"]; a=R.choice(i); k=R.choice(["swap","drop","dup","rep","rep","rep","type","type","type"])
    if k=="swap": b=R.choice(i); w[a],w[b]=w[b],w[a]
    elif k=="drop": w[a]=""
    elif k=="dup": w[a]+=" "+w[a]
    elif k=="rep": w[a]=R.choice(["a","b","c","d","x","ga","gc","3","300","4294967295","4294967296","+","/","toUInt8","toUInt32","toUInt64","(b)","b.toUInt64","c.toUInt32","d.toUInt32","(3 : UInt32)","_"])
    else: j=[n for n in i if re.fullmatch(r"(to)?UInt(8|32|64)",w[n]) and "".join(w[max(0,n-2):n])!="List "]; n=R.choice(j); w[n]=re.sub(r"UInt\d+",R.choice(["UInt8","UInt32","UInt64"]),w[n])
    return h+"".join(w)
def programs(N,seed):
    global R; R=random.Random(seed); T=[]
    while len(T)<N:
        p=prog(); p=hurt(p) if len(T)%3 else p; p=hurt(p) if len(T)%6==5 else p
        # a number shifted by a number is a `Nat` for Lean and can have 10^10 digits, and its evaluation never ends: with a `<<<` no large numbers, and no amount that is computed
        q=p[len(W):].replace("77777777777","")
        if "<<<" not in q or not re.search(r"\d{4}|<<< \([^)]*(<<<|\*)",q): T.append(p)
    return T
if __name__=="__main__":
    CHK,WD,N,seed=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); n=[*P,*X]; T=[*P.values(),*X.values()]+programs(N,seed); C=collections.Counter(); G=collections.Counter(); bad=0
    for i,(t,(a,u),(b,e)) in enumerate(zip(T,both.nano(CHK,WD,T),both.lean(WD,T))):
        s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; k="must" if i<len(P) else "hand" if i<len(n) else "right" if (i-len(n))%3==0 else "spoiled"; C[k+" "+s]+=1; bad+=s=="WRONG"
        if s=="gap": G[u[:9]]+=1
        if s=="WRONG": print("WRONG",n[i] if i<len(n) else f"{WD}/{i}.lean",repr(a)[:70],repr(b or e)[:90])
        if k=="must" and s!="same" and n[i] not in KNOWN: print("NOT TAKEN",n[i],u[:40],e[:60]); bad+=1
    print("UInt32:",dict(sorted(C.items())),"gaps by stage",dict(G),"bad",bad); assert N<100 or C["right same"]*8>N//3,"too few accepted"; sys.exit(1 if bad else 0)
