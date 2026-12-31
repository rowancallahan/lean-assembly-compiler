#!/usr/bin/env python3
"""fuzz.py CHECK W N SEED: step 3 of ARRAYS.md, arrays: N random programs with arrays of UInt64, UInt32, UInt8 and ByteArray (two thirds spoiled); rules against Lean, verdicts and values.
Every array a program makes goes into the output whole, with its size.  UNPROVEN test glue."""
import collections,os,random,re,sys; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H+"/../lists"); import both
both.INP=[[],[1,2,3,4],[255,255,255,255],[2,3,9,31],[0,255,1,128,7,7,7]]
R=random.Random(0)
A={"a64":("Array UInt64","u64"),"a32":("Array UInt32","u32"),"a8":("Array UInt8","u8"),"ba":("ByteArray","u8")}; Y={"u64":"UInt64","u32":"UInt32","u8":"UInt8"}
NUM={"u64":[0,1,3,255,300,2**32,2**64-1],"u32":[0,1,3,255,300,2**32-1],"u8":[0,1,3,200,255]}
def names(e,t): return [n for n,u in e if u==t]
def I(e,k):
    """an index: a `Nat`"""
    r=R.random(); v=names(e,"nat")
    if r<.2: return str(R.choice([0,1,2,3,7]))
    if r<.4 and v: return R.choice(v)
    if r<.75: t=R.choice(list(Y)); n=names(e,t); return R.choice(n)+".toNat" if n else "0"
    t=R.choice(list(Y)); return f"({let(E(t,e,k-1),t,e)}).toNat"
def let(s,t,e):
    """no conversion of numbers alone (`(3).toUInt8`): refused on purpose, also without arrays"""
    v=names(e,t); return s if re.search("[a-z]",s) or not v else f"{R.choice(v)} + {s}"
def E(t,e,k):
    r=R.random(); v=names(e,t); ar=[(n,u) for n,u in e if u in A and A[u][1]==t]
    if k<=0 or r<.2: return R.choice(v) if v and R.random()<.8 else str(R.choice(NUM[t]))
    if r<.5 and ar:
        n,u=R.choice(ar); m=R.random(); i=I(e,k-1)
        if u=="ba" and m<.6: return f"({n}.get! {i if re.fullmatch('[a-z0-9]+',i) or i[0]=='(' else '('+i+')'})" if R.random()<.8 else f"{n}.get! {i}"
        if u!="ba" and m<.35: return f"({n}.getD {i} {R.choice(['0','0',at(E(t,e,0)),'7'])})"
        return f"{n}[{i}]!"
    if r<.7: return f"({E(t,e,k-1)} {R.choice('+ - * / % &&& ||| ^^^ >>>'.split())} {E(t,e,k-1)})"
    if r<.78 and t!="u8": ar=[n for n,u in e if u in A]; return f"{R.choice(ar)}.size.to{Y[t]}" if ar else "1"
    if r<.9: u=R.choice([x for x in Y if x!=t]); return f"({let(E(u,e,k-1),u,e)}).to{Y[t]}"
    return f"(if {C(e,k-1)} then {E(t,e,k-1)} else {E(t,e,k-1)})"
def C(e,k):
    ar=[n for n,u in e if u in A]
    if ar and R.random()<.5: return f"{I(e,k)} {R.choice(['<','≥','==','='])} {R.choice(ar)}.size"
    t=R.choice(list(Y)); return f"{E(t,e,k)} {R.choice(['<','≤','=='])} {E(t,e,k)}"
def at(s): return s if re.fullmatch(r"[\w.]+",s) or s[0]=="(" else f"({s})"
def G(t,e,k,used):
    """an array of type `t`; an array of `e` is given away at most once (`used`)"""
    r=R.random(); u=A[t][1]; v=[n for n in names(e,t) if n not in used]
    if v and (k<=0 or r<.25): n=R.choice(v); used.add(n); return n
    if k<=0 or r<.4:
        if t=="ba": return "ByteArray.empty"
        return R.choice(["#[]","#["+", ".join(E(u,e,1) for _ in range(R.randint(1,4)))+"]",f"(Array.replicate {R.choice([0,3,9])} {at(E(u,e,1))})","Array.empty"])
    f=[n for n in e if n[0] not in used]
    if r<.65: x=at(E(u,f,k-1)); return f"({G(t,e,k-1,used)}.push {x})"
    if r<.9: i,x=at(I(f,k-1)),at(E(u,f,k-1)); return f"({G(t,e,k-1,used)}.{'set!' if t=='ba' or R.random()<.6 else 'setIfInBounds'} {i} {x})"
    c=C(f,1); a,b=set(used),set(used); x,y=G(t,e,k-1,a),G(t,e,k-1,b); used|=a|b; return f"(if {c} then {x} else {y})"
SH="".join(f"def s{t} : Nat → {T} → UInt64 → UInt64 → UInt64\n  | 0, a, i, h => h\n  | n + 1, a, i, h => s{t} n a (i + 1) (h * 31 + ({f'a.get! i.toNat' if t=='ba' else 'a.getD i.toNat 0'}){'' if u=='u64' else '.toUInt64'} + 1)\n" for t,(T,u) in A.items())
def prog():
    t=R.choice(list(A)); t2=R.choice(list(A)); e=[("a",t),("b",t2),("p","u64"),("q","u32"),("r","u8")]; s=""; used=set()
    for y in R.sample("cdgh",R.choice([0,1,2,3])):
        z=R.random(); f=[n for n in e if n[0] not in used]
        if z<.45: k=R.choice(list(A)); s+=f"  let {y} : {A[k][0]} := {G(k,e,2,used)}\n"; e.append((y,k))
        elif z<.6: s+=f"  let {y} := {R.choice(names(f,'u64'))}.toNat\n"; e.append((y,"nat"))
        else: k=R.choice(list(Y)); s+=f"  let {y} : {Y[k]} := {E(k,f,2)}\n"; e.append((y,k))
    o=R.choice(list(A)); x=G(o,e,2,used)
    loop=R.random()<.3
    H=f"(a : {A[t][0]}) (b : {A[t2][0]}) (p : UInt64) (q : UInt32) (r : UInt8)"
    d=SH+f"def f {H} : {A[o][0]} :=\n{s}  {x}\n"
    if loop:
        u={"b"} ; w=set(u); g=G(t,[("a",t),("b",t2),("p","u64"),("q","u32"),("r","u8")],2,w); v="b"
        d+=f"def l : Nat → {A[t][0]} → {A[t2][0]} → UInt64 → UInt32 → UInt8 → {A[t][0]}\n  | 0, a, b, p, q, r => a\n  | n + 1, a, b, p, q, r => l n {at(g)} b (p + 1) (q * 3) (r + 7)\n"
    mk=lambda t: {"a64":"#[7, 9, 2000]","a32":"#[p2, 300]","a8":"#[1, 200, 3]","ba":"x.toByteArray"}[t].replace("p2","(rd x 1).toUInt32")
    a1=f"(l 5 {mk(t)} {mk(t2)} (rd x 0) 5 6)" if loop else mk(t)
    return d+f"def m (x : List UInt8) : List UInt8 :=\n  let z := f {a1} {mk(t2)} (rd x 0) (rd x 1).toUInt32 (rd x 2).toUInt8\n  let h := s{o} 12 z 0 z.size.toUInt64\n  [h.toUInt8, (h >>> 8).toUInt8, (h >>> 16).toUInt8]\n"
def hurt(t):
    h,t=t[:len(SH)],t[len(SH):]; w=re.findall(r"\w+!?|:=|=>|→|#\[|\]!|&&&|>>>|[^\w\s]|\s+",t); i=[j for j,x in enumerate(w) if x.strip() and x!="def"]; a=R.choice(i); k=R.choice(["swap","drop","dup","rep","rep","rep","type","type","space"])
    if k=="swap": b=R.choice(i); w[a],w[b]=w[b],w[a]
    elif k=="drop": w[a]=""
    elif k=="dup": w[a]+=" "+w[a]
    elif k=="space": w[a]+=" "
    elif k=="rep": w[a]=R.choice(["a","b","p","q","r","c","z","0","1","300","]","]!","[","#[","get!","set!","push","size","toNat","toUInt64","toUInt32","p.toNat","a[0]!","a.size","(1 + p)","#[]","ByteArray","UInt32"])
    else: j=[n for n in i if w[n] in ("Array","ByteArray","UInt64","UInt32","UInt8","toUInt64","toUInt32","toUInt8","toNat")]; n=R.choice(j); w[n]=R.choice(["Array","ByteArray","UInt64","UInt32","UInt8","toUInt64","toUInt32","toUInt8","toNat"])
    return h+"".join(w)
def programs(N,seed):
    global R; R=random.Random(seed); T=[]
    for i in range(N):
        p=prog(); p=hurt(p) if i%3 else p; T.append(hurt(p) if i%6==5 else p)
    return T
if __name__=="__main__":
    CHK,W,N,seed=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); T=programs(N,seed); C_=collections.Counter(); S=collections.Counter(); bad=0
    for i,(t,(a,u),(b,e)) in enumerate(zip(T,both.nano(CHK,W,T),both.lean(W,T,60))):
        s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; k="right" if i%3==0 else "spoiled"; C_[k+" "+s]+=1; bad+=s=="WRONG"
        if s=="gap" and k=="right": S[u[:7]]+=1
        if s=="WRONG": print("WRONG",f"{W}/{i}.lean",repr(a)[:70],repr(b or e)[:90])
        if k=="right" and b is None and "-v" in sys.argv: print("generator:",f"{W}/{i}.lean",e[:100])
    print("arrays:",dict(sorted(C_.items())),"refused by stage",dict(S),"bad",bad); assert N<100 or C_["right same"]*12>N,"too few accepted"; sys.exit(1 if bad else 0)
