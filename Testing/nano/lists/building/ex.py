"""ex.py CHECK W N PART PARTS: every expression with up to N operations over [k], y, z, `::`, `++`, ( ), if, let; as a result of m, as a let value, as an argument, and as an arm"""
import os,sys,itertools,collections; sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import both
both.INP=[[],[7],[200,100]]
CHK,W=sys.argv[1:3]; os.makedirs(W,exist_ok=True); N,PA,PS=map(int,sys.argv[3:])
from functools import lru_cache
@lru_cache(None)
def G(n,z):
    if n==0: return ["[#]","y"]+(["z"] if z else [])
    o=[]
    for a in G(n-1,z): o+=["# :: "+a]+(["("+a+")"] if a[0]!="(" and len(a)>3 else [])
    for i in range(n):
        for a in G(i,z):
            for b in G(n-1-i,z):
                o+=[a+" ++ "+b,f"if rd x 0 == 7 then {a} else {b}"]
                if not z and not a.startswith(("let",)): pass
        if not z:
            for a in G(i,z):
                for b in G(n-1-i,True):
                    if "z" in b: o.append(f"let z := {a}; {b}")
    return list(dict.fromkeys(o))
def num(e):
    k=itertools.count(1); return "".join(str(next(k)) if c=="#" else c for c in e)
H="def g (y : Bytes) : List UInt8 := y ++ [77]\n"; X={"m":"def m (x : List UInt8) : List UInt8 := let y := put (put [] 98) 99; {}\n","arg":H+"def m (x : List UInt8) : List UInt8 := let y := put (put [] 98) 99; g ({})\n","let":"def m (x : List UInt8) : List UInt8 := let y := put (put [] 98) 99; let w := {}; w ++ [55] ++ w\n",
"arm":"def f : List UInt8 → List UInt8 → Bytes → List UInt8\n  | [], x, y => y\n  | b :: t, x, y => {}\ndef m (x : List UInt8) : List UInt8 := f x x (put [] 98)\n","left":"def m (x : List UInt8) : List UInt8 := let y := put (put [] 98) 99; {} ++ [66]\n"}
E=[num(e) for n in range(N+1) for e in G(n,False)]
T=[(x,e,c.format(e)) for x,c in X.items() for e in E if x!="arm"][PA::PS]; C=collections.Counter(); bad=[]
for i in range(0,len(T),1200):
    q=[t for _,_,t in T[i:i+1200]]
    for (x,e,t),(a,w),(b,er) in zip(T[i:i+1200],both.nano(CHK,W+f"/{PA}",q),both.lean(W+f"/{PA}",q,400)):
        s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; C[(x,s)]+=1
        if s=="WRONG": bad.append((x,e,a,b or er))
print(len(E),"expressions,",len(T),"programs"); 
for x in X: print(x,{s:n for (y,s),n in C.items() if y==x})
for b in bad[:15]: print("WRONG",b)
sys.exit(len(bad)>0)
