#!/usr/bin/env python3
"""holes.py CHECK W [_|types [PART OF]]: `_` in every place; or (`types`) every type and every method in the place of every other one.  Each program by hand of small.py, tuples.py, uint32/fuzz.py and hand.py that nano takes, with ONE word (name, number, type, method) replaced;
rules against Lean, verdicts and values.  Nano may refuse; it must not take what Lean refuses, nor give another value.  PART OF: only every OF-th program, from PART on.  UNPROVEN test glue."""
import collections,importlib.util,os,re,sys
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H+"/../lists"); import both
def mod(f):
    s=importlib.util.spec_from_file_location("m_"+re.sub(r"\W","_",f),H+"/"+f); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
def texts():
    T=[]
    for f in ("small.py","tuples.py","uint32/fuzz.py","hand.py"):
        m=mod(f); d=[getattr(m,n) for n in ("V","P","X","HAND") if isinstance(getattr(m,n,None),dict)]; assert d,f
        k=[t for x in d for t in x.values() if isinstance(t,str) and "def m " in t]; assert len(k)>=20,(f,len(k)); T+=[t.rstrip("\n")+"\n" for t in k]
    return list(dict.fromkeys(T))
WORD=re.compile(r"[A-Za-z%][\w']*[!?]?|\d+")
KEY={"def","structure","inductive","where","let","if","then","else","match","with","fun","deriving"}
TY=["UInt64","UInt32","UInt8","Nat","Bool","Buf","Bytes","ByteArray","Array UInt64","Array UInt32","Array UInt8","List UInt8"]; ME=["toUInt64","toUInt32","toUInt8","toNat","size","toList","get!","getD","set!","setIfInBounds","push"]
SW=re.compile(r"(?<![\w.])(?:(?:Array|List) UInt\d+|"+"|".join(TY[:8])+r")(?![\w.])|(?<=\.)(?:"+"|".join(map(re.escape,ME))+r")(?![\w!])")
def swaps(t): return [t[:m.start()]+w+t[m.end():] for m in SW.finditer(t) for w in (TY if m.group() in TY else ME) if w!=m.group()]
def holes(t): return [t[:m.start()]+"_"+t[m.end():] for m in WORD.finditer(t) if m.group() not in KEY]
if __name__=="__main__":
    CHK,W=map(os.path.abspath,sys.argv[1:3]); mode=sys.argv[3] if len(sys.argv)>3 else '_'; assert mode in ('_','types'); change=swaps if mode=='types' else holes; p,of=map(int,sys.argv[4:6]) if len(sys.argv)>4 else (0,1); both.INP=[[],[1,2,3,4],[255,7,200,31,9]]
    T=texts(); T=[t for t,(a,_) in zip(T,both.nano(CHK,W,T)) if a is not None]; assert len(T)>100,len(T)
    G=list(dict.fromkeys(h for t in T[p::of] for h in change(t))); N=both.nano(CHK,W,G); J=[i for i,(a,_) in enumerate(N) if a is not None]   # Lean is asked about the ones nano takes, and about every 20th other one
    K=sorted(set(J)|set(range(0,len(G),20))); L=dict(zip(K,both.lean(W,[G[i] for i in K]))); C=collections.Counter(); bad=0
    for i in K:
        a=N[i][0]; b,e=L[i]; s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; C[s]+=1; bad+=s=="WRONG"
        if s=="WRONG": print("WRONG",f"{W}/{i}.lean",repr(a)[:60],repr(b or e)[:100])
    print("holes:",len(T[p::of]),"programs,",len(G),"with one change ("+mode+"),",len(J),"taken;",dict(C),"bad",bad); assert len(J)>50; sys.exit(1 if bad else 0)
