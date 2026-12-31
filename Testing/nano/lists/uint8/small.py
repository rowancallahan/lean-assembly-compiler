"""small.py CHECK W SET PART PARTS: complete small sets for UInt8 (SET: one, two, conv), rules against Lean.  UNPROVEN test glue"""
import os,sys,itertools,collections; sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import both
both.INP=[[200,100],[7,9],[0,255],[255,3],[129,8]]
OPS="+ - * / % &&& ^^^ <<< >>>".split(); AT=["b","c","3","300"]
def chains(n,at=AT,ops=OPS):
    for a in itertools.product(at,repeat=n+1):
        for o in itertools.product(ops,repeat=n): yield " ".join(itertools.chain(*zip(a,o),[a[-1]]))
CT={ # contexts: result type, text
"res8":("UInt8","{E}"),"res64":("UInt64","{E}"),"let8":("UInt8","let y := {E}; y"),"letb":("UInt8","let y := {E}; y + b"),"letT":("UInt8","let y : UInt8 := {E}; y"),"cmp":("UInt8","if {E} < b then 1 else 2"),"cmpr":("UInt8","if b == {E} then 1 else 2"),
"arg":("UInt8","g ({E})"),"argh":("UInt64","h ({E})"),"to64":("UInt64","({E}).toUInt64"),"to8":("UInt8","({E}).toUInt8"),"let64":("UInt64","let y := {E}; y.toUInt64 + c"),"if8":("UInt8","if c < 9 then {E} else b"),"ifl":("UInt8","let y := if c < 9 then {E} else b; y"),"ifn":("UInt8","let y := if c < 9 then 5 else {E}; y"),
"par":("UInt8","({E}) >>> 1"),"parl":("UInt8","1 + ({E})"),"par64":("UInt64","({E}).toUInt64 + c"),
"el":("List UInt8","[{E}]"),"els":("List UInt8","[1, {E}]"),"cons":("List UInt8","({E}) :: []"),"cons0":("List UInt8","{E} :: x"),"app":("List UInt8","[{E}] ++ [b]"),"app2":("List UInt8","[1] ++ [{E}]"),"letl":("List UInt8","let y := [{E}]; y ++ x"),"letl2":("List UInt8","let y := x ++ [2, {E}]; y")}
def prog(ct,e):
    t,c=CT[ct]; o={"UInt8":"[f (rd x 0).toUInt8 (rd x 1)]","UInt64":"[(f (rd x 0).toUInt8 (rd x 1)).toUInt8, (f (rd x 0).toUInt8 (rd x 1) >>> 8).toUInt8]","List UInt8":"f x (rd x 0).toUInt8 (rd x 1)"}[t]
    return "def g (a : UInt8) : UInt8 := a + 1\ndef h (a : UInt64) : UInt64 := a + 1\n"+f"def f {'(x : List UInt8) ' if t[0]=='L' else ''}(b : UInt8) (c : UInt64) : {t} := {c.replace('{E}',e)}\ndef m (x : List UInt8) : List UInt8 := {o}\n"
def sets(n):
    if n=="one": return [(c,e) for e in [*AT,*chains(1)] for c in CT]
    if n=="two": return [(c,e) for e in chains(2,AT,"+ * / >>> <<< &&&".split()) for c in ("res8","let8","cmp","app2","to64")]
    if n=="conv":
        u=["g b","h c","g 3","c.toUInt8","b.toUInt64","(b + 1).toUInt64","(c + 1).toUInt8","(3 : UInt8)","(300 : UInt8)","(3 : UInt64)","(b)","(3)","(if c < 9 then b else 3)","(if c < 9 then 3 else b)","(let z := b; z + 1)","(5 >>> 1)","(b >>> c)","(b - 9)","(3).toUInt8","(3 + c).toUInt8","(3 + (c >>> 1)).toUInt8","(3 + (b >>> 1)).toUInt64"]
        return [(c,e) for e in [*u,*(f"{p} {o} {q}" for p in u for q in ["b","c","3"] for o in ["+","/",">>>","<<<"]),*(f"{q} {o} {p}" for p in u for q in ["b","c","3"] for o in ["+","%",">>>","<<<"])] for c in ("res8","res64","let8","letb","cmp","app2","els","to64","cons0")]
if __name__=="__main__":
    CHK,W,n,p,ps=*sys.argv[1:4],int(sys.argv[4]),int(sys.argv[5]); Q=sets(n)[p::ps]; C=collections.Counter(); G=collections.Counter(); shown=0; gaps={}
    for i in range(0,len(Q),3000):
        q=Q[i:i+3000]; T=[prog(*x) for x in q]
        for x,t,(a,w),(b,e) in zip(q,T,both.nano(CHK,W,T),both.lean(W,T)):
            s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; C[s]+=1
            if s=="gap": G[x[0]+" "+w[:8]]+=1; gaps.setdefault(x[0]+" "+w[:8],[]).append(x[1])
            if s=="WRONG" and shown<40: shown+=1; print("WRONG",x,"| nano",a,"| Lean",(b or e)[:70],flush=True)
        print(i+len(q),dict(C),flush=True)
    for k,v in G.most_common(): print("gap",k,v,gaps[k][:7])
    sys.exit(1 if C["WRONG"] else 0)
