#!/usr/bin/env python3
"""blk.py CHECK DIR SEED N : programs over UInt64 whose lets hold blocks (match, let, if around them; or-patterns, two scrutinees, nested, literal scrutinees, tuples), and later uses
that need or fix a type (shifts, `<`, plain numbers, telltales).  Accepted => Lean accepts, same outputs."""
import os,random,re,subprocess,sys
from multiprocessing import Pool
PRE=open(os.path.dirname(os.path.abspath(__file__))+"/../../../../Nano/Main/Prelude.lean").read()+"\n"; B=250
HELP="def h (c : UInt64) : UInt64 := c * 3 + 1\ndef hp (c d : UInt64) : UInt64 × UInt64 := (d - c, c)\n"
MAIN="\ndef w8 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8\n  | 0, x, o, v => o\n  | n + 1, x, o, v => w8 n x (put o v) (v >>> 8)\ndef m (x : List UInt8) : List UInt8 := w8 8 x [] (g (rd x 0) (rd x 1 <<< 57))\n"
class G:
    def __init__(s,r): s.r=r; s.v=["a","b"]; s.c=0
    def p(s,x): return s.r.random()<x
    def n(s): return s.r.choice(["0","1","2","3","5","63","64","(3 - 5)","(1 + 2)","(if a < b then 1 else 2)"])
    def t(s):
        v=s.r.choice(s.v[-4:]+["a","b"]); return s.r.choice([v]*6+[f"(h {v})","(h 3)",f"({v} + b)",f"(h ({v} + 1))",f"(if a < b then {v} else b)",f"(if {v} < 5 then a else b)"])
    def res(s,d):
        """a result of a block"""
        q=s.r.random()
        if q<.5: return s.t()
        if q<.6: return s.n()
        if q<.75: return f"{s.t()} {s.r.choice('+-*/%')} {s.r.choice([s.n(),s.t()])}"
        if q<.8: return f"{s.n()} {s.r.choice('+-*')} {s.t()}"
        if q<.85: return f"({s.t()} {s.r.choice(['<<<','>>>'])} {s.r.choice([s.n(),s.t()])})"
        if q<.93 and d>0: return f"({s.blk(d-1)})"
        return f"(if {s.t()} < {s.r.choice([s.n(),s.t()])} then {s.t()} else {s.r.choice([s.t(),s.n()])})"
    def sc(s): return s.r.choice([s.t()]*5+[s.n(),f"{s.t()} + 1",f"{s.t()} / {s.n()}",f"({s.t()} >>> 1)","(h (b + 1))"])
    def blk(s,d):
        q=s.r.random()
        if q<.45: return f"match {s.sc()} with | {s.r.choice(['0','1','63','0 | 7'])} => {s.res(d)} | {s.r.choice(['_','_','q'])} => {s.res(d)}"
        if q<.6: return f"match {s.sc()}, {s.sc()} with | {s.r.choice(['0, 1','0, _','_, 3'])} => {s.res(d)} | _, _ => {s.res(d)}"
        if q<.85:
            s.c+=1; z=f"z{s.c}"; v=s.r.choice([s.t(),s.t(),s.res(d),f"({s.blk(d-1)})" if d>0 else s.t()]); o=s.v; s.v=o+[z]*3; e=s.res(d); s.v=o; ty=" : UInt64" if s.p(.15) else ""; return f"let {z}{ty} := {v}; {e}"
        return f"if {s.t()} < {s.t()} then {s.res(d)} else ({s.blk(d-1) if d>0 else s.t()})"
    def use(s):
        v=s.v[-1]; q=s.r.random()
        T=[f"if {v} - 1 - {v} < 1 then 1 else 2",f"match {v} - 1 - {v} with | 0 => 1 | _ => 2",f"if 0 - 1 < {v} - {v} + 1 then 1 else 2",f"if {v} < {s.n()} then 1 else 2",f"if {s.n()} < {v} then a else 2",f"{v} >>> 1",f"1 <<< {v}",f"b <<< {v}",f"{v} + {s.n()}",f"h {v}",v,"a",f"if {v} == {s.n()} then 1 else 2",f"{s.n()} - {v}",f"match {v} with | 0 => 1 | _ => 2",f"(b >>> 1) + {v}",f"{v} + (b >>> 1)"]
        return s.r.choice(T) if q<.7 else s.res(1)
    def prog(s):
        out=""
        for _ in range(s.r.choice([1,1,2,3])):
            s.c+=1; k=f"k{s.c}"; q=s.r.random()
            if q<.62: out+=f"  let {k}{' : UInt64' if s.p(.3) else ''} := {s.r.choice(['({})','({})','{}'])}".format(s.blk(s.r.choice([0,1,1,2])))+";\n"
            elif q<.72: s.c+=1; k2=f"k{s.c}"; out+=f"  let ({k}, {k2}) := "+s.r.choice([f"({s.res(1)}, {s.t()})",f"(match {s.sc()} with | 0 => ({s.res(0)}, {s.t()}) | _ => ({s.t()}, {s.res(0)}))",f"(let y := {s.t()}; hp y {s.t()})"])+";\n"; s.v.append(k2)
            else: out+=f"  let {k} := {s.use()};\n"
            s.v.append(k)
        g=f"def g (a b : UInt64) : UInt64 :=\n{out}  {s.use()}\n"; return g,HELP+g+MAIN
INS=[[0,0],[1,2],[3,1],[63,7],[200,5],[9,64]]
def job(z):
    C,D,seed,k=z; P=[G(random.Random(f"{seed}/{i}")).prog() for i in range(k,k+B)]; T=f"{D}/{k}"; open(T+".ins","w").write("\n".join(" ".join(map(str,i)) for i in INS)+"\n")
    for i,(_,t) in enumerate(P): open(f"{T}.{i}","w").write(t)
    open(T+".list","w").write("".join(f"{T}.{i}\n" for i in range(B))); R=[l.split(" ",1)[1].strip() for l in subprocess.run([C,T+".list",T+".ins"],capture_output=True,text=True,check=True).stdout.splitlines()]; assert len(R)==B
    s=PRE; rng=[]
    for i,(g,t) in enumerate(P): a=s.count("\n")+1; s+=f"namespace P{i}\n{t}"+"".join(f"#eval IO.println (\"@{i} {j} \" ++ \" \".intercalate ((m {x}).map fun b => toString b.toNat))\n" for j,x in enumerate(INS))+f"end P{i}\n"; rng.append((a,s.count("\n")))
    open(T+".lean","w").write(s); o=subprocess.run(["lean","-DmaxErrors=1000000","-Dlinter.all=false",T+".lean"],capture_output=True,text=True).stdout
    err={int(x) for x in re.findall(r"\.lean:(\d+):\d+: error",o)}; val={(int(a),int(b)):c for a,b,c in re.findall(r"(?m)^@(\d+) (\d+) ([\d ]+)$",o)}; res=[]; bad=[]
    for i,(g,t) in enumerate(P):
        rej=any(rng[i][0]<=e<=rng[i][1] for e in err); ok=R[i].startswith("ok")
        if not rej: assert all((i,j) in val for j in range(len(INS))),(T,i)
        res.append((ok,rej))
        if ok and rej: bad.append(("LEAN REJECTS",g))
        elif ok:
            v=R[i].split("= ",1)[1].split(";"); d=[INS[j] for j in range(len(INS)) if v[j]!=val[i,j]]
            if d: bad.append(("WRONG VALUE",g))
    return res,bad
C,D,seed,N=sys.argv[1],os.path.abspath(sys.argv[2]),sys.argv[3],int(sys.argv[4]); os.makedirs(D,exist_ok=True)
with Pool(int(os.environ.get("JOBS","4"))) as p: o=p.map(job,[(C,D,seed,k) for k in range(0,N,B)],chunksize=1)
res=[x for a,_ in o for x in a]; bad=[x for _,b in o for x in b]
print(f"{len(res)} programs; Lean accepts {sum(not r for _,r in res)}; the rule accepts {sum(k for k,_ in res)}; wrong accepts {sum(b[0][0]=='L' for b in bad)}, wrong values {sum(b[0][0]=='W' for b in bad)}")
for b in sorted(bad,key=lambda b:len(b[1]))[:int(os.environ.get("SHOW","10"))]: print(b[0]); print(b[1])
sys.exit(1 if bad else 0)
