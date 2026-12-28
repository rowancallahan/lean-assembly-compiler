#!/usr/bin/env python3
"""ctr_fuzz.py CHECK DIR SEED N : loops with the counter at any place, as clauses, as `match` on the parameter, as `fun`; mutants too, and defs named like the counter.
Accepted => Lean accepts, same outputs.  CHECK: numrule/check.lean's program.  A step of numrule/run.sh; its generator is also used by Testing/nano/expr/terms.py.  Testing/notes/COUNTER.md"""
import os,random,re,subprocess,sys,collections
from multiprocessing import Pool
PRE=open(os.path.dirname(os.path.abspath(__file__))+"/../../../../Nano/Main/Prelude.lean").read()+"\n"; B=100
T={"U":"UInt64","P":"UInt64 × UInt64","L":"List UInt8","B":"Buf"}
def prog(r):
    k=r.choice([1,1,2,2,3]); st=[r.choice("UUUUPB") for _ in range(k)]; 
    if r.random()<.4: st.insert(r.randrange(k+1),"L")
    j=r.randrange(len(st)+1); names=r.sample(["a","b","c","s","acc","x","k"],len(st)); res=r.choice("UUUP")
    form=r.choice(["clause","clause","match","match","fun","colon"]); cn=r.choice(["n","fuel","i"]); pn=r.choice([cn,"n","p","_"] if form!="clause" else ["n","p"]) 
    clash=r.random()   # one name for two things: the later binder wins, or Lean refuses the pattern
    if clash<.06: names[r.randrange(len(names))]=pn if r.random()<.6 else cn
    elif clash<.10: names[r.randrange(len(names))]=r.choice(["f","g",names[0]])
    elif pn in names: pn="q"
    us=[n for n,t in zip(names,st) if t=="U"]; ps=[n for n,t in zip(names,st) if t=="P"]; bs=[n for n,t in zip(names,st) if t=="B"]; ls=[n for n,t in zip(names,st) if t=="L"]
    def u(d,sc):
        q=r.random(); A=sc+[f"{p}.1" for p in [] ]
        if d==0 or q<.35: return r.choice(sc) if sc and r.random()<.7 else str(r.choice([0,1,2,3,7,255]))
        if q<.7: return f"({u(d-1,sc)} {r.choice(['+','-','*','^^^','&&&','>>>'])} {r.choice(sc) if sc else u(d-1,sc)})"
        if q<.8 and bs: return f"(bget {r.choice(bs)} {u(0,sc)})"
        if q<.9 and ls: return f"(rd {r.choice(ls)} {u(0,sc)})"
        return f"(if {r.choice(sc) if sc else 'len '+ls[0] if ls else '3'} < {u(0,sc)} then {u(d-1,sc)} else {u(d-1,sc)})"
    def val(t,sc): return u(2,sc) if t=="U" else f"({u(1,sc)}, {u(1,sc)})" if t=="P" else f"(bpush {bs[0]} {u(1,sc)})" if t=="B" else ls[0]
    def atom(t,sc,n):
        v=n if r.random()<.35 else val(t,sc); return v if v[0]=="(" or " " not in v else f"({v})"
    def call(sc):
        a=[atom(t,sc,n) for n,t in zip(names,st)]; a.insert(j,pn); return "f "+" ".join(a)
    def wrap(e,sc):
        for p in ps: e=f"let ({p}1, {p}2) := {p}; {e}"
        return e
    sc=us+[p+i for p in ps for i in "12"]
    Z=wrap(val(res,sc),sc)
    c=call(sc); q=r.random()
    if q<.45: S=c
    elif q<.6 and res=="U": S=f"{c} + {u(1,sc)}"
    elif q<.75: S=f"if {u(1,sc) if not sc else r.choice(sc)} < 5 then {val(res,sc)} else {c}"
    elif q<.9 and res=="U": S=f"let t := {c}; t * 3 + {u(1,sc)}"
    else: S=f"let t : UInt64 := {u(2,sc)}; {c}"
    S=wrap(S,sc)
    m=r.random(); top=""   # mutants: things Lean may reject or read differently
    if r.random()<.3 and res=="U":   # a def named like the counter: in the arms the name means the counter
        top=f"def {cn} (z : UInt64) : UInt64 := z * 5 + 1\n"
        if r.random()<.7: Z=f"{cn} ({Z})" if r.random()<.5 else Z; S=f"let w := {cn} {u(0,sc)}; {S}" if r.random()<.6 else S
    if m<.05: S=S.replace("f ","f 0 ",1)
    elif m<.10: Z=Z+" + "+cn if res=="U" else Z
    elif m<.15 and res=="U": S=f"({S}) + {pn}" if r.random()<.5 else S.replace(" "+pn," "+cn)
    elif m<.18: S=S.replace(" "+pn,f" ({pn})")
    elif m<.20: pass
    ty=[T[t] for t in st]; ty.insert(j,"Nat"); R=T[res]; nm=list(names); nm.insert(j,cn)
    z=list(names); z.insert(j,"0"); s=list(names); s.insert(j,f"{pn} + 1"); sw=r.random()<.2
    def cl(l,e): return f"  | {', '.join(l)} => {e}\n"
    ar=" → ".join(f"({t})" if " × " in t and r.random()<.3 else t for t in ty)+" → "+R
    c1,c2=cl(["0"],Z),cl([f"{pn} + 1"],S)
    M=(c2+c1) if sw else (c1+c2); C=(cl(s,S)+cl(z,Z)) if sw else (cl(z,Z)+cl(s,S))
    if form=="clause": d=f"def f : {ar}\n{C}"
    elif form=="match":
        g=[]; i=0
        while i<len(nm):
            e=i+1
            while e<len(nm) and ty[e]==ty[i] and r.random()<.6: e+=1
            g.append(f"({' '.join(nm[i:e])} : {ty[i]})"); i=e
        d=f"def f {' '.join(g)} : {R} :=\n  match {cn} with\n{M}"
    elif form=="fun": d=f"def f : {ar} := fun {' '.join(nm)} => match {cn} with\n{M}"
    else:
        h=r.randrange(len(nm)+1); g=" ".join(f"({n} : {t})" for n,t in zip(nm[:h],ty[:h]))
        if h>j or h==0: d=f"def f {g} : {' → '.join(ty[h:]+[R])}\n"+"".join(cl(["_"]*(len(nm)-h) if h<len(nm) else ["_"],Z) for _ in [0])   # must be refused or harmless
        else: d=f"def f {g} : {' → '.join(ty[h:]+[R])}\n"+(cl(z[h:],Z)+cl(s[h:],S))
    a=[{"U":"(rd x 1)","P":"(rd x 2, 5)","L":"x","B":"(bpush bnew (rd x 0))"}[t] for t in st]; cnt=r.choice(["5","1","0","(len' x)","len9 x","3"]) ; cnt="(len' x)" if "len" in cnt else cnt; a.insert(j,cnt); e="f "+" ".join(a)
    if r.random()<.25:   # blocks with `let`s of both kinds in the arguments: the counter's one stands anywhere
        L=["(let z := rd x 1; z + z)","(let (p, q) := (rd x 0, 7); p + q)","(let z := rd x 1; let (p, q) := (z, rd x 0); q)"]
        a=[r.choice(L) if t=="U" and r.random()<.6 else y for t,y in zip(st[:j]+["N"]+st[j:],a)]
        if r.random()<.6: a[j]=r.choice(["(let z := rd x 1; len' x)","(let (p, q) := (rd x 0, rd x 1); if p < q then len' x else len' x)","(let (p, q) := (rd x 0, 3); if p < q then 3 else 4)","(let z := rd x 0; 3)","(if rd x 1 < 3 then len' x else len' x)","((len' x))","(3)"])
        e="f "+" ".join(a)
    if r.random()<.12: top+=f"def {r.choice(['g',cn,pn,names[0]])} (z : UInt64) : UInt64 := z ^^^ 3\n"
    b=e if res=="U" else f"let (p, q) := {e}; p * 7 + q"
    return top+d+f"def m (x : List UInt8) : List UInt8 := let r := ({b}); put (put (put [] r) (r >>> 8)) (r >>> 60)\n",form,j
INS=[[],[1,2,3],[7,0,9,4,4],[255,3,200,1,1,1,1,9]]
def job(z):
    C,D,seed,k=z; P=[prog(random.Random(f"{seed}/{i}")) for i in range(k,k+B)]; F=f"{D}/{k}"; open(F+".ins","w").write("\n".join(" ".join(map(str,i)) for i in INS)+"\n")
    for i,(t,_,_) in enumerate(P): open(f"{F}.{i}","w").write(t)
    open(F+".list","w").write("".join(f"{F}.{i}\n" for i in range(B))); R=[l.split(" ",1)[1].strip() for l in subprocess.run([C,F+".list",F+".ins"],capture_output=True,text=True,check=True).stdout.splitlines()]; assert len(R)==B
    s=PRE; rng=[]
    for i,(t,_,_) in enumerate(P): a=s.count("\n")+1; s+=f"namespace P{i}\n{t}"+"".join(f"#eval IO.println (\"@{i} {j} \" ++ \" \".intercalate ((m {x}).map fun b => toString b.toNat))\n" for j,x in enumerate(INS))+f"end P{i}\n"; rng.append((a,s.count("\n")))
    open(F+".lean","w").write(s); o=subprocess.run(["lean","-DmaxErrors=1000000","-Dlinter.all=false",F+".lean"],capture_output=True,text=True).stdout
    err={int(x) for x in re.findall(r"\.lean:(\d+):\d+: error",o)}; val={(int(a),int(b)):c for a,b,c in re.findall(r"(?m)^@(\d+) (\d+) ([\d ]+)$",o)}; res=[]; bad=[]
    for i,(t,form,j) in enumerate(P):
        rej=any(rng[i][0]<=e<=rng[i][1] for e in err); ok=R[i].startswith("ok"); res.append((form,j>0,ok,rej,R[i].split(" ")[0],f"{F}.{i}"))
        if ok and rej: bad.append(("LEAN REJECTS",t))
        elif ok:
            v=R[i].split("= ",1)[1].split(";"); assert all((i,q) in val for q in range(len(INS))),(F,i)
            if any(v[q]!=val[i,q] for q in range(len(INS))): bad.append(("WRONG VALUE",t+str([(v[q],val[i,q]) for q in range(len(INS))])))
    return res,bad
C,D,seed,N=sys.argv[1],os.path.abspath(sys.argv[2]),sys.argv[3],int(sys.argv[4]); os.makedirs(D,exist_ok=True)
with Pool(int(os.environ.get("JOBS","4"))) as p: o=p.map(job,[(C,D,seed,k) for k in range(0,N,B)],chunksize=1)
res=[x for a,_ in o for x in a]; bad=[x for _,b in o for x in b]
print(f"{len(res)} programs; Lean accepts {sum(not r[3] for r in res)}; accepted {sum(r[2] for r in res)}; wrong accepts {sum(b[0][0]=='L' for b in bad)}, wrong values {sum(b[0][0]=='W' for b in bad)}")
for k in sorted({(r[0],r[1]) for r in res}): q=[r for r in res if (r[0],r[1])==k]; print(f"  {k[0]:7} counter {'later' if k[1] else 'first'}: Lean {sum(not r[3] for r in q)}, accepted {sum(r[2] for r in q)}, valid refused {dict(collections.Counter(r[4] for r in q if not r[3] and not r[2]))}")
open(D+"/acc","w").write("".join(r[5]+"\n" for r in res if r[2])); open(D+"/ref","w").write("".join(f"{r[4]} {r[0]} {r[5]}\n" for r in res if not r[2] and not r[3]))
for b in sorted(bad,key=lambda b:len(b[1]))[:6]: print(b[0]); print(b[1])
sys.exit(1 if bad else 0)
