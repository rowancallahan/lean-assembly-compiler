"""bfuzz.py N SEED: random programs that build lists, rules against Lean; two thirds are spoiled."""
import sys,random,re,collections; sys.path.insert(0,"/home/user/lean-assembly-compiler/Testing/nano/lists"); import both
both.INP=[[],[7],[200,100,1],[0,255,10,3]]
S="/tmp/claude-0/s/312860961646/scratchpad/"; N=int(sys.argv[1]); R=random.Random(int(sys.argv[2]))
SELF=set()
def u(e,k):   # UInt64
    v=[n for n,t in e if t=="U"]
    if k<=0 or R.random()<.4: return R.choice(v) if v and R.random()<.8 else str(R.choice([0,1,5,7,10,255,256,300]))
    r=R.random()
    if r<.7: return f"({u(e,k-1)} {R.choice(['+','*','-','^^^','>>>','<<<','>>>'])} {R.choice([u(e,k-1),'3'])})"
    ys=[n for n,t in e if t in "YX"]
    return f"(len {R.choice(ys)})" if ys else f"(if {u(e,k-1)} < {u(e,k-1)} then {u(e,k-1)} else {u(e,k-1)})"
def E(e,k):
    r=R.random(); b=[n for n,t in e if t=="b"]
    if b and r<.5: return R.choice(b)
    if r<.65: return str(R.choice([0,1,10,255,256,300,511]))
    v=[n for n,t in e if t=="U" and re.fullmatch(r"\w+",n)]
    if v and r<.75: return R.choice(v)+".toUInt8"
    x=u(e,k); return (x if x[0]=="(" else f"({x})")+".toUInt8"
def L(e,k,D,q):  # list; q: value place
    ls=[n for n,t in e if t in "YXT"]; r=R.random()
    c=[]
    for d,ps in D:
        if not (q and d in SELF): c.append((d,ps))
    if k<=0 or r<.15: return R.choice(ls) if ls and R.random()<.6 else "[]"
    if r<.25: return f"[{', '.join(E(e,1) for _ in range(R.choice([1,1,2,3])))}]"
    if r<.45: return f"{E(e,1)} :: {L(e,k-1,D,q)}"
    if r<.62:
        a=L(e,k-1,D,True); a=f"({a})" if a.startswith(("if","let")) or R.random()<.15 else a
        return f"{a} ++ {L(e,k-1,D,q)}"
    if r<.79: s=f"if {u(e,1)} {R.choice(['<','=='])} {u(e,1)} then {L(e,k-1,D,q)} else {L(e,k-1,D,q)}"; return f"({s})" if q else s
    if r<.86 and not q: y=R.choice("yzw"); return f"let {y} := {L(e,k-1,D,True)}; {L([(y,'Y')]+[g for g in e if g[0]!=y],k-1,D,q)}"
    if r<.89 and not q: y=R.choice("ijw"); return f"let {y} : UInt64 := {u(e,2)}; {L([(y,'U')]+[g for g in e if g[0]!=y],k-1,D,q)}"
    if c:
        d,ps=R.choice(c); A=[]
        for p in ps:
            if p=="T":
                t=[n for n,x in e if x in "TX"]
                if not t: return "[]"
                A.append(R.choice(t))
            elif p=="U": A.append(f"({u(e,1)})")
            else: A.append(f"({L(e,k-2,D,True)})")
        return " ".join([d]+A)
    return f"[{E(e,1)}]"
def prog():
    D=[];o=""
    for i in range(R.choice([1,1,2])):
        n="fgh"[i]; SELF.clear(); SELF.add(n); SELF.add(n+" k"); f=R.choice(["eq","match","cnt","plain"]); ps=[R.choice("UUY") for _ in range(R.choice([0,0,1,2]))]; nm=R.sample("acdpq",len(ps)); e=list(zip(nm,ps)); ty={"U":"UInt64","Y":"Bytes","T":"List UInt8"}
        k=R.choice([2,3,3,4])
        if f=="eq":
            z=L(e,k-1,D,False); s=L(e+[("b","b"),("b.toUInt64","U"),("t","T")],k,D+[(n,["T"]+ps)]*2,False)
            o+=f"def {n} : {' → '.join(['List UInt8']+[ty[p] for p in ps]+['List UInt8'])}\n  | {', '.join(['[]']+nm)} => {z}\n  | {', '.join(['b :: t']+nm)} => {s}\n"; D.append((n,["T"]+ps))
        elif f=="match":
            z=L(e,k-1,D,False); s=L(e+[("b","b"),("b.toUInt64","U"),("t","T")],k,D+[(n,["T"]+ps)]*2,False)
            o+=f"def {n} (x : List UInt8) {' '.join(f'({a} : {ty[p]})' for a,p in e)} : List UInt8 := match x with\n  | [] => {z}\n  | b :: t => {s}\n"; D.append((n,["T"]+ps))
        elif f=="cnt" and "U" in ps:
            z=L(e,k-1,D,False); D2=[(n+" k",ps)]*2
            o+=f"def {n} (n : Nat) {' '.join(f'({a} : {ty[p]})' for a,p in e)} : List UInt8 := match n with\n  | 0 => {z}\n  | k + 1 => {L(e,k,D+D2,False)}\n"; D.append((n+" "+str(R.choice([0,2,3])),ps))
        else:
            o+=f"def {n} {' '.join(f'({a} : {ty[p]})' for a,p in e)} (r : UInt64) : List UInt8 := {L(e+[('r','U')],k,D,False)}\n"; D.append((n,ps+["U"]))
    SELF.clear(); return o+f"def m (x : List UInt8) : List UInt8 := {L([('x','X'),('(rd x 0)','U')],R.choice([2,3]),D*2,False)}\n"
def hurt(t):
    w=re.findall(r"\w+|::|\+\+|:=|[^\w\s]|\s+",t); k=R.choice(["swap","drop","dup","rep","rep","paren","nl"]); i=[j for j,x in enumerate(w) if x.strip() and x not in("def",)]
    a=R.choice(i)
    if k=="swap": b=R.choice(i); w[a],w[b]=w[b],w[a]
    elif k=="drop": w[a]=""
    elif k=="dup": w[a]+=" "+w[a]
    elif k=="rep": w[a]=R.choice(["b","t","x","y","f","g","[]","[b]","++","::","+","b.toUInt64","[1]","(b :: t)","len","put","3"])
    elif k=="paren":
        b=min(len(w)-1,a+R.choice([2,4,6])); w[a]="("+w[a]; w[b]+=")"
    else: w[a]="\n"+" "*R.choice([0,1,2,4,8])+w[a]
    return "".join(w)
T=[]
for i in range(N):
    p=prog()
    if i%3: p=hurt(p)
    if i%6==5: p=hurt(p)
    T.append(p)
A=both.nano(S+"bpk/.lake/build/bin/check",S+"lay/fw",T); B=both.lean(S+"lay/fw",T); C=collections.Counter(); W=collections.Counter()
for i,((a,w),(b,e)) in enumerate(zip(A,B)):
    s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; C[("right " if i%3==0 else "spoiled ")+s]+=1
    if s=="gap" and i%3==0: W[w]+=1
    if s=="WRONG" and C["shown"]<6: C["shown"]+=1; print("WRONG",repr(a)[:80],repr(b or e)[:80]); print(T[i])
print(dict(C),"gaps of right programs by stage:",dict(W))
if len(sys.argv)>3:
    G=collections.defaultdict(list)
    for i,((a,w),(b,e)) in enumerate(zip(A,B)):
        if a is None and b is not None and i%3==0: G[w].append(T[i])
    for w,l in G.items():
        for t in sorted(l,key=len)[:int(sys.argv[3])]: print("---",w); print(t,end="")
