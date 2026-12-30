"""gen.py: programs that BUILD lists.  programs(N, SEED): random ones, two thirds spoiled; cases(): bcases.txt (NAME|TEXT, `@` a new line) and those with declarations.  UNPROVEN test glue."""
import os,random,re,sys
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.dirname(H)); import both
R=random.Random(0)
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
def programs(N,seed):
    R.seed(seed); T=[]
    for i in range(N):
        p=prog()
        if i%3: p=hurt(p)
        if i%6==5: p=hurt(p)
        T.append(p)
    return T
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
def cases():
    L=[l.rstrip("\n").split("|",1) for l in open(H+"/bcases.txt")]+[(n,p) for n,p in P]
    return [n for n,_ in L],[t if "def m " in t else t+M for t in (both.text(p) for _,p in L)]
