"""fuzz.py SEED N [mut | small]: random structure programs, many literals; accepted ones must be valid Lean with equal outputs, and the
code B2.bin makes from the lowered text must give Lean's output on nanorun.  TIMEOUT: Lean needed more than 8 s."""
import sys,os,random,subprocess,shutil
from multiprocessing import Pool
import chk
S=chk.S
D="""structure P where
  x : UInt64
  y : UInt64
structure Q where
  x : UInt64
  p : P
  z : UInt64
structure W where
  v : UInt64
structure T where
  y : UInt64
  x : UInt64
structure R where
  a : P
  n : UInt64
  b : P
  t : T
"""
F={'P':[('x','U'),('y','U')],'Q':[('x','U'),('p','P'),('z','U')],'W':[('v','U')],'T':[('y','U'),('x','U')],'R':[('a','P'),('n','U'),('b','P'),('t','T')]}
class G:
    def __init__(s,r): s.r=r; s.n=0; s.have=set(); s.lp=r.randrange(4)
    def fresh(s): s.n+=1; return f"v{s.n}"
    def paths(s,env,t):
        out=[]
        def w(p,ty):
            if ty==t: out.append(p)
            for f,ft in F.get(ty,[]): w(p+"."+f,ft)
        for n,ty in env.items(): w(n,ty)
        return out
    def num(s): return s.r.choice(["0","1","2","3","7","300","18446744073709551615"])
    def loop(s,p): return [lambda: f"lp {s.fuel()} {p()}", lambda: f"lp {p()} {s.fuel()}", lambda: f"lp {p()} {s.fuel()} {p()}", lambda: f"lp {p()} {p()} {s.fuel()}"][s.lp]()   # the counter at any place
    def fuel(s): return s.r.choice(["0","1","5"])
    def u(s,env,d):          # operand expression, U
        r=s.r; k=r.random(); ps=s.paths(env,'U')
        if d<=0 or k<.3:
            if ps and r.random()<.6: return r.choice(ps)
            return s.num() if r.random()<.8 else "rd x "+s.num() if 'x' in env else s.num()
        if k<.65: 
            op=r.choice(["+","-","*","&&&","|||","^^^",">>>","<<<","/","%"])
            return f"{s.a(env,'U',d-1)} {op} {s.a(env,'U',d-1)}"
        if k<.8 and 'hu' in s.have: return f"{r.choice(['fu','gu'])} {s.a(env,'P',d-1)}" if r.random()<.6 else f"hu {s.a(env,'Q',d-1)} {s.a(env,'U',d-1)}"
        return s.a(env,'U',d-1)
    def a(s,env,t,d):        # atom
        r=s.r; ps=s.paths(env,t)
        if t=='U':
            if ps and r.random()<.55: return r.choice(ps)
            if d<=0 or r.random()<.5: return s.num()
            return "("+s.e(env,t,d-1)+")"
        if t=='B': return r.choice(ps) if ps and r.random()<.7 else "bnew" if r.random()<.5 else f"(bpush {r.choice(ps+['bnew'])} {s.a(env,'U',d-1)})"
        if t=='L': return r.choice(ps) if ps and r.random()<.7 else "[]" if r.random()<.5 else f"(put {r.choice(ps+['[]'])} {s.a(env,'U',d-1)})"
        if ps and (d<=0 or r.random()<.4): return r.choice(ps)
        if r.random()<.5: return s.ctor(env,t,d)
        return "("+s.e(env,t,d-1)+")"
    def ctor(s,env,t,d):
        r=s.r; fs=F[t]; ps=s.paths(env,t); k=r.random()
        val=lambda ft: s.e(env,ft,d-1) if d>0 else s.a(env,ft,0)
        if k<.4: return "⟨"+", ".join(val(ft) for _,ft in fs)+"⟩"
        if k<.65 or not ps: return "{ "+", ".join(f"{f} := {val(ft)}" for f,ft in fs)+" }"
        sub=[i for i in range(len(fs)) if r.random()<.5] or [r.randrange(len(fs))]
        return "{ "+r.choice(ps)+" with "+", ".join(f"{fs[i][0]} := {val(fs[i][1])}" for i in sub)+" }"
    def e(s,env,t,d):
        r=s.r; k=r.random()
        if d<=0: return s.a(env,t,0)
        if k<.22:
            c=f"{s.u(env,d-1)} {r.choice(['<','==','>','<=','!='])} {s.u(env,d-1)}"
            return f"if {c} then {s.e(env,t,d-1)} else {s.e(env,t,d-1)}"
        if k<.45: return s.let(env,t,d)
        if k<.55 and s.paths(env,'U'):
            v=s.fresh(); return "(match "+s.u(env,d-1)+f" with | {s.num()} => {s.e(env,t,d-1)} | {v} => {s.e({**env,v:'U'},t,d-1)})"
        if t in 'U': return s.u(env,d)
        if t in F:
            if k<.7: return s.ctor(env,t,d)
            if k<.8: return f"{t}.mk "+" ".join(s.a(env,ft,d-1) for _,ft in F[t])
            if t=='P' and k<.95 and 'lp' in s.have: return r.choice([f"fp {s.a(env,'P',d-1)} {s.a(env,'U',d-1)}",s.loop(lambda: s.a(env,'P',d-1))])
            if t=='W' and k<.95 and 'fw' in s.have: return f"fw {s.a(env,'U',d-1)}"
        return s.a(env,t,d)
    def let(s,env,t,d):
        r=s.r; v=s.fresh() if r.random()<.8 or len(env)<2 else r.choice([q for q in env if q!='x'] or ['zz'])
        vt=r.choice("UUUPPQWTR"); val=s.e(env,vt,d-1)
        an=f" : {vt}" if vt!='U' and r.random()<.5 else ""
        kw=r.choice(["let","let","have"])
        return f"{kw} {v}{an} := {val}; {s.e({**env,v:vt},t,d-1)}"
def prog(seed):
    r=random.Random(seed); g=G(r); E=lambda env,t,d: g.e(env,t,d)
    d=r.choice([1,2,2,3])
    s=D+f"def fu (p : P) : UInt64 := {E({'p':'P'},'U',d)}\ndef gu (p : P) : UInt64 := p.x + p.y\ndef hu (q : Q) (a : UInt64) : UInt64 := {E({'q':'Q','a':'U'},'U',d)}\n"
    g.have.add('hu')
    s+=f"def fp (p : P) (a : UInt64) : P := {E({'p':'P','a':'U'},'P',d)}\ndef fw (a : UInt64) : W := {E({'a':'U'},'W',d)}\n"
    g.have.add('fw')
    z=E({'p':'P','q':'P'} if g.lp>1 else {'p':'P'},'P',1); a=lambda: g.a({'p':'P','q':'P'} if g.lp>1 else {'p':'P'},'P',d)
    s+=[lambda: f"def lp : Nat → P → P\n  | 0, p => {z}\n  | n + 1, p => lp n {a()}\n",
        lambda: f"def lp : P → Nat → P\n  | p, 0 => {z}\n  | p, n + 1 => lp {a()} n\n",
        lambda: f"def lp : P → Nat → P → P\n  | p, n + 1, q => lp {a()} n {a()}\n  | p, 0, q => {z}\n",
        lambda: f"def lp (p : P) (q : P) (n : Nat) : P :=\n  match n with\n  | 0 => {z}\n  | k + 1 => lp {a()} {a()} k\n"][g.lp]()
    g.have.add('lp')
    s+=f"def hp (p : P) (q : Q) (a : UInt64) : P := {E({'p':'P','q':'Q','a':'U'},'P',d)}\ndef hr (r : R) (a : UInt64) : R := {E({'r':'R','a':'U'},'R',d)}\ndef ht (r : R) (p : P) : T := {E({'r':'R','p':'P'},'T',d)}\n"
    s+="def out (x : List UInt8) (p : P) (o : List UInt8) : List UInt8 := put (put o p.x) p.y\ndef m (x : List UInt8) : List UInt8 :=\n  let p := fp (P.mk (rd x 0) (rd x 1)) (rd x 2);\n  let q := Q.mk (rd x 3) p (rd x 4);\n  let w := fw p.y;\n  let r := hr (R.mk p (fu p) (hp p q w.v) (T.mk (rd x 1) (rd x 2))) (rd x 1);\n  let t := ht r ("+["lp 3 p","lp p 3","lp p 3 r.a","lp p r.b 3"][g.lp]+");\n  put (put (out x r.a (out x r.b [])) (r.n + hu q w.v)) (t.x + t.y * 3)\n"
    return s
V=chk.ROOT+"/Testing/nano/v2self/B2.bin"
def mach(W,n,want):
    b=f"{W}/{n}"
    r=subprocess.run([S+"/nanorun",V,b+".src",b+".bin","1900"],capture_output=True,text=True)
    if not os.path.exists(b+".bin") or os.path.getsize(b+".bin")==0: return "B2-REJ"
    for i,w in zip(chk.INS,want):
        open(b+".in","wb").write(bytes(i)); r=subprocess.run([S+"/nanorun",b+".bin",b+".in",b+".out","512"],capture_output=True)
        if r.returncode!=0: return "MACHINE-STATUS"
        if list(open(b+".out","rb").read())!=w: return "MACHINE-VALUE"
    return "ok"
def small(seed):
    """one def, dense in plain numbers, shifts and fields, whose result tells a Nat from a UInt64"""
    r=random.Random(seed); n=lambda:r.choice("0 1 2 3 5 7 64".split()); L=["p.x","p.y"]; b=""; M=lambda d:f"match {pe(d-1)} with | {n()} => {{}} | _ => {{}}"
    def pe(d):
        t=e(d); return t if " " not in t else "("+t+")"
    def e(d):
        k=r.random()
        if d<=0 or k<.25: return n() if r.random()<.6 else r.choice(["a","b"]+L)
        if k<.6: return f"{pe(d-1)} {r.choice(['+','-','-','*','<<<','>>>','&&&','/'])} {pe(d-1)}"
        if k<.75: return f"if {pe(d-1)} < {pe(d-1)} then {e(d-1)} else {e(d-1)}"
        if k<.85: return f"(let j := {e(d-1)}; {r.choice(['j','j + '+n(),'a'])})"
        if k<.93: return "("+M(d).format(e(d-1),e(d-1))+")"
        return "("+e(d-1)+")"
    for i in range(r.choice([1,1,2,3])):
        k=r.random(); v=f"k{i}"; d=r.choice([0,1,1,2])
        if k<.3: b+=f"let {v} := {e(d)}; "; L.append(v); continue
        t=r.choice("PPW"); F=[("x","y"),("v",)][t=="W"]; q=[w[:-2] for w in L if w.endswith(".x")]
        if t=="P" and q and k<.5: c=f"{{ {r.choice(q)} with {r.choice(['x','y'])} := {e(d)} }}"
        elif k<.6: c="{ "+", ".join(f"{f} := {e(d)}" for f in F)+" }"
        elif k<.8: c="⟨"+", ".join(e(d) for f in F)+"⟩"
        else: c=f"{t}.mk "+" ".join(pe(d) for f in F)
        z=r.random()
        if z<.2: c=f"({c})"
        elif t=="P" and z<.3: c="("+M(1).format("p",c)+")"
        elif t=="P" and z<.4: c=f"if {pe(0)} < {pe(1)} then {r.choice(['p','P.mk a b'])} else {c}"
        elif t=="P" and z<.45: c=r.choice(["p","P.mk a 1","(p)"])
        b+=f"let {v} : {t} := {c}; " if r.random()<.75 else f"let {v} := {c}; "
        L+=[f"{v}.{f}" for f in F]
    use=r.choice([f"if {pe(1)} < {pe(1)} then 1 else 2",f"({e(1)}) >>> 60",e(1),f"match {e(1)} with | 0 => 1 | _ => {r.choice(L)}",f"match {e(1)} with | {n()} => {e(2)} | _ => {e(1)}",f"let j := {e(1)}; {e(2)}"])
    return D+f"def f (p : P) (a b : UInt64) : UInt64 := {b}{use}\ndef m (x : List UInt8) : List UInt8 := put (put [] (f ⟨rd x 1, 9⟩ (rd x 0) (rd x 1))) (f ⟨1, 0⟩ 0 0 >>> 8)\n"
def tmut(r,s):
    """one targeted change: fields swapped, another field after `with` or in `{ }`, a nested structure or a type exchanged"""
    import re
    head,body=s[:len(D)],s[len(D):]
    def one(pat,f):
        ms=list(re.finditer(pat,body))
        if not ms: return None
        m=r.choice(ms); return body[:m.start()]+f(m)+body[m.end():]
    names=["x","y","p","z","v","a","n","b","t"]
    c=[lambda:one(r"\b(\w+) := ([^,{}⟨⟩()]*), (\w+) := ([^,{}⟨⟩()]*)(?= [}])",lambda m:f"{m[3]} := {m[4]}, {m[1]} := {m[2]}"),
       lambda:one(r"(?<=with )\w+(?= :=)",lambda m:r.choice(names)),
       lambda:one(r"(?<=[{,] )\w+(?= :=)",lambda m:r.choice(names)),
       lambda:one(r"\.(a|b|t|p)\b",lambda m:"."+r.choice("abtp")),
       lambda:one(r"\.(x|y|z|v|n)\b",lambda m:"."+r.choice("xyzvn")),
       lambda:one(r"\b[PQWTR]\b",lambda m:r.choice("PQWTR")),
       lambda:one(r"⟨([^,⟨⟩{}()]*), ([^,⟨⟩{}()]*)",lambda m:f"⟨{m[2]}, {m[1]}"),
       lambda:one(r"(?<=[ (])(p|q|r|w)(?=[ ;)},])",lambda m:r.choice("pqrw"))]
    if r.random()<.25: # a nested field declared with another structure
        return s.replace(*r.choice([("  a : P","  a : T"),("  b : P","  b : W"),("  t : T","  t : P"),("  p : P","  p : T"),("  n : UInt64","  n : W")]),1)
    b=r.choice(c)(); return head+b if b else s
def lean1(a):
    W,n=a
    b=chk.PRE+"\nset_option linter.all false\nset_option maxRecDepth 4000\nnamespace Orig\n"+open(f"{W}/{n}.src").read()+"\nend Orig\nnamespace Low\n"+open(f"{W}/{n}.low").read()+"\nend Low\n"
    for i in chk.INS: b+=f"#eval s!\"EQ {{decide (Orig.m {i} = Low.m {i})}} {{Orig.m {i}}}\"\n"
    f=f"{W}/{n}.lean"; open(f,"w").write(b)
    try: p=subprocess.run(["lean",f],capture_output=True,text=True,timeout=8); o=p.stdout+p.stderr
    except subprocess.TimeoutExpired: return n,"TIMEOUT",""
    ln=b.split("\n").index("end Orig")+1
    oe=[l for l in o.split("\n") if ": error" in l and int(l.split(".lean:")[1].split(":")[0])<=ln]
    if ": error" not in o and o.count("EQ true")==len(chk.INS):
        k=mach(W,n,[eval(l.split("EQ true ")[1].strip('"')) for l in o.split("\n") if "EQ true" in l])
        if k!="ok": return n,k,"" 
    return n, "ok" if ": error" not in o and o.count("EQ true")==len(chk.INS) else "ORIG" if oe else "LOW" if ": error" in o else "VALUE", (oe[0]+"\n" if oe else "")+o
if __name__=="__main__":
    s0,N=int(sys.argv[1]),int(sys.argv[2]); MODE=(sys.argv+["",""])[3]; W=f"{S}/fz{s0}"
    shutil.rmtree(W,ignore_errors=True); 
    parts=4
    for j in range(parts): os.makedirs(f"{W}/{j}")
    for i in range(N): open(f"{W}/{i%parts}/f{i}.src","w").write(tmut(random.Random(s0+i),prog(s0+i)) if MODE=="mut" else small(s0+i) if MODE=="small" else prog(s0+i))
    with Pool(parts) as p: vs=p.map(chk.nano,[f"{W}/{j}" for j in range(parts)])
    from collections import Counter
    print(Counter(v for d in vs for v in d.values()))
    acc=[(f"{W}/{j}",n) for j,d in enumerate(vs) for n,v in d.items() if v=="ACCEPT"]
    with Pool(4) as p: R=p.map(lean1,acc,chunksize=1)
    bad=[(n,k+' '+o) for n,k,o in R if k not in('ok','TIMEOUT')]; print(Counter(k for _,k,_ in R)); print("accepted",len(acc),"BAD",len(bad))
    for n,o in bad[:6]:
        i=int(n[1:]); print("=====",n,"\n",open(f"{W}/{i%parts}/{n}.src").read().split(D)[-1][:900],"\n",o[:700])
    assert not bad and len(acc)>=(1 if MODE=="mut" else N//8) and sum(k=="TIMEOUT" for _,k,_ in R)*20<=len(acc)   # not vacuous: enough programs accepted and compared
