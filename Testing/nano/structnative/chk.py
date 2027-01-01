"""Checks nano's structures (its real front end, through Flat.lean) against Lean: rules and code agree, nano accepts => Lean
accepts, and on 6 inputs Lean's `m` on the program = Lean's `m` on the text nano makes of it = the run of nano's RISC-V code
(nanorun).  Run build.sh first.  Test glue, proves nothing."""
import sys,os,subprocess,shutil,re
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.abspath(HERE+"/../../..")
S=os.environ["OUT"]   # the work folder build.sh used
B2=os.environ.get("B2",ROOT+"/Testing/nano/v2self/B2.bin")   # B2=file: another compiler
PRE=open(ROOT+"/Nano/Main/Prelude.lean").read().split("-/",1)[1]
OWN=False
ENV=dict(os.environ,LEAN_PATH=S+"/ol")
INS=[[],[1],[3,4],[200,100,7],[0,0,0,0],[9,8,7,6,5]]
BOOL="Bool | false true | UInt64 | undefined\n"   # the first row if the text says `Bool`, `true` or `false`, or has a comparison as a value
def records(s,b=False):
    """the type records (Nano/Expr/TypeRec.lean) read off the program TEXT: the proof only starts at the words of the types stage.  b: with the row of `Bool`"""
    s=re.sub(r"--.*","",re.sub(r"/-.*?-/","",s,flags=re.S)); o=[]; U="UInt64"; sh={U:U,"Bool":U,"Buf":"Buf","Nat":"Nat","List UInt8":"List UInt8"}; opt=re.search(r"(?<![\w.])(Option|none|some)(?![\w'])",s)
    TY=r"(?:Option\s+)?(?:List\s+UInt8|\w[\w']*)"; one=lambda t: " ".join(t.split())
    def pairs(l):
        t=l[-1]
        for x in l[-2::-1]: t=f"({x} × {t})"
        return t
    def add(n,row,shape):
        sh[n]=shape; o.append(f"{n} | {row} | {shape} | undefined\n")
        if opt: sh["Option "+n]=f"({U} × {shape})"; o.append(f"Option {n} | none some(val:{n}) | ({U} × {shape}) | undefined\n")
    if opt: sh["Option "+U]=f"({U} × {U})"; o.append(f"Option {U} | none some(val:{U}) | ({U} × {U}) | undefined\n")
    if b or re.search(r"(?<![\w.])(Bool|true|false)\b",s) or opt: add("Bool","false true",U)
    for k,n,body in re.findall(r"\b(structure|inductive)\s+(\S+)((?:(?!\b(?:structure|inductive|def)\s).)*)",s,re.S):
        if k=="structure":
            f=[(a,one(t)) for a,t in re.findall(rf"(\S+?)\s*:\s*({TY})",re.sub(r"^\s+where","",body))]; add(n," ".join(a+":"+t for a,t in f),pairs([sh[t] for _,t in f])); continue
        body,_,d=body.partition("deriving"); q=" deriving DecidableEq" if "DecidableEq" in d else " deriving BEq" if "BEq" in d else ""; cs=[]
        for c in body.split("|")[1:]: cs.append((c.split("(")[0].strip(),[(a,one(t)) for g,t in re.findall(rf"\(([^:()]+):\s*({TY})\s*\)",c) for a in g.split()]))
        fs=[t for _,l in cs for _,t in l]
        add(n," ".join(c+("("+", ".join(a+":"+t for a,t in l)+")" if fs else "") for c,l in cs)+q,pairs([U]+[sh[t] for t in fs]) if fs else U)
    return "".join(o)
RULES=os.environ.get("RULES")   # RULES=1: only the rules know a new form: $OUT/lowr writes the lowered text, the compiler compiles that
def nano(W):
    if RULES:
        o=subprocess.run([S+"/lowr",W],capture_output=True,text=True); assert o.returncode==0,o.stderr[-2000:]
        v=dict(l.split(" ",1) for l in o.stdout.strip().split("\n"))
        for n,x in v.items():
            if x!="LOWERED": continue
            p=subprocess.run([S+"/nanorun",B2,f"{W}/{n}.low",f"{W}/{n}.bin","1900"],capture_output=True,text=True); assert "status 0 " in p.stderr or "nano: program refused" in p.stderr,(W,n,p.stderr)
            v[n]="ACCEPT" if "status 0 " in p.stderr else "REJECT later"
        return v
    o=subprocess.run([S+"/flat",W],capture_output=True,text=True,env=ENV,timeout=1200)
    assert o.returncode==0,(o.stdout+o.stderr)[-2000:]
    v=dict(l.split(" ",1) for l in o.stdout.strip().split("\n"))
    # the compiler itself (B2.bin on nanorun): it accepts exactly the programs that have a term (`emitXs`)
    for n,x in v.items():
        p=subprocess.run([S+"/nanorun",B2,f"{W}/{n}.src",f"{W}/{n}.bin","1900"],capture_output=True,text=True)
        assert "status 0 " in p.stderr or "nano: program refused" in p.stderr,(W,n,p.stderr)
        # OWN=1 (programs with buffers): the ownership stage, which `emitXs` does not have, may refuse more
        if OWN and x=="ACCEPT" and "nano: program refused" in p.stderr: v[n]="REJECT own"
        elif ("status 0 " in p.stderr)!=(x=="ACCEPT"): v[n]=f"DISAGREE rules: {x}, compiler: {p.stderr}"
    for n,x in v.items():
        if x=="ACCEPT": r=open(f"{W}/{n}.rec").read(); t=open(f"{W}/{n}.src").read(); e=records(t); assert r==e or r==records(t,True),(W,n,"type records",r,"the text says",e)
    bad=[(n,x) for n,x in v.items() if "DISAGREE" in x]; assert not bad,(W,bad[:5])
    return v
def machine(W,n):
    r=[]
    for k,i in enumerate(INS):
        a,b=f"{W}/{n}.i{k}",f"{W}/{n}.o{k}"; open(a,"wb").write(bytes(i))
        p=subprocess.run([S+"/nanorun",f"{W}/{n}.bin",a,b],capture_output=True,text=True); assert "status 0 " in p.stderr,(W,n,p.stderr)
        r.append(str(list(open(b,"rb").read())))
    return r
def lean1(a):
    W,n,v=a
    src=open(f"{W}/{n}.src").read()
    b=PRE+"\nnamespace Orig\n"+src+"\nend Orig\n"
    if v=="ACCEPT":
        b=b.replace("namespace N1\n","").replace("end N1\n","")+"namespace Low\n"+open(f"{W}/{n}.low").read()+"\nend Low\n"
        for i in INS: b+=f"#eval s!\"EQ {{decide (Orig.m {i} = Low.m {i})}} {{Orig.m {i}}}\"\n"
    f=f"{W}/{n}.lean"; open(f,"w").write(b)
    p=subprocess.run(["lean",f],capture_output=True,text=True); return n,p.stdout+p.stderr
def run(W,cases,allLean=True,verbose=True):
    shutil.rmtree(W,ignore_errors=True); os.makedirs(W)
    for n,s in cases: open(f"{W}/{n}.src","w").write(s)
    v=nano(W)
    todo=[(W,n,v[n]) for n,_ in cases if allLean or v[n]=="ACCEPT"]
    with Pool(4) as p: L=dict(p.map(lean1,todo,chunksize=4))
    bad=0; st={}
    for n,s in cases:
        if n not in L: st["rej"]=st.get("rej",0)+1; continue
        lo=[l for l in L[n].split("\n") if "error" in l]; ok=not lo
        a=v[n]=="ACCEPT"
        eq=[l for l in L[n].split("\n") if l.startswith('"EQ')]
        if a and (not ok or len(eq)!=len(INS) or any("EQ true" not in l for l in eq) or [l[9:-1] for l in eq]!=machine(W,n)):
            bad+=1; print("BAD",n,L[n][:500],"\n",s)
        k=("acc" if a else "rej")+("/lean-ok" if ok else "/lean-rej"); st[k]=st.get(k,0)+1
        if verbose and ok and not a: print("narrow",n,v[n])
    print(st,"BAD",bad); assert bad==0; return v
if __name__=="__main__":
    from cases import ACCEPT,PROBE
    v=run(S+"/w1",[(c[0],c[1]) for c in ACCEPT+PROBE]); assert list(v.values()).count("ACCEPT")>=33   # nano must not get narrower unnoticed
