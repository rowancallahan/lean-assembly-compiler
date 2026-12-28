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
def records(s):
    """the type records (Nano/Expr/TypeRec.lean) read off the program TEXT: the proof only starts at the words of the types stage"""
    s=re.sub(r"--.*","",re.sub(r"/-.*?-/","",s,flags=re.S)); o=""; sh={"UInt64":"UInt64","Bool":"UInt64","Buf":"Buf","List UInt8":"List UInt8"}
    if re.search(r"(?<![\w.])(Bool|true|false)\b",s): o=BOOL
    for n,b,e,cs,d in re.findall(r"\bstructure\s+(\S+)\s+where((?:\s+\S+\s*:\s*(?:List\s+UInt8|\w[\w']*))+)|\binductive\s+(\S+)(?:\s+where)?((?:\s*\|\s*[^\s|]+)+)(\s*deriving\s+\w+(?:\s*,\s*\w+)*)?",s):
        if e: sh[e]="UInt64"; o+=f"{e} | {' '.join(cs.replace('|',' ').split())}{' deriving DecidableEq' if 'DecidableEq' in d else ' deriving BEq' if 'BEq' in d else ''} | UInt64 | undefined\n"; continue
        f=[(a," ".join(x.split())) for a,x in re.findall(r"(\S+?)\s*:\s*(List\s+UInt8|\w[\w']*)",b)]; t=sh[f[-1][1]]
        for _,x in f[-2::-1]: t=f"({sh[x]} × {t})"
        sh[n]=t; o+=f"{n} | {' '.join(a+':'+x for a,x in f)} | {t} | undefined\n"
    return o
RULES=os.environ.get("RULES")   # RULES=1: only the rules know a new form: $OUT/lowr writes the lowered text, the compiler compiles that
def nano(W):
    if RULES:
        o=subprocess.run([S+"/lowr",W],capture_output=True,text=True); assert o.returncode==0,o.stderr[-2000:]
        v=dict(l.split(" ",1) for l in o.stdout.strip().split("\n"))
        for n,x in v.items():
            if x!="LOWERED": continue
            p=subprocess.run([S+"/nanorun",B2,f"{W}/{n}.low",f"{W}/{n}.bin","1900"],capture_output=True,text=True); assert "a0 = 0 " in p.stderr or "a0 = 1 " in p.stderr,(W,n,p.stderr)
            v[n]="ACCEPT" if "a0 = 0 " in p.stderr else "REJECT later"
        return v
    o=subprocess.run([S+"/flat",W],capture_output=True,text=True,env=ENV,timeout=1200)
    assert o.returncode==0,(o.stdout+o.stderr)[-2000:]
    v=dict(l.split(" ",1) for l in o.stdout.strip().split("\n"))
    # the compiler itself (B2.bin on nanorun): it accepts exactly the programs that have a term (`emitXs`)
    for n,x in v.items():
        p=subprocess.run([S+"/nanorun",B2,f"{W}/{n}.src",f"{W}/{n}.bin","1900"],capture_output=True,text=True)
        assert "a0 = 0 " in p.stderr or "a0 = 1 " in p.stderr,(W,n,p.stderr)
        # OWN=1 (programs with buffers): the ownership stage, which `emitXs` does not have, may refuse more
        if OWN and x=="ACCEPT" and "a0 = 1 " in p.stderr: v[n]="REJECT own"
        elif ("a0 = 0 " in p.stderr)!=(x=="ACCEPT"): v[n]=f"DISAGREE rules: {x}, compiler: {p.stderr}"
    for n,x in v.items():
        if x=="ACCEPT": r=open(f"{W}/{n}.rec").read(); e=records(open(f"{W}/{n}.src").read()); assert r==e or r==BOOL+e,(W,n,"type records",r,"the text says",e)
    bad=[(n,x) for n,x in v.items() if "DISAGREE" in x]; assert not bad,(W,bad[:5])
    return v
def machine(W,n):
    r=[]
    for k,i in enumerate(INS):
        a,b=f"{W}/{n}.i{k}",f"{W}/{n}.o{k}"; open(a,"wb").write(bytes(i))
        p=subprocess.run([S+"/nanorun",f"{W}/{n}.bin",a,b],capture_output=True,text=True); assert re.search(r"a0 = [01]\b",p.stderr),(W,n,p.stderr)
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
