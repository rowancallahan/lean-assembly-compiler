"""Checks of the flattening prototype (Flat.lean) against Lean: nano accepts => Lean accepts, and Lean's `m` on the original
and on the lowered text are equal on 6 inputs.  Run build.sh first.  Test glue, proves nothing."""
import sys,os,subprocess,shutil,re
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__)); ROOT=os.path.abspath(HERE+"/../../..")
S=os.environ["OUT"]   # the work folder build.sh used
PRE=open(ROOT+"/Nano/Main/Prelude.lean").read().split("-/",1)[1]
ENV=dict(os.environ,LEAN_PATH=S+"/ol")
INS=[[],[1],[3,4],[200,100,7],[0,0,0,0],[9,8,7,6,5]]
def nano(W):
    o=subprocess.run([S+"/flat",W],capture_output=True,text=True,env=ENV,timeout=60)
    assert o.returncode==0,(o.stdout+o.stderr)[-2000:]
    return dict(l.split(" ",1) for l in o.stdout.strip().split("\n"))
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
        if a and (not ok or len(eq)!=len(INS) or any("EQ true" not in l for l in eq)):
            bad+=1; print("BAD",n,L[n][:500],"\n",s)
        k=("acc" if a else "rej")+("/lean-ok" if ok else "/lean-rej"); st[k]=st.get(k,0)+1
        if verbose and ok and not a: print("narrow",n,v[n])
    print(st,"BAD",bad); return v
if __name__=="__main__":
    from cases import ACCEPT,PROBE
    run(S+"/w1",[(c[0],c[1]) for c in ACCEPT+PROBE])
