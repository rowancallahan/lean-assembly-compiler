"""uncovered.py DIR...: programs in the folders (n.src) that nano compiles but `emitXs` refuses, so that the headline theorem says
nothing about them: Lean's `m` against the run of nano's RISC-V code on 6 inputs.  Exit 1 on a difference."""
import sys,glob,os,subprocess
import chk
from multiprocessing import Pool
def one(f):
    W,n=os.path.dirname(f),os.path.basename(f)[:-4]
    b=chk.PRE+"\nset_option linter.all false\nnamespace Orig\n"+open(f).read()+"\nend Orig\n"+"".join(f'#eval s!"V {{Orig.m {i}}}"\n' for i in chk.INS)
    g=f"{W}/{n}.e.lean"; open(g,"w").write(b); p=subprocess.run(["lean",g],capture_output=True,text=True,timeout=60)
    if ": error" in p.stdout: return n,"LEAN REJECTS "+p.stdout[:300]
    L=[l[3:-1] for l in p.stdout.split("\n") if l.startswith('"V ')]
    subprocess.run([chk.S+"/nanorun",chk.B2,f,f"{W}/{n}.bin","1900"],capture_output=True)
    return n,"ok" if L==chk.machine(W,n) else "VALUE"
F=[]
for d in sys.argv[1:]:
    if not glob.glob(d+"/*.src"): continue
    v=subprocess.run([chk.S+"/flat",d],capture_output=True,text=True).stdout.split("\n")
    F+=[f"{d}/{l.split()[0]}.src" for l in v if "REJECT2 emit" in l or "REJECT2 names" in l]
if __name__=="__main__":
    with Pool(4) as p: R=p.map(one,F)
    print(len(F),"compiled but no emitXs;",[r for r in R if r[1]!="ok"]); sys.exit(any(r[1]!="ok" for r in R))
