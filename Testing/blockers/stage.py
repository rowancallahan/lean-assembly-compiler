"""stage.py OUT.json : every program text of the corpora: nano's verdict + the first stage that gives nothing, Lean's verdict"""
import json,os,re,subprocess,sys,glob,runpy
from concurrent.futures import ThreadPoolExecutor
L=os.environ["BLW"]+"/bl"; os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),"../.."))
os.makedirs(L+"/src",exist_ok=True)
ST=["layout","lexer","desugar","parser","number rule","ownership"]
# C's own stages with another `m`: 6 bytes, 0 for each stage that returned nothing
DRIVER="""def dgsz (b : Buf) : UInt64 := if bsize b == 0 then 0 else 1

def m (x : List UInt8) : List UInt8 :=
  let a := s10 x; let a0 := dgsz a;
  let b := t10 a; let b0 := dgsz b;
  let c := y16 b; let c0 := dgsz c;
  let d := u10 c; let d0 := dgsz d;
  let e := o41 d; let e0 := dgsz e;
  put (put (put (put (put (put [] (l10 x)) a0) b0) c0) d0) e0
"""
subprocess.run(["cc","-O2","Testing/nano/v2self/run/nanorun.c","-o",L+"/nanorun"],check=True)
S=open("Testing/nano/v2self/self_S_input.txt").read(); open(L+"/diag.nano","w").write(S[:S.rindex("def m (x")]+DRIVER)
if os.path.exists(L+"/diag.bin"): os.remove(L+"/diag.bin")
subprocess.run([L+"/nanorun","Testing/nano/v2self/B2.bin",L+"/diag.nano",L+"/diag.bin","1024"],check=True,capture_output=True); assert os.path.getsize(L+"/diag.bin")
P=[]
def add(g,n,t): P.append((g,n,t))
for f in sorted(glob.glob("Testing/nano/probeset/**/*.lean",recursive=True)): add("probeset",f[21:-5],open(f).read())
for f in sorted(glob.glob("Testing/programs/kernels/natural/*.lean")): add("natural",os.path.basename(f)[:-5],open(f).read())
for f in sorted(glob.glob("Testing/nano/v2self/strictgaps/probes/*.lean")): add("strictgaps",os.path.basename(f)[:-5],open(f).read())
sys.path.insert(0,"Testing/nano/v2self/fuzz"); sys.path.insert(0,"Testing/nano/expr")
import fun_probe
for n,t,m in fun_probe.P: add("fun_probe",n,t)
PRE=open("Nano/Main/Prelude.lean").read()
lib=open("Nano/Lib/Math.lean").read()
def nr(code,inp,out):
    if os.path.exists(out): os.remove(out)
    r=subprocess.run([L+"/nanorun",code,inp,out,"1024"],capture_output=True,text=True)
    b=open(out,"rb").read() if os.path.exists(out) else b""
    return b
def go(a):
    i,(g,n,t)=a; p=f"{L}/src/{i}"; 
    if re.search(r"^-- lib: math$",t,re.M): t=lib+t
    open(p+".nano","w").write(t)
    ok=bool(nr("Testing/nano/v2self/B2.bin",p+".nano",p+".out")); st=None
    if not ok:
        b=nr(L+"/diag.bin",p+".nano",p+".out"); assert len(b)>=6,(g,n)
        st=next((s for k,s in enumerate(ST) if b[k]==0),"codegen")
    open(p+".lean","w").write(PRE+"\n"+t)
    q=subprocess.run(["lean",p+".lean"],capture_output=True,text=True); lean=q.returncode==0 and "error" not in q.stdout
    return dict(set=g,name=n,nano=ok,stage=st,lean=lean,text=t)
with ThreadPoolExecutor(4) as ex: res=list(ex.map(go,enumerate(P)))
json.dump(res,open(sys.argv[1],"w"))
import collections
for g in dict.fromkeys(r["set"] for r in res):
    q=[r for r in res if r["set"]==g]
    print(g,len(q),"nano",sum(r["nano"] for r in q),"lean",sum(r["lean"] for r in q),"GAP",[r["name"] for r in q if r["nano"] and not r["lean"]],collections.Counter(r["stage"] for r in q if r["lean"] and not r["nano"]))
