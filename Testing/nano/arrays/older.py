#!/usr/bin/env python3
"""older.py OLD NEW W: programs that are older than the arrays (the fixed texts of stage/stages.py, and every text with a `def m` under Testing/), under the rules before (OLD) and after (NEW; both numrule/check.lean).
A program that runs for more than 5 seconds here, or too deep, is compared by its verdict only, and counted.  None that was taken may be refused now, or give another value; one that is newly taken must be equal to Lean.  UNPROVEN test glue."""
import glob,os,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); R=os.path.abspath(H+"/../../.."); sys.path[:0]=[H+"/../lists",R+"/Testing/nano/v2self/stage"]; import both,stages
OLD,NEW,W=map(os.path.abspath,sys.argv[1:4]); os.makedirs(W+"/s",exist_ok=True); both.INP=[[],[1,2,3,4],[255,7,200,31,9]]
T=[t.decode("utf-8","surrogateescape") for t in stages.programs(W+"/s").values()]; n=len(T); assert n>3000,n
for f in sorted(glob.glob(R+"/Testing/**/*.lean",recursive=True)+glob.glob(R+"/Testing/**/*.nano",recursive=True)):
    if os.path.isfile(f) and "/arrays/" not in f and os.path.getsize(f)<2**20:
        t=open(f,encoding="utf-8",errors="surrogateescape").read()
        if "def m" in t: T.append(t)
T=[t for t in dict.fromkeys(T) if not any("\udc80"<=c<="\udcff" for c in t)]; assert len(T)>4000,len(T)
slow=0; endless=set()   # such a text doubles a pair again and again: a test of the compiler's limits, which the rules do not have
def rules(chk,D):
    os.makedirs(D); open(D+"/inp","w").write("".join(" ".join(map(str,a))+"\n" for a in both.INP))
    def one(i):
        global slow
        f=f"{D}/{i}.lean"; open(f,"w").write(T[i]); open(f+".lst","w").write(f+"\n"); c=[chk,f+".lst"]
        try: o=subprocess.run(c+[D+"/inp","own"],capture_output=True,text=True,check=True,timeout=5).stdout
        except (subprocess.TimeoutExpired,subprocess.CalledProcessError) as x:
            assert getattr(x,'returncode',-6)==-6,x; slow+=1   # -6: the reference meaning is out of stack on a deep loop
            try: o=subprocess.run(c,capture_output=True,text=True,check=True,timeout=40).stdout
            except subprocess.TimeoutExpired: endless.add(i); return None,"no verdict in 40 s"
        l=o.strip(); assert l.count("\n")==0 and l,(i,o[:200]); v=l.split(" = "); return (v[1] if len(v)>1 else "slow") if " ok" in v[0] else None,l.split(" ",1)[1][:60]
    with ThreadPoolExecutor(4) as e: return list(e.map(one,range(len(T))))
A=rules(OLD,W+"/a"); B=rules(NEW,W+"/b"); lost=[i for i in range(len(T)) if A[i][0] is not None and (B[i][0] is None or B[i][0]!=A[i][0] and "slow" not in (A[i][0],B[i][0]))]; more=[i for i in range(len(T)) if A[i][0] is None and B[i][0] is not None]
for i in lost: print("LOST OR CHANGED",f"{W}/b/{i}.lean",B[i][1][:50])
more=[i for i in more if i not in endless]; lost=[i for i in lost if i not in endless]; assert len(endless)<20,endless
for i in sorted(endless): print("no verdict",f"{W}/a/{i}.lean",T[i][:60].replace("\n"," "))
L=both.lean(W+"/l",[T[i] for i in more]); bad=len(lost)
for i,(b,e) in zip(more,L):
    w=B[i][0]!=b; bad+=w; print("WRONG" if w else "newly taken",f"{W}/b/{i}.lean",B[i][0][:40],repr(b or e)[:80])
print("older:",len(T),"programs,",sum(a[0] is not None for a in A),"taken before,",len(lost),"lost or changed,",len(more),"newly taken,",slow,"runs by verdict only, bad",bad); sys.exit(1 if bad else 0)
