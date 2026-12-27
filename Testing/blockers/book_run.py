import json,re,os,subprocess,collections
from concurrent.futures import ThreadPoolExecutor
L=os.environ["BLW"]+"/bk"; R=os.environ["FPLEAN"]+"/examples"
D=json.load(open(L+"/decls.json")); by=collections.defaultdict(list)
for d in D: by[d["file"]].append(d)
dump=open(os.path.dirname(os.path.abspath(__file__))+"/book_dump.lean").read()
def imps(f): return [m.replace(".","/")+".lean" for m in re.findall(r"^import\s+(Examples\S+)",open(R+"/"+f).read(),re.M)]
def closure(f,seen):
    o=[]
    for g in imps(f):
        if g not in seen: seen.add(g); o+=closure(g,seen)+[g]
    return o
def emit(f,mark,out,only=None):
    for d in by[f]:
        if d["kind"] in("syntax","section","macro"): continue
        s=re.sub(r"^\s*--.*$","",d["src"],flags=re.M); s=re.sub(r"/-.*?-/","",s,flags=re.S); s=s.split("/-")[0]
        o=[]
        for c in d["scope"]:
            o.append("section" if c["name"]=="" else "namespace "+c["name"]); o+=[x for x in c["cmds"] if "guard_msgs" not in x and "SubVerso" not in x and "SubVerso" not in x]
        out+=("\n".join(o)).split("\n"); a=len(out)+1; out+=s.split("\n"); b=len(out)
        if mark: M.setdefault(f,[]).append((a,b,d["line"]))
        out+=[("end" if c["name"]=="" else "end "+c["name"]) for c in reversed(d["scope"])]
M={}
def go(f):
    out=["import Lean","import Std"]; 
    for g in closure(f,{f}): emit(g,False,out)
    emit(f,True,out); k=f.replace("/","_")[:-5]
    out+=dump.replace("OUTFILE",f"{L}/{k}.jsonl").split("\n")
    p=f"{L}/{k}.lean"; open(p,"w").write("\n".join(out)); o=f"{L}/{k}.jsonl"
    if os.path.exists(o): os.remove(o)
    q=subprocess.run(["lean","-DmaxErrors=100000",p],capture_output=True,text=True); er=[int(m) for m in re.findall(r":(\d+):\d+: error",q.stdout)]
    return f,er,q.stdout
res={}
with ThreadPoolExecutor(3) as ex:
    for f,er,o in ex.map(go,list(by)):
        k=f.replace("/","_")[:-5]; p=f"{L}/{k}.jsonl"
        ex_=os.path.exists(p)
        J=[json.loads(l) for l in open(p).read().split("\n") if l] if ex_ else []
        n=0
        for a,b,l in M[f]:
            h=[j for j in J if a<=j["l"]<=b]; res[f+":"+str(l)]=dict(j=h[0] if h else None); n+=bool(h)
        print(f,len(M[f]),"dumped",n,"errors",len(er),"" if ex_ else re.findall(r".*error.*",o)[-1:])
json.dump(res,open(L+"/feat.json","w"))
