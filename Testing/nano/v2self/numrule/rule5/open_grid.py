import subprocess,re,collections,sys
from multiprocessing import Pool
S=["b","b + a","h b","h 3","b + 1","h (b + 1)","3","(b >>> 1)","(if a < b then 3 else b)"]
A=["b","h a","a + b","b + 1","1 + b","3","3 - 5","(if a < b then a else b)","(if a < 5 then a else b)","(if a < b then 3 else b)","(match a with | 0 => b | _ => a)","(let z := a; z + b)","(b >>> 1)","(b >>> 1) + a","h (b + 1)","(match a + 1 with | 0 => b | _ => a)"]
U=["v","3 + v","v + 3","if 3 < v then a else b","if v < 3 then a else b","if v < a then a else b","if v == 3 then a else b","let w := v; if w < 3 then w else a","v >>> 1","1 >>> v","match v with | 5 => a | _ => b","h v","(3 - 5) + v","let k := v - 1; if k < 5 then k else v","if 3 < (v >>> 1) then 1 else 2","let (p, q) := (v, a); if p < 3 then q else p","if v < 3 && 1 < a then 1 else 2","a"]
F={"match":"let v := (match {s} with | 1 => {x} | _ => {y}); {u}","bare":"let v := match {s} with | 1 => {x} | _ => {y}; {u}","let":"let v := (let y := {s}; {x}); {u}"}
IT=[(s,x,y,u,f) for f in F for s in S for x in A for y in (A if f=="match" else A[:4]+A[5:6] if f=="bare" else A[:1]) for u in U]
def job(k):
    it=IT[k:k+1500]; L=["def h (a : UInt64) : UInt64 := a * 3 + 1"]+[f"def g{i} (a b : UInt64) : UInt64 := "+F[f].format(s=s,x=x,y=y,u=u) for i,(s,x,y,u,f) in enumerate(it)]
    open(f"t{k}.lean","w").write("\n".join(L)+"\n"); o=subprocess.run(["lean","-DmaxErrors=1000000","-Dlinter.all=false",f"t{k}.lean"],capture_output=True,text=True).stdout
    return [k+int(x)-2 for x in set(re.findall(rf"t{k}\.lean:(\d+):\d+: error",o))]
if __name__=="__main__":
    with Pool(4) as p: bad={x for r in p.map(job,range(0,len(IT),1500),chunksize=1) for x in r}
    import pickle; pickle.dump((IT,bad),open("res","wb")); print(len(IT),"Lean rejects",len(bad))
    for f in F:
        for k,n in ((0,"S"),(1,"x"),(2,"y"),(3,"u")):
            t=collections.Counter(i[k] for i in IT if i[4]==f); c=collections.Counter(IT[j][k] for j in bad if IT[j][4]==f); print(f,n,{a:f"{c[a]}/{t[a]}" for a in t})
