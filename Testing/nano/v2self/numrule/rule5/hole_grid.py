import subprocess,re,itertools,sys
S={"var":"b","b+1":"b + 1","b+a":"b + a","b/0":"b / 0","h b":"h b","h 3":"h 3","h(b+1)":"h (b + 1)","num":"3","b>>>1":"(b >>> 1)","if3b":"(if a < b then 3 else b)","ifbb":"(if a < b then a else b)","ifcond":"(if a < 5 then a else b)","par":"(b + 1)"}
M={"match":"match {s} with | 1 => b | _ => a","match2":"match {s}, a with | 1, 2 => b | _, _ => a","or":"match {s} with | 1 | 2 => b | _ => a","let":"let y := {s}; if 1 == y then b else a","let2":"let y := {s}; y","if":"if {s} == 1 then b else a","ifl":"if {s} < 7 then b else a"}
P={"typed":"let v : UInt64 := {m}; {u}","arg":"let v := h ({m}); {u}","argdeep":"let v := a + h ({m}); {u}","typedarg":"let v : UInt64 := h ({m}); {u}","tuple":"let (v, w) := (h ({m}), a); {u}","branch":"let v : UInt64 := if a < b then a else ({m}); {u}","untyped":"let v := ({m}); {u}"}
U={"lt":"if 1 < v then 9 else b","ltv":"if v < a then 9 else b","eq":"if v == 1 then 9 else b","add":"v + 1","shr":"v >>> 1","match":"match v with | 0 => 9 | _ => b","none":"a","lt_o":"if 1 < a then 9 else b","chain":"let w := v + 1; if w < a then 1 else 2","arg":"h (if v < 3 then 1 else 2)","res":"v"}
items=[(a,b,c,d) for a in S for b in M for c in P for d in U]
L=["def h (a : UInt64) : UInt64 := a * 3 + 1"]
for i,(a,b,c,d) in enumerate(items): L.append(f"def g{i} (a b : UInt64) : UInt64 := "+P[c].format(m=M[b].format(s=S[a]),u=U[d]))
open("t.lean","w").write("\n".join(L)+"\n")
o=subprocess.run(["lean","-DmaxErrors=1000000","-Dlinter.all=false","t.lean"],capture_output=True,text=True).stdout
bad={int(x)-2 for x in re.findall(r"t\.lean:(\d+):\d+: error",o)}
for i,(a,b,c,d) in enumerate(items): open(f"p{i}","w").write("def h (a : UInt64) : UInt64 := a * 3 + 1\n"+L[i+1].replace(f"g{i} ","g ")+"\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n")
open("l","w").write("".join(f"{sys.argv[1]}/p{i}\n" for i in range(len(items))))
r=[l.split(" ")[1].strip() for l in subprocess.run([sys.argv[2],"l"],capture_output=True,text=True).stdout.splitlines()]
import collections
print(len(items),"programs, Lean rejects",len(bad),"; nano accepts",sum(x=="ok" for x in r),"; wrong accepts",sum(r[i]=="ok" for i in bad), "; valid refused", sum(r[i]!="ok" for i in range(len(items)) if i not in bad))
W=[items[i] for i in bad if r[i]=="ok"]
for k,n in ((0,"scrutinee"),(1,"form"),(2,"place"),(3,"use")): print(n,dict(collections.Counter(w[k] for w in W)))
import pickle; pickle.dump((items,bad,r),open("res","wb"))
