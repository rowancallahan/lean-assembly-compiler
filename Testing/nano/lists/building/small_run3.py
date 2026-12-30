"""small_run.py KIND OPS PART PARTS: NAT-TRIAL's complete small sets against the rules (nano on all, Lean on what nano accepts)"""
import sys,types,collections,json; S="/tmp/claude-0/s/312860961646/scratchpad/"
sys.path[:0]=["/home/user/lean-assembly-compiler/Testing/nano/lists"]; import both
both.INP=[[],[3,1],[5,5],[7,0],[2,8]]
j=types.ModuleType("judge"); j.judge=None; sys.modules["judge"]=j
src=open(S+"adv/Testing/nano/adv/small.py").read(); g={"__name__":"small"}; exec(compile(src,"small.py","exec"),g)
K,O,PA,PS=sys.argv[1],*map(int,sys.argv[2:5]); P=g["programs"](K,O); L=list(P)[PA::PS]; C=collections.Counter(); W=[]; ST=collections.Counter()
for i in range(0,len(L),4000):
    q=L[i:i+4000]; A=both.nano(S+"bin3/check",S+f"lay/sm/n{PA}",q); ok=[(t,a) for t,(a,_) in zip(q,A) if a is not None]
    for t,(a,w) in zip(q,A): ST[w.split(" ")[0] if a is None else "ok"]+=1
    for (t,a),(b,e) in zip(ok,both.lean(S+f"lay/sm/l{PA}",[t for t,_ in ok],400)):
        s="same" if a==b else "WRONG ACCEPT" if b is None else "WRONG VALUE"; C[s]+=1
        if s!="same": W.append((s,P[t],a[:70],(b or e)[:70],t))
    print(i+len(q),dict(C),dict(ST),flush=True); json.dump(W,open(S+f"lay/sm/{K}{O}_{PA}.json","w"))
print("END",K,O,len(L),"programs",dict(C),dict(ST))
