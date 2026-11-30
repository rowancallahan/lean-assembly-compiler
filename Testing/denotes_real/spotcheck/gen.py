import random,re,json,subprocess,os
M=2**64
V=[0,1,2,3,255,256,2**32-1,2**32,2**63-1,2**63,2**63+1,2**64-2,2**64-1,0x0123456789abcdef]
ops={'+':lambda a,b:(a+b)%M,'-':lambda a,b:(a-b)%M,'*':lambda a,b:a*b%M,'&&&':lambda a,b:a&b,'|||':lambda a,b:a|b,'^^^':lambda a,b:a^b,
 '/':lambda a,b:a//b if b else 0,'%':lambda a,b:a%b if b else a,'<<<':lambda a,b:a<<(b%64)%M,'>>>':lambda a,b:a>>(b%64)}
random.seed(1)
trip=[(o,a,b) for o in ops for a in V for b in V]; random.shuffle(trip); trip=trip[:200]
L=[f"theorem t{i} : ({a} : UInt64) {o} ({b} : UInt64) = ({ops[o](a,b)} : UInt64) := rfl" for i,(o,a,b) in enumerate(trip)]
# wrong ones: distinct unique operands so the result literal is unique; patched in the export afterwards
W=[]
for k in range(5):
    a,b=1000003+7*k,2000003+11*k; c=a+b; W.append((k,a,b,c))
    L.append(f"theorem w{k} : ({a} : UInt64) + ({b} : UInt64) = ({c} : UInt64) := rfl")
open('S.lean','w').write("\n".join(L)+"\n"); json.dump(W,open('w.json','w'))
open('names','w').write(" ".join([f"t{i}" for i in range(200)]+[f"w{k}" for k in range(5)]))
