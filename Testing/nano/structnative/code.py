"""code.py SEED N: the stage's code (Typ.lean) against its rules (TypSpec.lean) on random programs, targeted and token
mutants; no Lean run.  Fails on any disagreement; prints how often the code refuses what the rules accept."""
import sys,os,random,shutil,subprocess
from collections import Counter
from multiprocessing import Pool
import chk,fuzz,mut
from cases import ACCEPT
if __name__=="__main__":
    s0,N=int(sys.argv[1]),int(sys.argv[2]); W=f"{chk.S}/cd{s0}"; shutil.rmtree(W,ignore_errors=True)
    for j in range(4): os.makedirs(f"{W}/{j}")
    for i in range(N):
        r=random.Random(s0+i); p=fuzz.prog(s0+i) if i%4 else r.choice(ACCEPT)[1]
        if i%2: p=mut.mutate(r,p)
        elif i%4==2 and i%8==2: p=fuzz.tmut(r,p)
        open(f"{W}/{i%4}/f{i}.src","w").write(p)
    with Pool(4) as P: vs=P.map(chk.nano,[f"{W}/{j}" for j in range(4)])
    c=Counter(" ".join(v.split()[:2]) for d in vs for v in d.values()); print(c)
    bad=[(n,v) for d in vs for n,v in d.items() if "DISAGREE" in v or "CODE" in v]
    for n,v in bad[:5]: print(n,v[:700])
    assert not any("DISAGREE" in v for _,v in bad)
