import sys, random, tempfile
sys.path.insert(0,".")
import attack5b as A
rng=random.Random(123); n=20
tgt={}; probs=[]; fscktext=[]
for i in range(n):
    d=rng.uniform(0.0,4.0)
    t,vok,rc,fo=A.one_trial("r:3 w:3 cp SRC.TXT TARGET.TXT", d)
    tgt[t]=tgt.get(t,0)+1
    # benign fsck findings: lost/orphan clusters, dirty bit, free-count. Flag anything else.
    low=fo.lower()
    nonbenign = rc!=0 and not any(k in low for k in ["orphan","lost","cluster chains","reclaim","free cluster","dirty","not in use","mark","fsck.fat 4.2","checking"])
    if t.startswith("MIXED") or not vok: probs.append((i,round(d,2),t,"VIC=%s"%vok,fo[:200]))
    if nonbenign: probs.append((i,round(d,2),"FSCK-NONBENIGN rc=%d"%rc, fo[:200]))
    print("trial %2d delay=%.2f target=%-9s victim_ok=%s fsck_rc=%d"%(i,d,t[:9],vok,rc),flush=True)
print("outcomes:",tgt)
print("PROBLEMS:", probs if probs else "none")
