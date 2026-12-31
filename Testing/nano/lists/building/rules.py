#!/usr/bin/env python3
"""rules.py CHECK W N SEED: gen.py's programs through the rules (CHECK = numrule/check.lean) and through Lean, verdicts and values; W/list: the files.  Exit 1 if a wrong one is there.  UNPROVEN test glue."""
import collections,sys,gen
from gen import both
chk,W,N,SEED=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
n,A=gen.cases(); T=A+gen.programs(N,SEED); C=collections.Counter(); bad=0
for i,(t,(a,w),(b,e)) in enumerate(zip(T,both.nano(chk,W,T),both.lean(W,T))):
    s="WRONG" if a is not None and a!=b else "same" if a is not None else "gap" if b is not None else "both refuse"; C[("cases " if i<len(A) else "fuzz ")+s]+=1; bad+=s=="WRONG"
    if s=="WRONG": print("WRONG",n[i] if i<len(A) else f"{W}/{i}.lean",repr(a)[:70],repr(b or e)[:70])
assert C["cases same"]>55 and C["fuzz same"]*8>N,C
print("building, rules:",dict(sorted(C.items())),"wrong",bad); sys.exit(1 if bad else 0)
