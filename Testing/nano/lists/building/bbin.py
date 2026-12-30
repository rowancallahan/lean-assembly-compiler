"""bbin.py N SEED: building programs as machine code against Lean: cases and random programs"""
import sys,random; S="/tmp/claude-0/s/312860961646/scratchpad/"; N,SD=sys.argv[1:3]
sys.argv=["b",N,SD]; exec(open(S+"lay/bfuzz.py").read().split("A=both.nano")[0]); TF=[t for t in T]
sys.argv=["bin.py",S+"free3",S+"lay/mw","1","1"]; import bin
L=[l.rstrip("\n").split("|",1) for l in open(S+"lay/bcases.txt")]; TC=[both.text(p) for _,p in L]; TC=[t if "def m " in t or "def m:" in t else t+"def m (x : List UInt8) : List UInt8 := f x\n" for t in TC]
bin.small("cases",TC); bin.small("fuzz",TF)
for k in sorted(bin.C): print(f"  {k:32}{bin.C[k]}")
for b in bin.BAD[:12]: print(*b)
print("bad",len(bin.BAD))
