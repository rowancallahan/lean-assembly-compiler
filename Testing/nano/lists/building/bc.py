import sys; sys.path.insert(0,"/home/user/lean-assembly-compiler/Testing/nano/lists"); import both
S="/tmp/claude-0/s/312860961646/scratchpad/"
L=[l.rstrip("\n").split("|",1) for l in open(S+"lay/bcases.txt")]; T=[both.text(p) for _,p in L]
T=[t if "def m " in t else t+"def m (x : List UInt8) : List UInt8 := f x\n" for t in T]
A=both.nano(S+"bpk/.lake/build/bin/check",S+"lay/bw",T); B=both.lean(S+"lay/bw",T)
for (n,_),(a,w),(b,e) in zip(L,A,B):
  s="BAD " if a is not None and a!=b else "same" if a is not None else "gap " if b is not None else "both refuse"
  print(f"{s:12}{n:12} nano {(a if a is not None else w)[:50]!r:54} Lean {(b if b is not None else 'X '+e)[:50]!r}")
