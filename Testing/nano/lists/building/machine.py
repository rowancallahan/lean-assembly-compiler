#!/usr/bin/env python3
"""machine.py FREE W N SEED: gen.py's programs as machine code against Lean, with ../bin.py (FREE: the folder of memory/free/build.py).  Wrong, out of memory, compiled without frees: each must be 0.  UNPROVEN test glue."""
import sys,gen,bin
N,SEED=int(sys.argv[3]),int(sys.argv[4]); bin.small("cases",gen.cases()[1]); bin.small("fuzz",gen.programs(N,SEED))
for k in sorted(bin.C): print(f"  {k:32}{bin.C[k]}")
for b in bin.BAD[:20]: print(*b)
assert bin.C["cases: same"]>55 and bin.C["fuzz: same"]*8>N,"too few accepted"; print("building, machine code: bad",len(bin.BAD)); sys.exit(1 if bin.BAD else 0)
