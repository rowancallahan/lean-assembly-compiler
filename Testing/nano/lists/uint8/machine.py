#!/usr/bin/env python3
"""machine.py CHECK FREE W N SEED: fuzz.py's programs as machine code against Lean, with ../bin.py (FREE: the folder of memory/free/build.py).  Wrong, out of memory, compiled without frees: each must be 0.
The proofs allow the compiler to refuse what its rules (CHECK) take, so that is counted here and must be 0 too.  UNPROVEN test glue."""
import os, sys, importlib.util
CHK = sys.argv.pop(1)
H = os.path.dirname(os.path.abspath(__file__)); sys.path.remove(H); sys.path[:0] = [os.path.dirname(H)]
import bin                                                                # it wants the `fuzz` of its own folder
q = importlib.util.spec_from_file_location("u8fuzz", H + "/fuzz.py"); u8 = importlib.util.module_from_spec(q); q.loader.exec_module(u8)
N, SEED = int(sys.argv[3]), int(sys.argv[4]); bin.both.INP = u8.both.INP
if os.environ.get("FIELDS"):   # the programs of fields/fields.py
    q = importlib.util.spec_from_file_location("u8fields", H + "/fields/fields.py"); fl = importlib.util.module_from_spec(q); q.loader.exec_module(fl); fl.R.seed(SEED)
    T = {"hand": fl.must + fl.other, "fuzz": [fl.prog() for _ in range(N)]}
else: T = {"hand": [p + "\n" for p in u8.HAND.values()], "fuzz": u8.programs(N, SEED)}
for k, t in T.items():
    bin.small(k, t)
    for i, (a, _) in enumerate(bin.both.nano(CHK, bin.W + "/rules", t)):
        if a is not None and not bin.nano("new", t[i]): bin.C[k + ": CODE REFUSES, RULES TAKE"] += 1; open(f"{bin.W}/{k}{i}.lean", "w").write(t[i]); bin.BAD.append(("CODE REFUSES, RULES TAKE", f"{bin.W}/{k}{i}.lean"))
for k in sorted(bin.C): print(f"  {k:32}{bin.C[k]}")
for b in bin.BAD[:20]: print(*b)
assert bin.C["hand: same"] > 20 and bin.C["fuzz: same"] * 8 > N, "too few accepted"; print("UInt8, machine code: bad", len(bin.BAD)); sys.exit(1 if bin.BAD else 0)
