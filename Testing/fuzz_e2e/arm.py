#!/usr/bin/env python3
"""arm.py SEED0 N: native AArch64 (GA_arm.bin front end + GenArm, under qemu-aarch64) vs RISC-V nano output (B2/nanorun) on the same
random programs. Reports ARM-DIFF. (RV is itself compared with Lean by fuzz.py.) UNPROVEN glue."""
import sys, os, random, tempfile, subprocess, collections
from multiprocessing import Pool
from nano import *
import gen
NA = V + "/native_arm"
def one(sd):
    R = random.Random(sd * 7919); src = gen.program(sd); ins = [gen.rinput(R) for _ in range(3)]
    with tempfile.TemporaryDirectory() as t:
        c = compile_rv(src, t)
        if not c: return sd, "RV-REJ", None
        open(f"{t}/s.lean", "w").write(src)
        a = subprocess.run(["bash", f"{NA}/compile.sh", f"{t}/s.lean"], capture_output=True, timeout=600)
        if a.returncode or not a.stdout: return sd, "ARM-REJ", src
        open(f"{t}/a64", "wb").write(a.stdout)
        for inp in ins:
            st, o = run_rv(c, inp, t)
            if st in (-1, -2): continue
            open(f"{t}/in", "wb").write(inp)
            r = subprocess.run(["bash", f"{NA}/run.sh", f"{t}/a64", f"{t}/in", f"{t}/out"], capture_output=True, text=True, timeout=600)
            ao = open(f"{t}/out", "rb").read() if os.path.exists(f"{t}/out") else b"?"
            if "a0 = 1" in r.stderr or "status 1" in r.stderr: ao = b""
            if ao != o: return sd, "ARM-DIFF", (src, inp.hex(), o.hex(), ao.hex(), r.stderr[:100])
    return sd, "same", None
if __name__ == "__main__":
    s0, N = int(sys.argv[1]), int(sys.argv[2]); C = collections.Counter()
    with Pool(int(os.environ.get("J", "4"))) as p:
        for sd, st, d in p.imap_unordered(one, range(s0, s0 + N)):
            C[st] += 1
            if st in ("ARM-DIFF", "ARM-REJ"): print(sd, st, d, flush=True)
    print(dict(C))
