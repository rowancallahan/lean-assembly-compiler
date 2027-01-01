#!/usr/bin/env python3
"""memcheck.py WORK VARIANT...: programs compiled by WORK/base and by each prototype (proto2.sh) run the same (status, output) and need no more
work memory, to the byte (binary search on the interpreter), on 3 inputs each; also at the least memory minus 8: status -12 on both."""
import sys, os, glob, subprocess, tempfile, itertools
from concurrent.futures import ThreadPoolExecutor
V = os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."); R = V + "/../../.."; W = sys.argv[1]; VS = sys.argv[2:]; HI = 80 << 20
src = open(f"{V}/run/nanorun.c").read(); a = "strtoull(argv[4], 0, 10) : 512) << 20"; assert src.count(a) == 1
open(f"{W}/nanorun_b.c", "w").write(src.replace(a, "strtoull(argv[4], 0, 10) : 0)")); subprocess.run(["cc", "-O2", "-I", f"{V}/run", f"{W}/nanorun_b.c", "-o", f"{W}/nanorun_b"], check=True)
FS = [f for p in ("Testing/programs/kernels/*.lean", "Testing/nano/v2self/examples/*.lean", "Testing/nano/v2self/native_arm/edge*/*.lean") for f in sorted(glob.glob(f"{R}/{p}"))]
FS = [f for f in FS if os.path.basename(f) not in ("rec_deep.lean",)]      # needs more than HI by design (585 M instructions)
INP = [b"", b"hello world 12 \xff zz\n34 5", bytes(range(65, 91)) * 6 + b"\n7 1024 99"]
T = tempfile.mkdtemp()
def comp(v, f):
    s = "\n".join(l for l in open(f).read().split("\n") if not l.startswith("--"))
    r = subprocess.run([f"{W}/shim_x86", f"{W}/{v}/S.x86"], input=s.encode(), capture_output=True); assert r.returncode == 0; return r.stdout
def run(code, inp, mem, k):
    o = f"{T}/{k}.out"
    if os.path.exists(o): os.remove(o)
    r = subprocess.run([f"{W}/nanorun_b", code, inp, o, str(mem)], capture_output=True, text=True).stderr
    assert "status " in r, r
    return r.split("status ")[1].split()[0], open(o, "rb").read() if os.path.exists(o) else b""
def one(j):
    (f, i) = j; res = []; ip = f"{T}/{i}.in"; k = f"{os.path.basename(f)}{i}"
    for v in ["base"] + VS:
        c = f"{T}/{k}.{v}"; b = comp(v, f)
        if not b: res.append(None); continue
        open(c, "wb").write(b); full = run(c, ip, HI, k)
        if full[0] == "-12": res.append((full, HI)); continue
        lo, hi = 2, HI // 8                     # in words: fails at lo, runs at hi
        while hi - lo > 1:
            m = (lo + hi) // 2
            if run(c, ip, 8 * m, k)[0] == "-12": lo = m
            else: hi = m
        assert run(c, ip, 8 * hi, k) == full; res.append((full, 8 * hi))
    return j, res
for i, b in enumerate(INP): open(f"{T}/{i}.in", "wb").write(b)
with ThreadPoolExecutor(4) as p: out = list(p.map(one, itertools.product(FS, range(len(INP)))))
rej = sum(r[0] is None for _, r in out); print(f"{len(FS)} programs x {len(INP)} inputs; {rej} runs of programs the base rejects")
for n, v in enumerate(VS, 1):
    d = []
    for j, r in out:
        assert (r[0] is None) == (r[n] is None), (v, j)
        if r[0] is None: continue
        assert r[0][0] == r[n][0], (v, j, r[0][0][0], r[n][0][0]); d.append((r[n][1] - r[0][1], j))
    print(f"{v}: same status and output on {len(d)} runs; least memory: less {sum(x < 0 for x, _ in d)}, same {sum(x == 0 for x, _ in d)}, more {sum(x > 0 for x, _ in d)}; {min(d)[0]} .. {max(d)[0]} bytes")
