#!/usr/bin/env python3
"""grpmem.py WORK VARIANT... (after memcheck.py, which builds nanorun_b): 60 random programs whose operand runs nest 1 to 6 deep (a group, then an
operand that is a call with a group, ...), some recursive.  WORK/base and each variant: same status, output and least work memory, to the byte."""
import subprocess, random, sys, tempfile, os
from concurrent.futures import ThreadPoolExecutor
W = sys.argv[1]; VS = ['base'] + sys.argv[2:]; T = tempfile.mkdtemp(); HI = 64 << 20; INP = b'\x05ab'
AR = [2, 5, 9, 14]
def leaf(r): return r.choice(["u", "v", str(r.getrandbits(r.choice([4, 14, 40, 64])))])
def call(r, d):
    k = r.randrange(len(AR)); n = AR[k]; a = [leaf(r) for _ in range(n)]
    if d > 1:
        for j in {r.randrange(n) for _ in range(r.choice([1, 1, 2]))}: a[j] = call(r, d - 1)
    return f"(f{k} {' '.join(a)})"
def prog(i):
    r = random.Random(i); d = i % 6 + 1
    s = "".join(f"def f{k} ({' '.join(f'a{j}' for j in range(n))} : UInt64) : UInt64 :=\n  " + " + ".join(f"a{j} * {2*j+3}" for j in range(n)) + "\n" for k, n in enumerate(AR))
    s += f"def g : Nat → UInt64 → UInt64 → UInt64\n  | 0, u, v => u + v\n  | n + 1, u, v => if u == 0 then v else f2 {' '.join(leaf(r) for _ in range(5))} (g n (u - 1) {call(r, d)}) 1 2 3\n"
    return s + f"def m (x : List UInt8) : List UInt8 :=\n  let u := rd x 0; let v := rd x 1;\n  put [] (g 9 u {call(r, d)})\n", d   # [] first: the output buffer lies below the deep stack
def one(i):
    s, d = prog(i); res = []
    for v in VS:
        b = subprocess.run([f"{W}/shim_x86", f"{W}/{v}/S.x86"], input=s.encode(), capture_output=True).stdout; assert b, (i, v, s)
        c = f"{T}/{i}"; open(c, "wb").write(b); open(c + ".in", "wb").write(INP)
        def run(m):
            if os.path.exists(c + ".o"): os.remove(c + ".o")
            e = subprocess.run([f"{W}/nanorun_b", c, c + ".in", c + ".o", str(m)], capture_output=True, text=True).stderr
            return e.split("status ")[1].split()[0], open(c + ".o", "rb").read() if os.path.exists(c + ".o") else b""
        full = run(HI); assert full[0] == "0", (i, v, full); lo, hi = 2, HI // 8
        while hi - lo > 1:
            m = (lo + hi) // 2
            if run(8 * m)[0] == "-12": lo = m
            else: hi = m
        assert run(8 * hi) == full and run(8 * hi - 8)[0] == "-12"; res.append((full, 8 * hi, len(b)))
    assert all(x[:2] == res[0][:2] for x in res), (i, d, res, s); return d, res
with ThreadPoolExecutor(3) as p: out = list(p.map(one, range(60)))
assert len({r[0][1] for _, r in out}) > 20   # else the stack is not what needs the memory
print(len(out), "programs, nesting 1 to 6: same status, output and least memory; code", [sum(r[k][2] for _, r in out) for k in range(len(VS))], "bytes; least memory from", min(r[0][1] for _, r in out), "to", max(r[0][1] for _, r in out))
