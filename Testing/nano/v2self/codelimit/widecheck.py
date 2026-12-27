#!/usr/bin/env python3
"""widecheck.py WORK VARIANT...: every .lean file under Testing/ compiled by WORK/base and by each variant (proto2.sh): both accept or both
reject, and the accepted programs give the same status and output on 4 inputs (x86-64 code, run natively; a run that needs more than 15 s
counts as `timeout` and must do so for each).  Stops at the first difference."""
import sys, os, subprocess, tempfile, collections
from concurrent.futures import ThreadPoolExecutor
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../.."); W = sys.argv[1]; VS = ["base"] + sys.argv[2:]; T = tempfile.mkdtemp()
FS = [f for f in subprocess.run(["git", "-C", R, "ls-files", "Testing"], capture_output=True, text=True, check=True).stdout.split("\n") if f.endswith(".lean")]
INP = [b"", b"a", b"hello world 12 \xff zz\n34 5", bytes(range(256)) * 2]
def x(code, inp):
    try: r = subprocess.run([f"{W}/shim_x86", code], input=inp, capture_output=True, timeout=15)
    except subprocess.TimeoutExpired: return b"timeout", b""
    m = r.stderr.split(b"status ")
    assert len(m) == 2, (code, r.returncode, r.stderr[-200:])
    return m[1].split(b",")[0], r.stdout
def one(j):
    k, f = j; s = b"\n".join(l for l in open(os.path.join(R, f), "rb").read().split(b"\n") if not l.startswith(b"--")); res = []
    for v in VS:
        rv = x(f"{W}/{v}/S.x86", s)[1]
        if not rv: res.append(None); continue
        c = f"{T}/{k}.{v}"; open(c, "wb").write(rv); xc = x(f"{W}/{v}/JX.x86", rv)[1]; assert xc, (f, v); open(c, "wb").write(xc)
        res.append([x(c, i) for i in INP]); os.remove(c)
    assert all(r == res[0] for r in res), (f, [r and [(a, len(b)) for a, b in r] for r in res])
    return "rejected by all" if res[0] is None else "same, a timeout: " + f if (b"timeout", b"") in res[0] else "same on every input"
with ThreadPoolExecutor(4) as p: print(len(FS), "files:", dict(collections.Counter(p.map(one, enumerate(FS)))))
