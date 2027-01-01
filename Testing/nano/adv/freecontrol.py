#!/usr/bin/env python3
"""freecontrol.py OUTDIR SEED COUNT : would frees.py notice a compiler that frees wrongly?  The compiler checks its own frees and writes none if a check says no, so a mistake in the stage alone never gives a wrong value.  Here the check is switched off (what a def shows to its callers comes from the def without frees),
once without a mistake (must give 0 wrong) and once with each of the mistakes of memory/free/planted.py.  Lean version of the compiler (v2self/boot/build_B1.py first).  Prints wrong and accepted per mistake."""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); os.makedirs(O, exist_ok=True); s = open(H + "/../v2self/boot/B1.lean").read(); p = open(H + "/../memory/free/planted.py").read(); ns = {}; exec(p[p.index("M = {"):p.index("def one")], ns)
def sub(t, o, n): assert t.count(o) == 1, (t.count(o), o); return t.replace(o, n)
s = sub(s, "let (z6, y5) := w38 x z y6 f3 t1 i p n m r d;\n      (z6, (s2, (f3, (v2, y5))))", """let zb := bpush (w5 1099511627776 (bpush (bpush (bpush (bpush (bpush (bpush z 20) (bget x (i + 1))) p) m) (bget x (i + 4))) r) y6 6 (bsize y6 - 6)) 21;
      let (a4, z5) := o35 x a1 b1 c t1 0;
      let (b4, c4) := z5;
      let (z6, y5) := w39 x z a4 b4 c4 t1 i p r d;
      (zb, (s2, (f2, (v2, y5))))""")
for i, (k, o, n) in enumerate([("no mistake", "", ""), *[(k, *v) for k, v in ns["M"].items()]]):
    f = f"{O}/c{i}"; open(f + ".lean", "w").write(sub(s, o, n) if o else s); subprocess.run(["lean", "--root=" + O, f + ".lean", "-c", f + ".c"], check=True, capture_output=True); subprocess.run(["leanc", "-O2", f + ".c", "-o", f], check=True)
    r = subprocess.run([sys.executable, H + "/frees.py", *sys.argv[2:4]], env={**os.environ, "COMP": f, "ADVW": f"{O}/w{i}", "SHOW": "0"}, capture_output=True, text=True); assert r.stdout, r.stderr[-2000:]; print(f"{k}: {r.stdout.strip()}", flush=True); assert i or " wrong 0," in r.stdout, "wrong without a mistake"
