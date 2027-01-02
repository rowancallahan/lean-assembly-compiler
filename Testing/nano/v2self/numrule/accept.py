#!/usr/bin/env python3
"""accept.py OUT CHECK TEXT.. : does the real compiler (B2.bin on the C interpreter nanorun) accept only texts that the reference front end `ExprSpec.emitXs`
(CHECK, built from check.lean) accepts?  The headline theorem speaks only of texts with `emitXs src = .ok o`: code for any other text is covered by no theorem.
A TEXT that is a directory stands for all files in it without a suffix.  Exit 1 if there is one.
The other direction is safe and only reported: the compiler refuses some texts after its front end (a loop whose count is not a plain number or `len' x`).  UNPROVEN test glue."""
import collections, os, re, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
from multiprocessing.pool import ThreadPool
O, CHECK = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); V = os.path.dirname(os.path.abspath(__file__)) + "/.."; J = int(os.environ.get("JOBS", 4)); os.makedirs(O, exist_ok=True)
fs = []
for a in sys.argv[3:]: fs += [a] if os.path.isfile(a) else sorted(f"{d}/{f}" for d, _, l in os.walk(a) for f in l if "." not in f)
fs = [os.path.abspath(f) for f in fs]; assert fs and all(" " not in f for f in fs)
subprocess.run(["cc", "-O2", f"{V}/run/nanorun.c", "-o", f"{O}/nanorun"], check=True)
def comp(k):
    c = RC.nanorun_compiled(f"{O}/nanorun", f"{V}/B2.bin", fs[k], f"{O}/{k % J}.{k}.bin"); os.remove(f"{O}/{k % J}.{k}.bin"); return c is not None
def spec(j):
    open(f"{O}/l{j}", "w").write("".join(f + "\n" for f in fs[j::J])); r = subprocess.run([CHECK, f"{O}/l{j}"], capture_output=True, text=True, check=True).stdout.splitlines()
    return [tuple(l.split(" ", 2)[:2]) for l in r]
with ThreadPool(J) as p: c = dict(zip(fs, p.map(comp, range(len(fs))))); s = dict(x for l in p.map(spec, range(min(J, len(fs)))) for x in l)
assert set(s) == set(c)
bad = [f for f in fs if c[f] and s[f] != "ok"]; other = [f for f in fs if not c[f] and s[f] == "ok"]
print(f"{len(fs)} texts, {sum(c.values())} accepted by the compiler; stage where emitXs stops: {dict(collections.Counter(s.values()))}; only the compiler accepts {len(bad)}; only emitXs accepts {len(other)}")
for f in bad[:20]: print("ONLY THE COMPILER accepts", f, s[f])
for f in other[:20]: print("only emitXs accepts", f)
assert 20 * len(other) <= sum(c.values()), "the compiler refuses too many texts that emitXs accepts: the test covers little"
sys.exit(1 if bad else 0)
