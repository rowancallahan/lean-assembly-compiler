#!/usr/bin/env python3
"""newly_refused.py OLD NEW: the committed programs that the compiler of commit OLD accepts and the one of commit NEW refuses, and the other way round.
Every gate report lists them.  Programs: each file of NEW (Testing/, Examples/) with a `def m` that OLD or NEW accepts, as it is or without its `--` lines.
UNPROVEN test glue: both B2.bin run in run/nanorun.c; a crash of a compiler is an error, not a refusal (run/runcode.py)."""
import collections, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); V = "Testing/nano/v2self"; sys.path.insert(0, f"{R}/{V}/run"); import runcode
def git(*a): return subprocess.run(["git", "-C", R, *a], capture_output=True, check=True).stdout
OLD, NEW = [git("rev-parse", "--verify", r + "^{commit}").decode().strip() for r in sys.argv[1:3]]; T = tempfile.mkdtemp()
subprocess.run(["cc", "-O2", f"{R}/{V}/run/nanorun.c", "-o", f"{T}/nanorun"], check=True)
for r in (OLD, NEW): open(f"{T}/{r}", "wb").write(git("show", f"{r}:{V}/B2.bin"))
F = [f for f in git("grep", "-lE", r"^ *def +m\b", NEW, "--", "Testing", "Examples").decode().replace(NEW + ":", "").split("\n") if re.search(r"\.(lean|nano|txt)$", f)]
assert len(F) > 1000, len(F)
def job(z):
    i, f = z; t = git("show", f"{NEW}:{f}"); s = b"".join(l for l in t.splitlines(True) if not l.startswith(b"--"))
    def ok(r, x):
        p = f"{T}/{i}{r[:8]}"; open(p, "wb").write(x); return runcode.nanorun_compiled(f"{T}/nanorun", f"{T}/{r}", p, p + ".o") is not None
    return f, [(ok(OLD, x), ok(NEW, x)) for x in dict.fromkeys((t, s))]
with ThreadPoolExecutor(int(os.environ.get("J", "4"))) as ex: L = list(ex.map(job, enumerate(F)))
N = collections.Counter(p for _, q in L for p in [max(q)])
print(f"{OLD[:8]} -> {NEW[:8]}: {len(F)} files; both accept {N[True, True]}, both refuse {N[False, False]}")
for name, p in (("newly refused", (True, False)), ("newly accepted", (False, True))):
    X = [f for f, q in L if p in q]; print(f"{name}: {len(X)}"); D = collections.Counter(os.path.dirname(f) for f in X)
    for d, n in sorted(D.items()): print(f"  {n:4} {d}: " + " ".join(os.path.basename(f) for f in X if os.path.dirname(f) == d))
