#!/usr/bin/env python3
"""two.py OLD NEW DIR FILE... : the same programs in two versions of Lean (names of elan toolchains, `leanprover/lean4:v4.35.0-rc3`): who accepts, and the outputs of `m`.
For a move of Lean (Testing/notes/LEAN_UPDATE.md).  A program with two different VALUES is a wrong value for a nano that still follows the old version; one that only OLD accepts
is a wrong accept.  A FILE that is a directory stands for all files under it.  PAIRS: pairs.txt, hand-made programs, each with the two answers it must give.
Exit 1 if a pair gives another answer.  Differences are printed, they are findings and no failures.  UNPROVEN test glue."""
import collections, os, subprocess, sys
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); PRE = os.path.abspath(H + "/../../../../Nano/Main/Prelude.lean")
OLD, NEW, D = sys.argv[1], sys.argv[2], os.path.abspath(sys.argv[3]); os.makedirs(D, exist_ok=True)
def job(z):
    k, fs = z; l = f"{D}/l{k}"; open(l, "w").write("".join(f + "\n" for f in fs)); r = []
    for t in (OLD, NEW):
        p = subprocess.run(["lean", "--run", H + "/one.lean", PRE, l], capture_output=True, text=True, env=dict(os.environ, ELAN_TOOLCHAIN=t), cwd=D); assert p.returncode == 0, (t, p.stderr[-400:], p.stdout[-400:])
        r.append(p.stdout.split("\n")[:-1]); assert len(r[-1]) == len(fs), (t, len(r[-1]), len(fs))
    return list(zip(fs, *r))
if __name__ == "__main__":
    F = []; must = {}
    for i, b in enumerate(open(H + "/pairs.txt").read().split("\n## ")[1:]):
        h, t = b.split("\n", 1); n, old, new = h.split(" | "); f = f"{D}/pair{i}"; open(f, "w", newline="").write(t.rstrip("\n").replace("␉", "\t").replace("␍", "\r") + "\n"); F.append(f); must[f] = (n, old, new)
    for a in sys.argv[4:]: F += [a] if os.path.isfile(a) else sorted(os.path.join(d, f) for d, _, l in os.walk(a) for f in l)
    F = [os.path.abspath(f) for f in F]; B = 300
    with Pool(int(os.environ.get("J", "4"))) as p: X = [x for l in p.map(job, [(k, F[k:k + B]) for k in range(0, len(F), B)], chunksize=1) for x in l]
    bad = 0; c = collections.Counter()
    say = lambda v: "error" if v == "error" else "value"
    for f, o, n in X:
        if f in must:
            got = (o, n); ok = got == must[f][1:]; bad += not ok; print(("ok  " if ok else "BAD "), must[f][0], "|", o, "|", n); continue
        k = "same" if o == n else "OTHER VALUE" if "error" not in (o, n) else "only OLD accepts" if n == "error" else "only NEW accepts"; c[k] += 1
        if k != "same" and c[k] <= 8: print("  ", k, f, o[:60], "|", n[:60])
    print(f"two: {OLD} and {NEW}: {len(must)} pairs, {bad} bad; {len(X) - len(must)} programs {dict(c)}"); sys.exit(1 if bad else 0)
