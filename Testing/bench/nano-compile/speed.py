#!/usr/bin/env python3
"""speed.py NANORUN [--write REASON] : how many instructions the compiler B2.bin takes, against speed.txt.  Exit 1 if an input takes over 3 % more than recorded: then make it faster, or
record the new number with a reason (`--write "why"`), on the branch that causes it.  nanorun counts instructions, so the numbers are exact and the same on every machine.
Inputs: rv2arm.lean and the kernels that are accepted as they are (texts that change rarely; a changed text needs --write), types.lean (short forms, structures, enums, Bool), sums.lean (types with fields, Option), and the compiler's own text, per byte of it."""
import glob, os, re, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); V = H + "/../../nano/v2self"; T = H + "/speed.txt"; NR = sys.argv[1]; O = tempfile.mkdtemp() + "/o"
def run(f):
    p = subprocess.run([NR, V + "/B2.bin", f, O, "1900"], capture_output=True, text=True); m = re.search(r"(\d+) instructions", p.stderr); yes = "status 0 " in p.stderr; assert m and (yes or "nano: program refused" in p.stderr), (f, p.stderr); return yes, int(m[1])
def one(f): ok, n = run(f); assert ok, f; return n
K = [run(f) for f in sorted(glob.glob(H + "/../../programs/kernels/*.lean"))]; S = V + "/self_S_input.txt"
now = {"rv2arm.lean": one(V + "/arm/rv2arm.lean"), f"kernels ({sum(ok for ok, _ in K)})": sum(n for ok, n in K if ok), "types.lean": one(H + "/types.lean"), "sums.lean": one(H + "/sums.lean"), "self_S, per 1000 bytes": one(S) * 1000 // os.path.getsize(S)}
if sys.argv[2:3] == ["--write"]:
    old = open(T).read() if os.path.exists(T) else "# speed.txt: instructions of B2.bin (speed.py).  Each block: a reason, then INPUT | INSTRUCTIONS; the last block counts.\n"
    assert len(sys.argv) == 4 and sys.argv[3].strip(), "a reason, please"; open(T, "w").write(old + f"\n## {sys.argv[3]}\n" + "".join(f"{k} | {n}\n" for k, n in now.items()))
rec = dict(l.split(" | ") for l in open(T).read().split("\n## ")[-1].splitlines()[1:]); assert set(rec) == set(now), (rec, now); bad = 0
for k, n in now.items(): d = 100 * (n / int(rec[k]) - 1); bad += d > 3; print(f"{k}: {n} instructions, recorded {int(rec[k])}, {d:+.1f} %{'  TOO SLOW' if d > 3 else ''}")
print(f"speed: {len(now)} inputs, {bad} over the limit"); sys.exit(1 if bad else 0)
