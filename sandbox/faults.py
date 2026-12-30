#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""faults.py OUT NANO: after test.py: a mistake is planted in a copy of the code, one at a time; `edges` of test.py, or `mark`, `clean`, `loop`, `flood`, must notice it. Three at a time."""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); O = os.path.abspath(sys.argv[1]); N = os.path.abspath(sys.argv[2])
E, C, P = "edges", "mark clean loop_ flood", "prints"
L = [("may: one block too many", E, "b - l8 x p < l8 x (p + 8)", "b - l8 x p ≤ l8 x (p + 8)"), ("may: one block too early", E, "if l8 x p ≤ b && b - l8 x p <", "if l8 x p ≤ b + 1 && b + 1 - l8 x p <"), ("may: no lower end", E, "if l8 x p ≤ b && b - l8 x p < l8 x (p + 8)", "if b < l8 x p + l8 x (p + 8)"),
    ("inside: sums that wrap around", E, "l8 x s - l8 x p ≤ l8 x (p + 8) && l8 x (s + 8) ≤ l8 x (p + 8) - (l8 x s - l8 x p)", "l8 x s + l8 x (s + 8) ≤ l8 x p + l8 x (p + 8)"), ("inside: no lower end", E, "if l8 x p ≤ l8 x s && l8 x s - l8 x p ≤ l8 x (p + 8) && l8 x (s + 8) ≤", "if l8 x s ≤ l8 x p + l8 x (p + 8) && l8 x (s + 8) ≤"),
    ("inside: one too long", E, "l8 x (s + 8) ≤ l8 x (p + 8) - (l8 x s - l8 x p)", "l8 x (s + 8) ≤ l8 x (p + 8) - (l8 x s - l8 x p) + 1"), ("part: only the first space", E, "then part n x p k (s + 16) (j - 1) else 0", "then 1 else 0"),
    ("lies: sums that wrap around", E, "if p ≤ a && a - p ≤ z && n ≤ z - (a - p)", "if p ≤ a && a + n ≤ p + z"), ("lies: one byte too many", E, "n ≤ z - (a - p) then", "n ≤ z - (a - p) + 1 then"), ("lies: no lower end", E, "if p ≤ a && a - p ≤ z && n ≤ z - (a - p)", "if a ≤ p + z && n ≤ p + z - a"),
    ("write: the rights to read", E, "may 9 x 848 (l8 x 712) a == 1", "may 9 x 720 (l8 x 704) a == 1"), ("read: the rights to write", E, "may 9 x 720 (l8 x 704) a == 1", "may 9 x 848 (l8 x 712) a == 1"), ("write: no look at the rights", E, "p != 0 && may 9 x 848 (l8 x 712) a == 1", "p != 0"), ("write: no look at the address", E, "p != 0 && may 9 x 848", "may 9 x 848"), ("read: no look at the address", E, "p != 0 && may 9 x 720", "may 9 x 720"),
    ("read: also into the code", E, "spot x i b 512 1", "spot x i b 512 0"), ("write: only 511 bytes looked at", E, "let p := spot x i b 512 0", "let p := spot x i b 511 0"), ("print: one byte more", E, "b ≤ 4096", "b ≤ 4097"),
    ("start: its rights to write against ours to read", E, "part 9 x 848 (l8 x 712) 1152", "part 9 x 720 (l8 x 704) 1152"), ("start: rights to read not looked at", E, "part 9 x 720 (l8 x 704) 1024 (l8 x 1008) == 1 && ", ""), ("start: rights to write not looked at", E, " && part 9 x 848 (l8 x 712) 1152 (l8 x 1016) == 1", ""), ("start: code one byte too long", E, "c ≤ 0x1FF000", "c ≤ 0x1FF001"), ("start: input one byte too long", E, "n ≤ 0x100000 &&", "n ≤ 0x100001 &&"),
    ("start: the last 8 bytes of the request not looked at", E, "spot x i a 304 0", "spot x i a 296 0"), ("start: a fifth process", E, "p != 0 && i < 3", "p != 0 && i < 4"), ("start: memory of an earlier process", E, "(zer x (mEM x (i + 1)) 0x4000000 o)", "o"), ("start: the child has our rights", E, "(pRC x i + 1328)", "(pRC x i + 1024)"),
    ("program: memory of an earlier one", C, "(zer x (mEM x 0) 0x4000000 o)", "o"), ("begin: registers of an earlier one", C, "(zer x (pRC x i) 1024 (cp x (eND x) (mEM x i + 0x1FF000) 64 o))", "(cp x (eND x) (mEM x i + 0x1FF000) 64 o)"), ("time without an end", C, "200 * g x 6 < t - s", "2000 * g x 6 < t - s"), ("Ctrl-C not looked at", C, "def resume (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 2 == 3", "def resume (x : List UInt8) (o : List UInt8) : List UInt8 := if g x 2 == 4"), ("Ctrl-C not looked at between requests", P, "g x 6 < t - g x 16", "1000 * g x 6 < t - g x 16")]
T = """import sys; sys.argv = ["test.py", {o!r}, {n!r}]; sys.path.insert(0, {h!r}); import test
print(test.randomly("edges", 0) if {w!r} == "edges" else test.by_hand(2, {w!r}.split()))"""
def one(i):
    name, what, old, new = L[i]; d = f"{O}/fault{i}"; shutil.copytree(H, d + "/sandbox", dirs_exist_ok=True); shutil.copytree(H + "/../start", d + "/start", dirs_exist_ok=True); shutil.copytree(O + "/s", d + "/o/s", dirs_exist_ok=True); shutil.copytree(O + "/w", d + "/o/w", dirs_exist_ok=True)
    s = open(d + "/sandbox/sys.lean").read(); assert s.count(old) >= 1, name; open(d + "/sandbox/sys.lean", "w").write(s.replace(old, new, 1)); subprocess.run([d + "/sandbox/build.sh", d + "/o", N], check=True, capture_output=True)
    r = subprocess.run([sys.executable, "-c", T.format(o=d + "/o", n=N, h=d + "/sandbox", w=what)], capture_output=True, text=True); assert r.returncode == 0 and r.stdout[:4] in ("ok  ", "BAD "), r.stderr[-2000:]
    noticed = r.stdout.startswith("BAD "); return noticed, f"{'ok   noticed' if noticed else 'BAD  NOT NOTICED'}: {name}   {r.stdout[4:260].strip() if noticed else ''}"
if __name__ == "__main__":
    which = [int(a) for a in sys.argv[3:]] or range(len(L))
    with ThreadPoolExecutor(3) as ex: r = [(print(t, flush=True), n)[1] for n, t in ex.map(one, which)]
    print(f"{sum(r)} of {len(r)} noticed"); sys.exit(not all(r))
