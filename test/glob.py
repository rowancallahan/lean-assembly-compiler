#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""glob.py OUTDIR LEANDIR N [SEED]: after prompt.py. The compiled nano/glob.lean against spec/Glob.lean, on patterns and directories, two of three hostile. UNPROVEN test glue."""
import collections, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1; H = os.path.dirname(os.path.abspath(__file__))
def case(i):
    R = random.Random(f"{SEED}/{i}"); bad = i % 3 > 0; name = lambda: "".join(R.choice(["A", "B", "AB", ".", "TXT", "\\x9a", "-", "a", "1"] + ["\\x2e", " ", "long", "/", "[", "\x01", "{", "`", "@", "Z", "z"] * bad) for _ in range(R.choice([0, 1, 2, 3, 5])))
    line = lambda: R.choice([lambda: f"{R.randrange(10 ** R.randrange(1, 11))} {name()}"] * 4 + [lambda: f"dir {name()}/"] * 2 + [lambda: f"12 {name()} long 'Rent 2026.txt'", lambda: f"dir {name()}/ long name damaged", lambda: "dir \\x2e/", lambda: "dir \\x2e\\x2e/", lambda: "3 pieces of long names belong to nothing", lambda: "1:/ 70 MiB"]
        + [lambda: "", lambda: name(), lambda: f" {name()}", lambda: "dir", lambda: "12", lambda: "12 ", lambda: f"dirx {name()}", lambda: f"1x2 {name()}", lambda: f"12 {name()} longer", lambda: f"12 {name()} long", lambda: f"12 {name()} lon", lambda: "5 \\x2e", lambda: "5 \\x2f", lambda: f"dir {name()}", lambda: "dir /"] * bad)()
    ls = "\n".join(line() for _ in range(R.choice([0, 1, 3, 8, 40]))) + R.choice(["\n", "\n", ""]); some = [w.split(" ")[1] for w in ls.split("\n") if w.count(" ")] or ["A"]
    p = list(R.choice([R.choice(some), name(), R.choice(some)])); [p.__setitem__(R.randrange(len(p)), R.choice("\1\2")) for _ in range(R.randrange(4)) if p]; p = "".join(p)
    for _ in range(R.randrange(3)): j = R.randrange(len(p) + 1); p = p[:j] + "\1" + p[min(len(p), j + R.randrange(4)):]
    if R.random() < .1: p = R.choice(["\1", "\1\1", "\1.TXT", "\2" * 5, "", "\1-\1", "\1a" * 30, "\1\2" * 9])
    return "\0".join([R.choice(["", "", "d/", "1:/", "-x/"]), R.choice([p, p, p.lower(), p.swapcase()]), ls]).encode("latin1")
def ours(x):
    with tempfile.TemporaryDirectory(dir="/dev/shm") as d:
        open(d + "/i", "wb").write(x); p = subprocess.run([O + "/w/nanorun", O + "/w/glob.rv", d + "/i", d + "/o", "1024"], capture_output=True, timeout=60); assert p.returncode == 0, (x, p.stderr); return open(d + "/o", "rb").read()
if __name__ == "__main__":
    D = O + "/operands"; E = {**os.environ, "LEAN_PATH": D + ":" + L}; run = lambda *a, c=None: subprocess.run(a, cwd=c, env=E, check=True, stderr=subprocess.PIPE); lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip()))
    for m, s in {"Glob": H + "/../spec", "Globs": H}.items(): run("lean", "-Dlinter.all=false", "-o", f"{D}/{m}.olean", "-c", f"{D}/{m}.c", f"{m}.lean", c=s); run(lean + "/leanc", "-O1", "-c", "-o", f"{D}/{m}.o", f"{D}/{m}.c")
    run(lean + "/leanc", "-o", D + "/glob", *(f"{D}/{f}" for f in sorted(os.listdir(D)) if f[-2:] == ".o" and f not in ("Operand.o", "Prompts.o")))
    C = [case(i) for i in range(N)]; r = subprocess.run([D + "/glob"], input="".join(x.hex() + "\n" for x in C), capture_output=True, text=True); assert r.returncode == 0, r.stderr[-300:]
    with ThreadPoolExecutor(8) as p: A = list(p.map(ours, C))
    B = [bytes.fromhex(l) for l in r.stdout.split("\n")[:-1]]; assert len(B) == N
    for x, a, b in zip(C, A, B): assert a == b, ("BAD", x, "ours", a, "specification", b)
    seen = collections.Counter(b[0] for b in B); assert all(seen[k] > N / 50 for k in (0, 1, 2)), seen; print(f"ok   {N} patterns: found {seen[0]}, nothing {seen[1]}, a name with - {seen[2]}")
