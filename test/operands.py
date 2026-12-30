#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""operands.py OUTDIR LEANDIR N [SEED]: spec/Operands.lean with nano's tools against the real ones: several files, some of them not there. What it refuses (status 2, a message and nothing else) is only counted. `asa` and `hex` have no real tool here. UNPROVEN test glue."""
import collections, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1
H = os.path.dirname(os.path.abspath(__file__)); NAMES = ["a", "b.txt", "c c", "d/e", "nix", "-x", "nix2"]
OPTS = {"cat": [""], "cksum": [""], "cut": ["-b 1-3", "-c 2,4-", "-f 2 -d a", "-s -f 1 -d b", "-f 0", ""], "expand": ["", "-t 3"], "fold": ["", "-w 7", "-s -w 5", "-bs -w 9"], "head": ["", "-n 2", "-c 5", "-n 0", "-n1"], "iconv": ["-f LATIN1 -t UTF-8"], "nl": ["", "-b a", "-w 3 -s :", "-v 7 -i 5"],
    "od": ["", "-t x1", "-A n -t u1", "-c", "-b", "-v -t o2"], "sha256sum": [""], "sort": ["", "-r", "-u", "-ru"], "strings": ["", "-a", "-n 2"], "tail": ["", "-n 2", "-c 5", "-n +3", "-c +4"], "unexpand": ["", "-a", "-t 3"], "uniq": ["", "-c", "-d", "-u"], "wc": ["", "-l", "-w", "-c", "-lw", "-wc", "-m"]}
def case(i):
    R = random.Random(f"{SEED}/{i}"); t = R.choice(sorted(OPTS)); text = lambda: "".join(R.choice(["a", "b", "ab", " ", "\t", "\n", "\n", "abc\n", "        ", "x y z"]) for _ in range(R.choice([0, 1, 5, 30]))).encode()
    fs = {n: text() * R.choice([1, 1, 1, 9]) for n in NAMES if n[:3] != "nix"}; names = [R.choice(NAMES if R.random() < .5 else NAMES[:4]) for _ in range(R.choice([0, 1, 1, 2, 2, 3]))]
    return t, R.choice(OPTS[t]).split() + ["--"] * (R.random() < .1 or any(n[0] == "-" for n in names)) + names, fs, text() if R.random() < .5 or not names else None
def real(c):
    t, args, fs, i = c
    with tempfile.TemporaryDirectory() as d:
        os.mkdir(d + "/d"); [open(f"{d}/{n}", "wb").write(b) for n, b in fs.items()]
        r = subprocess.run([t] + args, cwd=d, env={"LC_ALL": "C", "PATH": os.environ["PATH"]}, input=i or b"", capture_output=True); return r.returncode, r.stdout
def check(c, a, b, seen):
    x, said = a.split("; "); st, out = x.split(" "); st = int(st); out = bytes.fromhex(out); said = bytes.fromhex(said).decode()
    if "known here" in said or "only one" in said: seen["refused"] += 1; return
    missing = [n for n in c[1] if n[:3] == "nix"]; assert said.count("no such file") == len(missing) or st == b[0] == 1 and not out + b[1] and not said, ("messages", c, said); seen[c[0] + (" with a file missing" if missing else "")] += 1
    if b[0] and not missing: assert st and not out, ("not as the real tool", c, "real", b, "ours", st, out, said)      # a wrong option: the number may differ
    elif c[0] == "od" and missing: assert st == b[0] == 1; seen["od, not compared: GNU's gives zeros for the bytes behind a missing file"] += 1
    else: assert (st, out) == b, ("not as the real tool", c, "real", b, "ours", (st, out))
if __name__ == "__main__":
    D = O + "/operands"; os.makedirs(D, exist_ok=True); E = {**os.environ, "LEAN_PATH": D + ":" + L}; run = lambda *a, c=None: subprocess.run(a, cwd=c, env=E, check=True, stderr=subprocess.PIPE)
    lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip())); src = {"Tools": L, "Hex": L, "Sha256": L, "Cmp": L, "Du": L, "Session": L, "Shell": H + "/../spec", "Operands": H + "/../spec", "Operand": H}
    def one(m):
        if m in ("Tools", "Hex", "Sha256", "Cmp", "Du", "Session") and os.path.exists(f"{D}/{m}.o") and os.path.getmtime(f"{D}/{m}.o") > os.path.getmtime(f"{L}/{m}.lean"): return
        run("lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", "-o", f"{D}/{m}.olean", "-c", f"{D}/{m}.c", f"{m}.lean", c=src[m]); run(lean + "/leanc", "-O1", "-c", "-o", f"{D}/{m}.o", f"{D}/{m}.c")
    [one(m) for m in src]; run(lean + "/leanc", "-o", D + "/spec", *(f"{D}/{m}.o" for m in src))
    h = lambda b: (b.encode() if isinstance(b, str) else b).hex() or "-"; C = [case(i) for i in range(N)]
    r = subprocess.run([D + "/spec"], input="".join(" ".join(map(h, [t] + a)) + ";" + " ".join(h(n) + " " + h(b) for n, b in fs.items()) + ";" + (h(i) if i is not None else "") + "\n" for t, a, fs, i in C), capture_output=True, text=True); assert r.returncode == 0, r.stderr[-500:]
    A = r.stdout.split("\n")[:-1]; assert len(A) == N; seen = collections.Counter(); wrong = collections.defaultdict(list)
    with ThreadPoolExecutor(8) as p: B = list(p.map(real, C))
    for c, a, b in zip(C, A, B):
        try: check(c, a, b, seen)
        except AssertionError as e: wrong[c[0]].append(e.args[0])
    for t, l in wrong.items(): print(f"BAD  {t}: {len(l)}, one is {min(l, key=lambda e: len(str(e)))}")
    if wrong: sys.exit(1)
    print(f"ok   {N} commands as the real tools: {dict(sorted(seen.items()))}")
