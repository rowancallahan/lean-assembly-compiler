#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""operands.py OUTDIR LEANDIR N [SEED]: spec/Operands.lean with nano's tools against the real ones: several files, some of them not there. What it refuses (status 2, a message and nothing else) is only counted. `asa`, `hex` and `uuencode` have no real tool here. `diff -u` is compared without the times behind the names and the quotes around them. UNPROVEN test glue."""
import collections, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1
H = os.path.dirname(os.path.abspath(__file__)); NAMES = ["a", "b.txt", "c c", "d/e", "nix", "-x", "nix2"]
OPTS = {"cat": [""], "cksum": [""], "cut": ["-b 1-3", "-c 2,4-", "-f 2 -d a", "-s -f 1 -d b", "-f 0", ""], "expand": ["", "-t 3"], "fold": ["", "-w 7", "-s -w 5", "-bs -w 9"], "head": ["", "-n 2", "-c 5", "-n 0", "-n1"], "iconv": ["-f LATIN1 -t UTF-8"], "nl": ["", "-b a", "-w 3 -s :", "-v 7 -i 5"],
    "od": ["", "-t x1", "-A n -t u1", "-c", "-b", "-v -t o2"], "sha256sum": [""], "sort": ["", "-r", "-u", "-ru"], "strings": ["", "-a", "-n 2"], "tail": ["", "-n 2", "-c 5", "-n +3", "-c +4"], "unexpand": ["", "-a", "-t 3"], "uniq": ["", "-c", "-d", "-u"], "grep": ["a", "a", "-n a", "-c b", "-l a", "-v a", "-e a -e b", "-h a", "-H -n b", "-q a", "-i AB", "-x abc", "-E a|b", "[ab]c*", "-w b", "-e a", "-s a", ""], "sed": ["p", "-n p", "-n 2p", "$d", "-n $=", "s/a/<&>/g", "-e 1d -e s/b/X/", "-E s/(a|b)+/_/"],
    "comm": ["", "-12", "-3"], "diff": ["", "-u", "-q", "-U 1"], "join": ["", "-t a", "-a 1", "-v 2"], "paste": ["", "-d :", "-s"], "wc": ["", "-l", "-w", "-c", "-lw", "-wc", "-m"]}
def case(i):
    R = random.Random(f"{SEED}/{i}"); t = R.choice(sorted(OPTS)); text = lambda: "".join(R.choice(["a", "b", "ab", " ", "\t", "\n", "\n", "abc\n", "        ", "x y z"]) for _ in range(R.choice([0, 1, 5, 30]))).encode()
    fs = {n: text() * R.choice([1, 1, 1, 9]) for n in NAMES if n[:3] != "nix"}; names = [R.choice(NAMES if R.random() < .5 else NAMES[:4]) for _ in range(R.choice([0, 1, 1, 2, 2, 3]))]
    o = R.choice(OPTS[t]) if R.random() < .95 else "-Y"      # no tool here has it
    if t in ("comm", "join"):      # these want what they compare in order
        key = lambda l: l if t == "comm" else l.split(b"a")[0] if o == "-t a" else (l.split() + [b""])[0]
        fs = {n: b"".join(l + b"\n" for l in sorted(b.split(b"\n")[:-1], key=lambda l: (key(l), l))) for n, b in fs.items()}
    if t in ("comm", "join", "diff", "paste") and R.random() < .95: names = R.choices(NAMES[:4] * 3 + NAMES, k=2)
    o = o.split(); d = ["--"] * (R.random() < .1 or any(n[0] == "-" for n in names)); a = o[:-1] + d + o[-1:] if t in ("grep", "sed") and "-e" not in o and o else o + d      # a `--` in front of the pattern
    return t, a + names, fs, text() if R.random() < .5 or not names else None
def real(c):
    t, args, fs, i = c
    with tempfile.TemporaryDirectory() as d:
        os.mkdir(d + "/d"); [open(f"{d}/{n}", "wb").write(b) for n, b in fs.items()]
        r = subprocess.run([t] + args, cwd=d, env={"LC_ALL": "C", "PATH": os.environ["PATH"], **({"POSIXLY_CORRECT": "1"} if t in ("grep", "sed") else {})}, input=i or b"", capture_output=True); return r.returncode, re.sub(rb"\A(--- [^\t\n]*)\t.*\n(\+\+\+ [^\t\n]*)\t.*\n", lambda m: m[0][:0] + m[1].replace(b'"', b"") + b"\n" + m[2].replace(b'"', b"") + b"\n", r.stdout) if t == "diff" else r.stdout
def check(c, a, b, seen):
    x, said = a.split("; "); st, out = x.split(" "); st = int(st); out = bytes.fromhex(out); said = bytes.fromhex(said).decode()
    if "known here" in said or "only one" in said or "wanted" in said: seen["refused"] += 1; return
    missing = [n for n in c[1] if n[:3] == "nix"]; assert said.count("no such file") == len(missing) or st and b[0] and not out + b[1] and not said, ("messages", c, said); seen[c[0] + (" with a file missing" if missing else "")] += 1
    if c[0] == "paste" and "-s" in c[1] and missing: seen["paste -s, not compared: the real one goes on with the other file"] += 1
    elif c[0] == "diff" and (st, out) != b:      # another way from one file to the other; its theorem says that it is a shortest one
        n = lambda o: sum(1 for l in o.split(b"\n")[2 * ("-u" in c[1] or "-U" in c[1]):] if l[:1] in (b"<", b">", b"+", b"-") and l != b"---"); assert st == b[0] == 1 and n(out) <= n(b[1]), ("a longer way than the real tool", c, "real", b, "ours", (st, out)); seen["diff, another way, not longer than the real one's"] += 1
    elif c[0] == "sed" and (st, out) != b: assert st == b[0] and out == b[1] + b"\n" and any(f and f[-1:] != b"\n" for f in c[2].values()), ("not as the real tool", c, "real", b, "ours", (st, out)); seen["sed, a newline more at the end of a file that had none"] += 1
    elif b[0] and not b[1] and (not missing or "-Y" in c[1]): assert st and not out, ("not as the real tool", c, "real", b, "ours", st, out, said)      # a wrong option: the number may differ
    elif c[0] == "od" and missing: assert st == b[0] == 1; seen["od, not compared: GNU's gives zeros for the bytes behind a missing file"] += 1
    else: assert (st, out) == b, ("not as the real tool", c, "real", b, "ours", (st, out))
if __name__ == "__main__":
    D = O + "/operands"; os.makedirs(D, exist_ok=True); E = {**os.environ, "LEAN_PATH": D + ":" + L}; run = lambda *a, c=None: subprocess.run(a, cwd=c, env=E, check=True, stderr=subprocess.PIPE)
    lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip())); src = {"Tools": L, "Hex": L, "Sha256": L, "Cmp": L, "Du": L, "Session": L, **{"More" + n: L for n in "Grep Sed Diff Patch Comm Join Paste Tr Printf Tsort".split()}, "Shell": H + "/../spec", "Operands": H + "/../spec", "Operand": H}
    def one(m):
        if src[m] == L and os.path.exists(f"{D}/{m}.o") and os.path.getmtime(f"{D}/{m}.o") > os.path.getmtime(f"{L}/{m}.lean"): return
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
