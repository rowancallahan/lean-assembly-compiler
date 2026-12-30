#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""prompt.py OUTDIR LEANDIR N [SEED]: after operands.py. spec/Prompt.lean, the shell with its tools on a directory, against bash with the real tools: whole scripts, typed key by key; the same output and the same status at the end, unless it was refused or stopped. Without `ls`, `find`, `du`, `help`, which are ours alone, without what operands.py says is different, and without `wc < FILE`: GNU's makes the columns narrower than behind a `|`, ours does not. UNPROVEN test glue."""
import collections, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1
H = os.path.dirname(os.path.abspath(__file__)); NAMES = ["A.TXT", "B.TXT", "C", "D.C", "E.TXT"]; BASH = "test expr printf echo".split()
def simple(R, first, vs):
    f = lambda: R.choice(NAMES + ["NIX"]) if R.random() < .7 else R.choice(["*.TXT", "?", "*", "*.C", "N*"]) if R.random() < .7 or not vs else f'"${R.choice(vs)}"'
    fs = lambda k=(1, 1, 2, 3): " " + " ".join(f() for _ in range(R.choice(k)))
    t, o = R.choice([("cat", [""]), ("grep", ["a", "-n b", "-c a", "-l a", "-v b", "-q a", "-e a -e b", "'[ab]x*'"]), ("sed", ["-n 2p", "s/a/X/g", "'$d'", "'/b/d'"]), ("head", ["-n 2", "-c 7", ""]), ("tail", ["-n 2", "-n +2", ""]), ("wc", ["", "-l", "-c"]), ("sort", ["", "-r", "-u"]), ("cut", ["-b 1-3", "-d a -f 2"]), ("nl", [""]), ("cksum", [""]), ("sha256sum", [""]), ("fold", ["-w 5"]), ("expand", [""])])
    if R.random() < .25: return R.choice([lambda: "echo " + R.choice(["a b", '"$?"', "'x  y'", "*"] + [f'"${v}"' for v in vs]), lambda: "printf '%s-%d\\n' a 5 b 6", lambda: f"test {R.choice(['a = a', 'a = b', '3 -lt 4', 'x'])}", lambda: "expr 3 + 4", lambda: "true", lambda: "false", lambda: "basename d/A.TXT .TXT", lambda: "cal 9 1752"][:7])()
    if not first and R.random() < .8: return R.choice([f"{t} {R.choice(o)}", "tr a-z A-Z", "uniq -c", "tr -d a", "dd bs=3 count=2"])
    return f"{t} {R.choice(o)}{fs()}" if R.random() < .85 or t == "wc" else f"{t} {R.choice(o)} < {R.choice(NAMES + ['NIX'])}"
def script(R, vs, deep=0):
    pipe = lambda: " | ".join(simple(R, i == 0, vs) for i in range(R.choice([1, 1, 1, 2, 3])))
    def one():
        k = R.random()
        if k < .6 or deep > 1: return pipe()
        if k < .7: vs.append("x"); return R.choice(["x=A.TXT", "x='a b'", 'x="$?"'])
        if k < .85: return f"if {pipe()}; then {script(R, vs, deep + 1)}; " + (f"else {script(R, vs, deep + 1)}; " if R.random() < .5 else "") + "fi"
        vs.append("f"); return f"for f in {R.choice(['*.TXT', 'A.TXT C', '*', 'a b'])}; do {script(R, vs, deep + 1)}; done"
    return R.choice(["; ", "\n", " && ", " || "]).join(one() for _ in range(R.choice([1, 1, 2, 3])))
def case(i):
    R = random.Random(f"{SEED}/{i}"); fs = {n: "".join(R.choice(["a", "b", "ab", " ", "x", "\n", "\n", "bx a\n"]) for _ in range(R.choice([0, 3, 20]))).encode() for n in NAMES if R.random() < .8}; return script(R, []) + "\n", {n: b + b"\n" * (b[-1:] not in (b"", b"\n")) for n, b in fs.items()}
def real(c):
    with tempfile.TemporaryDirectory() as d:
        [open(f"{d}/{n}", "wb").write(b) for n, b in c[1].items()]
        r = subprocess.run(["/bin/bash", "--norc", "--noprofile", "-c", c[0]], cwd=d, env={"LC_ALL": "C", "PATH": os.environ["PATH"], "POSIXLY_CORRECT": "1"}, stdin=subprocess.DEVNULL, capture_output=True, timeout=20); return r.returncode, r.stdout
# where we differ from bash, on purpose: small letters and capitals are the same in a pattern; and what is said if a pattern finds nothing
OWN = [("echo *.txt b*\n", b"A.TXT B.TXT B.TXT\n", ""), ("echo '*'.txt ?.Txt\n", b"*.txt A.TXT B.TXT\n", ""), ("cat *.nix\n", b"", "*.nix: not there"), ("for f in n*; do cat \"$f\"; done\n", b"", "n*: not there"), ("grep a a.txt *.nix\n", b"a.txt:ab\n", "*.nix: not there")]
if __name__ == "__main__":
    D = O + "/operands"; E = {**os.environ, "LEAN_PATH": D + ":" + L}; run = lambda *a, c=None: subprocess.run(a, cwd=c, env=E, check=True, stderr=subprocess.PIPE)
    lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip()))
    for m, s in {"Prompt": H + "/../spec", "Prompts": H}.items(): run("lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", "-o", f"{D}/{m}.olean", "-c", f"{D}/{m}.c", f"{m}.lean", c=s); run(lean + "/leanc", "-O1", "-c", "-o", f"{D}/{m}.o", f"{D}/{m}.c")
    run(lean + "/leanc", "-o", D + "/prompt", *(f"{D}/{f}" for f in sorted(os.listdir(D)) if f[-2:] == ".o" and f not in ("Operand.o", "Glob.o", "Globs.o")))
    h = lambda b: b.hex() or "-"; C = [(t, {"A.TXT": b"ab\n", "B.TXT": b""}) for t, _, _ in OWN] + [c for c in map(case, range(2 * N)) if max(map(len, c[0].split("\n"))) <= 200][:N]; N = len(C)      # a typed line has at most 200 letters
    r = subprocess.run([D + "/prompt"], input="".join(h(t.replace("\n", "\r").encode()) + ";" + " ".join(h(n.encode()) + " " + h(b) for n, b in fs.items()) + "\n" for t, fs in C), capture_output=True, text=True); assert r.returncode == 0, r.stderr[-500:]
    A = r.stdout.split("\n")[:-1]; assert len(A) == N; seen = collections.Counter(); bad = 0
    for (t, o, s), a in zip(OWN, A): a = a.split("; "); assert (bytes.fromhex(a[0].split(" ")[1]), bytes.fromhex(a[3]).decode()[:len(s)]) == (o, s) and (s or not a[3]), (t, a)
    C, A = C[len(OWN):], A[len(OWN):]; N = len(C)
    with ThreadPoolExecutor(8) as p: B = list(p.map(real, C))
    for c, a, b in zip(C, A, B):
        x, why, open_, said, shown = a.split("; "); st, out = x.split(" "); why, said, shown = (bytes.fromhex(z).decode("latin1") for z in (why, said, shown))
        if why or open_ != "0": seen[why or "a line more"] += 1; continue
        if "wanted" in said: seen["a tool said that an input is wanted"] += 1; continue
        if (int(st), bytes.fromhex(out)) != b:
            bad += 1
            if bad < 6: print("BAD ", c, "\n  bash", b, "\n  ours", (int(st), bytes.fromhex(out)), said)
        else: seen["the same"] += 1
    if "SHOW" in os.environ: print(shown)
    print("BAD " if bad else "ok  ", f"{N} scripts, {bad} not as bash: {dict(seen)}"); sys.exit(bad > 0)
