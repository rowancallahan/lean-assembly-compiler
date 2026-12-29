#!/usr/bin/env python3
"""programs.py NANORUN COMPILER.bin OUT N: programs/*.lean read lists that they built.  On N random inputs each: nano's machine code = Lean's value = what the program is for
(sortcol: Python's stable sort; diff: a script that turns the one file into the other and keeps as many lines as possible).  UNPROVEN test glue."""
import os, random, re, subprocess, sys
from pathlib import Path
H = Path(__file__).resolve().parent; R = H.parents[2]; NR, B, O, N = sys.argv[1], sys.argv[2], Path(sys.argv[3]).resolve(), int(sys.argv[4]); O.mkdir(parents=True, exist_ok=True)
rng = random.Random(7); L = lambda n, f: b"".join(f() + b"\n" for _ in range(rng.randrange(n)))
def col(l, k): p = l.split(b" "); return p[k] if k < len(p) else b""
def sort(x): h, *t = x.split(b"\n")[:-1]; return b"".join(l + b"\n" for l in sorted(t, key=lambda l: col(l, int(h) - 1)))
def lcs(a, b):
    t = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    for i, p in enumerate(a):
        for j, q in enumerate(b): t[i + 1][j + 1] = t[i][j] + 1 if p == q else max(t[i][j + 1], t[i + 1][j])
    return t[-1][-1]
def isdiff(x, o):
    a, b = (f.split(b"\n")[:-1] for f in x.split(b"\0")); o = o.split(b"\n")[:-1]; side = lambda c: [l[1:] for l in o if l[:1] in c]
    return side((b" ", b"-")) == a and side((b" ", b"+")) == b and len(side((b" ",))) == lcs(a, b)
w = lambda: rng.choice([b"a", b"b", b"ab", b"", b"\xff", b"long word", b"z"]); word = lambda: bytes(rng.choice(b"ab\xc3z1") for _ in range(rng.randrange(1, 4)))
P = {"diff": (lambda: L(9, w) + b"\0" + L(9, w), isdiff), "sortcol": (lambda: b"%d\n" % rng.randrange(1, 4) + L(9, lambda: b" ".join(word() for _ in range(rng.randrange(1, 4)))), lambda x, o: o == sort(x))}
assert {f.stem for f in (H / "programs").glob("*.lean")} == set(P)
def nano(b, x, o):
    f = O / "in"; f.write_bytes(x); r = subprocess.run([NR, b, f, o, "1900"], capture_output=True, text=True).stderr; assert re.search(r"a0 = [01] ", r), r[-300:]; return Path(o).read_bytes()
t = "import Nano.Main.Prelude\n"; got = {}
for p, (inp, ok) in P.items():
    s = (H / f"programs/{p}.lean").read_text(); c = O / f"{p}.bin"; nano(B, s.encode(), c); X = [inp() for _ in range(N)]; got[p] = [nano(c, x, O / "out") for x in X]
    bad = [x for x, o in zip(X, got[p]) if not ok(x, o)]; assert not bad, (p, bad[0])
    t += f"namespace {p}\n{s}\n#eval IO.println s!\"RES {p} {{[{', '.join(str(list(x)) for x in X)}].map m}}\"\nend {p}\n"
f = O / "all.lean"; f.write_text(t); r = subprocess.run(["lake", "env", "lean", f], cwd=os.environ.get("LEANDIR", R), capture_output=True, text=True); assert r.returncode == 0, r.stdout[-600:]
for p, l in re.findall(r"RES (\w+) (.*)", r.stdout): assert l == str([list(o) for o in got.pop(p)]), p
assert not got; print(f"readbuilt programs: {', '.join(P)}, {N} inputs each: nano = Lean = what they are for")
