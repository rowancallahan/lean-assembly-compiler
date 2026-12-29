#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""fuzz.py OUTDIR LEANDIR N [SEED]: random sessions: the compiled programs under Linux (host.c, the same loop as in the firmware) against the specification itself, run by Lean: what is on the screen after every key. LEANDIR: where check.sh was. UNPROVEN test glue."""
import os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
O, L, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 1      # qemu.py reads them too
H = os.path.dirname(os.path.abspath(__file__))
W = [b"foo", b"bar", b"a", b"B", b"zz", b"\x1b[31m", b"\x1b[2J", b"\r", b"\b\b\b", b"\t", b" ", b"  ", b"\xc3\xa9", b"\xe2\x80\xae", b"\0", b"\xff", b"\x7f", b"# cat a", b"> ", b"\\x1b", b"------->", b"_", b"%", b"12"]
def text(R):
    k = R.random()
    if k < .1: return bytes(R.randrange(256) for _ in range(R.randrange(300)))
    if k < .15: return R.choice([b"", b"\n", b" ", b"\n\n", b"x"])
    if k < .25: return b"".join(b"line %d\n" % i for i in range(R.randrange(200)))
    return b"".join(b"".join(R.choice(W) for _ in range(R.choice([0, 1, 3, 8, R.randrange(80)]))) + b"\n" for _ in range(R.randrange(12))) + R.choice([b"", b"end", b"end  "])
def command(R, names):
    f = lambda: R.choice(names + ["nix"]) if R.random() < .97 else "a b"
    q = lambda s: f"'{s}'" if " " in s or R.random() < .1 else s
    word = lambda: q(R.choice(["foo", "bar", "a", "zz", "a  b", "", "\\", "[", "x" * R.randrange(60)]) or "''")
    def tool(first):
        t = R.choice(["cat", "echo", "grep", "head", "sort", "tail", "wc", "ls"]); o = {"tail": lambda: R.choice(["", "-n 3", "-n +4", "-c 20", "-c +9", "-n 0", "-n x"]), "ls": lambda: " ".join(q(R.choice(["", "/", "d", "d/", "d/e", "a", "a/", "x//", "nix"]) or "''") for _ in range(R.choice([0, 0, 1, 1, 2, 3]))), "cat": lambda: " ".join(q(f()) for _ in range(R.choice([0, 1, 2, 3]))) if first or R.random() < .2 else "", "echo": lambda: " ".join(word() for _ in range(R.randrange(5))),
            "grep": lambda: " ".join(R.sample(["-v", "-c", "-i", "-n", "-x", "-q", "-F", "-Z", "--"], R.choice([0, 0, 1, 2]))) + " " + word(), "head": lambda: R.choice(["", "-n 3", "-c 20", "-n 0", "-n1", "-c x", "-n 100"]), "sort": lambda: R.choice(["", "-r", "-u", "-ru", "x"]), "wc": lambda: R.choice(["", "-l", "-w", "-c", "-lw", "-q"])}[t]()
        t = R.choice([t] * 20 + ["foo", "Cat", "catx", "ca", "echo2", "l", "lsx", "cat d/"]); return (f"{t} {o}" + (R.choice([" < ", " ", " "]) + q(f()) if first and t not in ("cat", "echo") or R.random() < .04 else "") + " " * R.choice([0, 0, 1])) if R.random() < .97 else R.choice(["", "<", "a <", "< a cat", "'"])
    n = R.choice([1, 1, 1, 2, 2, 3, 4]); return R.choice(["|", " | "]).join(tool(i == 0) for i in range(n))
def case(i):
    R = random.Random(f"{SEED}/{i}"); names = ["a", "b.txt", "c"]; fs = {n: text(R) for n in names + ["/", "d/", "d/e/"]};      # what is at a path that ends in / can be any text here
    cols, rows = R.randrange(45, 100), R.randrange(16, 50); k = b""
    for _ in range(R.randrange(1, 6)):
        c = command(R, names).encode()
        for b in c:
            if R.random() < .03: k += bytes([R.choice([8, 65, 1, 9, 27, 200, 127, 0, 10]), 8])
            k += bytes([b])
        k += b"\r"
    if R.random() < .3: k += R.choice([b"x" * 230, b" " * 5, b"ab" * 80 + b"\b" * 170]) + b"\r"
    return cols, rows, fs, k
def limits():      # at the limit of 900000 bytes, and one more: a file, the files of `cat` together (4 more for each), an output
    size = lambda n: (b"a line of some letters\n" * 40000)[:n]; ok = 900000
    for x, y, c in (ok, 0, "wc < a"), (ok + 1, 0, "wc < a"), (ok, 0, "cat a | wc"), (ok + 1, 0, "cat a"), (500000, 399996, "cat a b.txt | wc"), (500000, 399997, "cat a b.txt | wc"), (ok - 4, 0, "cat a b.txt c | wc -c"), (ok - 8, 0, "cat a b.txt c"), (ok - 8, 1, "cat a b.txt c"), (ok, 0, "cat a b.txt"), (ok, 1, "cat a nix"), \
        (ok + 1, 0, "cat a nix"), (899999, 0, "sort -u < a | wc"), (800000, 0, "grep -n line < a | wc"), (800000, 0, "grep line < a | wc"), (ok, 0, "cat a | cat | cat"): yield 60, 20, {"a": size(x), "b.txt": size(y), "c": b""}, c.encode() + b"\r"
def ours(c):
    cols, rows, fs, k = c
    with tempfile.TemporaryDirectory() as d:
        for n, b in fs.items(): os.makedirs(os.path.dirname(f"{d}/{n}"), exist_ok=True); open(f"{d}/{n}" + ".ls" * n.endswith("/"), "wb").write(b)
        r = subprocess.run([O + "/host", O + "/w", d, str(cols), str(rows)], input=k, capture_output=True)
    z = 2 * rows * (cols + 2); assert r.returncode == 0, (r.stderr, c); assert len(r.stdout) == z * (len(k) + 1), c
    return [int.from_bytes(r.stdout[i:i + z], "big") % (2 ** 61 - 1) for i in range(0, len(r.stdout), z)]
def spec(cs):
    q = "".join(f"{bytes([c, r, len(fs)]).hex()}\n" + "".join(f"{n.encode().hex()}\n{b.hex()}\n" for n, b in fs.items()) + k.hex() + "\n" for c, r, fs, k in cs)
    r = subprocess.run([O + "/spec"], input=q, capture_output=True, text=True); assert r.returncode == 0, r.stderr; return [list(map(int, l.split())) for l in r.stdout.split("\n")[:-1]]
# the specification as a program: Lean's own compiler, much faster than its interpreter. Only made again if something in it is new
def build():
    lean = os.path.dirname(os.path.realpath(subprocess.run(["which", "lean"], capture_output=True, text=True).stdout.strip())); src = {"Tools": L, "Session": L, "Spec": H}; E = {**os.environ, "LEAN_PATH": L}
    if os.path.exists(O + "/spec") and all(os.path.getmtime(f"{d}/{m}.lean") < os.path.getmtime(O + "/spec") for m, d in src.items()): return
    def one(m): subprocess.run(["lean", "-Dlinter.all=false", "-DmaxRecDepth=100000", "-c", f"{O}/{m}.c", f"{m}.lean"], cwd=src[m], env=E, check=True); subprocess.run([lean + "/leanc", "-O1", "-c", "-o", f"{O}/{m}.o", f"{O}/{m}.c"], check=True)
    with ThreadPoolExecutor(3) as p: list(p.map(one, src))
    subprocess.run([lean + "/leanc", "-o", O + "/spec", *(f"{O}/{m}.o" for m in src)], check=True)
if __name__ == "__main__":
    build()
    C = [case(i) for i in range(N)] + list(limits()); N = len(C); J = os.cpu_count()
    with ThreadPoolExecutor(2 * J) as p: b = [None] * N; parts = [p.submit(spec, C[j::J]) for j in range(J)]; a = list(p.map(ours, C)); parts = [q.result() for q in parts]
    for j in range(J): b[j::J] = parts[j]
    for c, x, y in zip(C, a, b):
        if x != y: i = next(i for i, (p, q) in enumerate(zip(x, y)) if p != q); sys.exit(f"BAD  after key {i} of {c[3][:i]!r} on {c[0]} x {c[1]}, files {c[2]}")
    print(f"ok   {N} sessions, {sum(map(len, a))} pictures: the compiled programs show what the specification says")
