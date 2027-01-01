#!/usr/bin/env python3
"""edges.py NANORUN B2.BIN : + - * / % on Nats at the limits, run as RISC-V code against Python's numbers, in both directions: the program stops with status -75 if and only if the result is 2^64
or more, else status 0 and the exact value.  The operands are every pair of VALS, both read from the input (`x`), or one of them written in the program as a number (`l`, `r`).  UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); from fuzz4 import CV, MAIN
NR, B2 = map(os.path.abspath, sys.argv[1:3]); W = tempfile.mkdtemp(); T = 2 ** 64
VALS = [0, 1, 2, 3, 2**32 - 1, 2**32, 2**32 + 1, 2**33, 2**63 - 1, 2**63, 2**63 + 1, T // 3, T - 2, T - 1]
OPS = {"+": lambda a, b: a + b, "-": lambda a, b: max(a - b, 0), "*": lambda a, b: a * b, "/": lambda a, b: a // b if b else 0, "%": lambda a, b: a % b if b else a}
RD = "def r8 (x : List UInt8) (i : UInt64) : UInt64 := rd x i + (rd x (i + 1) <<< 8) + (rd x (i + 2) <<< 16) + (rd x (i + 3) <<< 24) + (rd x (i + 4) <<< 32) + (rd x (i + 5) <<< 40) + (rd x (i + 6) <<< 48) + (rd x (i + 7) <<< 56)\n"
def run(b, x, t):
    open(t + ".x", "wb").write(x); open(t + ".o", "wb").close(); e = subprocess.run([NR, b, t + ".x", t + ".o", "64"], capture_output=True, text=True).stderr
    m = re.search(r"status (-?\d+)", e); assert m, e; return int(m[1]), open(t + ".o", "rb").read()
def prog(z):
    k, kind, lit = z; t = f"{W}/{k}"; A, B = {"x": ("a", "b"), "l": (str(lit), "b"), "r": ("a", str(lit))}[kind]
    g = "def g (c : UInt64) (a b : Nat) : Nat := if c == 0 then " + " else ".join(f"{A} {o} {B}" + (f" else if c == {i + 1} then" if i < 3 else "") for i, o in enumerate(OPS)).replace("then else", "then") + "\n"
    src = CV + RD + g + MAIN % "ofN (g (rd x 0) (toN (r8 x 1)) (toN (r8 x 9)))"; s, c = run(B2, src.encode(), t) if open(t + ".src", "w").write(src) else None; assert s == 0 and c, ("refused", src)
    open(t + ".bin", "wb").write(c); n = big = lim = neg = zero = 0
    for i, (o, f) in enumerate(OPS.items()):
        for a in [lit] if kind == "l" else VALS:
            for b in [lit] if kind == "r" else VALS:
                s, y = run(t + ".bin", bytes([i]) + a.to_bytes(8, "little") + b.to_bytes(8, "little"), t); v = f(a, b); want = (-75, b"") if v >= T else (0, v.to_bytes(8, "little")); n += 1
                assert (s, y) == want, (a, o, b, "got", s, y, "want", want); big += v >= T; lim += o in "+*" and v in (T - 1, T); neg += o == "-" and b > a; zero += o in "/%" and b == 0
    return n, big, lim, neg, zero
if __name__ == "__main__":
    J = [(0, "x", 0)] + [(1 + i, k, v) for i, (k, v) in enumerate((k, v) for k in "lr" for v in VALS)]
    with ThreadPoolExecutor(4) as p: R = list(p.map(prog, J))
    n, big, lim, neg, zero = map(sum, zip(*R)); assert big and lim and neg and zero
    print(f"edges: {len(J)} programs, {n} results right; {big} stops at 2^64 or more; {lim} sums and products exactly 2^64 - 1 or 2^64; {neg} differences below 0; {zero} divisions by 0")
