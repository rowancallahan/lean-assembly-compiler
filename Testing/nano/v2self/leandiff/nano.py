#!/usr/bin/env python3
"""nano.py BIN OUT: the compiler on pairs.txt (BIN: B2.bin and shim_rv): a program must be refused, or give the value of the new Lean.  REFUSED: valid programs that nano refuses.
Exit 1 on another answer.  Step regress.  UNPROVEN test glue."""
import ast, os, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); B, O = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); os.makedirs(O, exist_ok=True)
INS = [[], [0], [1, 200, 3, 1, 8, 5, 255, 254, 253, 7]]; REFUSED = {"def `enumToBitVec`", "`let throws`", "gap in a text", "character", "number of a plain `let`", "nested `match`, the bars", "number compared with a number"}; bad = acc = n = 0      # INS: as in one.lean
def run(code, inp): return subprocess.run(["qemu-riscv64", B + "/shim_rv", code], input=inp, capture_output=True, check=False).stdout
for b in open(H + "/pairs.txt").read().split("\n## ")[1:]:
    h, t = b.split("\n", 1); name, _, new = h.split(" | "); n += 1; f = f"{O}/p{n}"
    open(f, "wb").write(run(B + "/B2.bin", (t.rstrip("\n").replace("␉", "\t").replace("␍", "\r") + "\n").encode()))
    got = "refused" if os.path.getsize(f) == 0 else [list(run(f, bytes(i))) for i in INS]; acc += got != "refused"
    want = "refused" if new == "error" or name in REFUSED else ast.literal_eval(new)
    if got != want: bad += 1; print("BAD", name, "| nano", got, "| Lean", new)
assert n >= 32 and acc >= 15, (n, acc); print(f"leandiff: {n} programs, {acc} accepted, {bad} bad"); sys.exit(1 if bad else 0)
