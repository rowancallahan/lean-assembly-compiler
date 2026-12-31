#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""gaps.py NANORUN COMPILER.bin PRELUDE.lean W: small texts, each through nano's compiler and through Lean; for what both take the output on some inputs is compared. UNPROVEN test glue."""
import os, re, subprocess, sys
NR, B, PRE, W = sys.argv[1:5]; os.makedirs(W, exist_ok=True); INP = [b"", b"\7", bytes([200, 100, 1, 255, 0, 17, 128, 99, 3, 250]), bytes(range(5, 60))]
P = open(PRE).read(); P = "set_option linter.all false\n" + P[P.index("def rd"):]
def lean(t, want):
    f = W + "/t.lean"; open(f, "w").write(P + "\n" + t + ("\n" + "".join(f'#eval IO.println s!"OUT {{m {list(i)}}}"\n' for i in INP) if want else ""))
    r = subprocess.run(["lean", f], capture_output=True, text=True); return None if re.search(r"error", r.stdout) else [eval(l) for l in re.findall(r"OUT (\[.*\])", r.stdout)], r.stdout
def nano(t):
    f = W + "/n.lean"; open(f, "w").write(t); o = W + "/n.bin"
    if os.path.exists(o): os.remove(o)
    subprocess.run([NR, B, f, o, "1024"], capture_output=True)
    if not os.path.exists(o) or not os.path.getsize(o): return None
    r = []
    for i in INP:
        open(W + "/in", "wb").write(i); q = W + "/out"
        if os.path.exists(q): os.remove(q)
        e = subprocess.run([NR, o, W + "/in", q, "64"], capture_output=True, text=True).stderr; a = int(re.search(r"a0 = (-?\d+)", e)[1]); assert a in (0, 1), e
        r.append(list(open(q, "rb").read()) if a == 0 else [])
    return r
def test(name, t):
    l, msg = lean(t, True); n = nano(t)
    v = "Lean refuses: " + msg[:200].replace("\n", " ") if l is None else "refused" if n is None else "ok" if n == l else f"WRONG {n} {l}"
    print(f"{name:44} {v}", flush=True); return v
if __name__ == "__main__":
    M = "def m (x : List UInt8) : List UInt8 := "; g = lambda i: f"(rd x {i}).toUInt8"
    for n, t in eval(open(sys.argv[5]).read(), {"M": M, "g": g}): test(n, t)
