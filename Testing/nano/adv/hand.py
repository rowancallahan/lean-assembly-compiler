#!/usr/bin/env python3
"""hand.py NUMBER w PROGRAM.. : one comparison of the source (number as in sample.py) forced; per program: what the right and the broken compiler do, and Lean.  As a module: show(number, [programs])."""
import os, subprocess, sys
import together as T
from judge import alone, value
A = [l.rstrip("\n").split("\t") for l in open(T.X.H + "/cmall_after.tsv")]
def run(f, t):
    try: r = subprocess.run([T.X.H + "/shim", f], input=t.encode(), capture_output=True, timeout=10)
    except subprocess.TimeoutExpired: return "loop"
    return r.stdout if r.returncode == 0 and r.stdout else ("refused" if r.returncode in (0, 1) else "crash")
def show(no, P, also=()):
    """`also`: numbers of trials broken together with it"""
    L = [no, *also]; f = f"{T.X.W}/h{os.getpid()}"; assert T.build(T.put(*[(T.X.C[n // 2], T.forced(n // 2, A[n][3])) for n in L]), f); w = 0
    for t in P:
        g, b = run(T.X.H + "/cur.x86", t), run(f, t); le = alone(t)[0]; s = "no difference" if g == b else "RIGHT PROGRAM BROKEN" if isinstance(g, bytes) and le is not None else "WRONG ACCEPT" if isinstance(b, bytes) and (le is None or value(b) != le) else "accepts more, right"; w += s.isupper()
        print(no, *also, A[no][2], repr(t[:300]), "good", g if isinstance(g, str) else "accepts", "broken", b if isinstance(b, str) else "accepts", "Lean", "refuses" if le is None else "accepts", "=>", s, flush=True)
    return w
if __name__ == "__main__": show(int(sys.argv[1]), sys.argv[2:])
