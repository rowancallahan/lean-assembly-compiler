#!/usr/bin/env python3
"""binary.py CHECK CODE NANORUN DIR : the texts p* that a script of this folder has left in DIR, again: (1) the desugaring in nano code says what its rules say (CODE, code.lean); (2) the compiler B2.bin
accepts exactly what the rules accept (CHECK, `emitXs`), and the machine code gives the values of the rules (`Sem`), which the other scripts have compared with Lean's.  Exit 1 on a difference."""
import glob, os, re, subprocess, sys
from multiprocessing import Pool
import both
CH, CO, RUN, D = map(os.path.abspath, sys.argv[1:5]); B2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../v2self/B2.bin")
def go(z):
    k, L = z; f = f"{D}/b{k}"
    open(f + ".list", "w").write("".join(x + "\n" for x in L)); open(f + ".ins", "w").write("".join(f"{a} {b}\n" for a, b in both.IN))
    out = lambda *a: [l.split(" ", 1)[1].strip() for l in subprocess.run(a, capture_output=True, text=True, check=True).stdout.splitlines()]
    v = out(CH, f + ".list", f + ".ins"); c = out(CO, f + ".list"); assert len(v) == len(c) == len(L)
    bad = [(x, "code: " + w) for x, w in zip(L, c) if "DIFFERS" in w and "code ok" in w]; n = 0   # rules: empty text, code: refused (no def at all): the compiler refuses it too
    for x, w in zip(L, v):
        p = subprocess.run([RUN, B2, x, f + ".bin", "1900"], capture_output=True, text=True); assert "a0 =" in p.stderr, (x, p.stderr)
        ok = "a0 = 0 " in p.stderr
        if ok != w.startswith("ok"): bad.append((x, f"compiler {ok}, rules {w}")); continue
        if not ok: continue
        n += 1; r = []
        for a, b in both.IN:
            open(f + ".in", "wb").write(bytes([a, b])); q = subprocess.run([RUN, f + ".bin", f + ".in", f + ".out"], capture_output=True, text=True); z = re.search(r"a0 = ([01])\b", q.stderr); assert z, (x, q.stderr)
            r.append("" if z[1] == "1" else " ".join(str(y) for y in open(f + ".out", "rb").read()))   # 1: the output is empty
        if "ok = " + ";".join(r) != w: bad.append((x, f"machine {r}, rules {w}"))
    return n, bad
if __name__ == "__main__":
    P = sorted(glob.glob(D + "/p*")); assert P
    with Pool(4) as pool: R = pool.map(go, [(k, P[k:k + 60]) for k in range(0, len(P), 60)], chunksize=1)
    bad = [b for _, l in R for b in l]; print(f"enumnative/binary: {len(P)} texts, {sum(n for n, _ in R)} accepted by B2.bin with the values of the rules, {len(bad)} differ")
    for b in bad[:8]: print("  BAD", b)
    sys.exit(1 if bad else 0)
