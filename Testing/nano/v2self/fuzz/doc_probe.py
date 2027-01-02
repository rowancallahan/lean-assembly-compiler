#!/usr/bin/env python3
"""doc_probe.py CHECK DIR [LEN]: where does the text of a doc comment begin and end?  Lean 4.35 skipped comments after `/--` and `/-!` before the text, Lean 4.37 does not: nano with the old
rule gave a WRONG VALUE under 4.37, without an error from either (2027-01-01).  A proof cannot see such a change: nano's rule is only a description of Lean's.
Every text of up to LEN (3) PIECES is put after each opener, before three tails.  TAIL 0 holds two defs `k`, and which one is code depends on where the comment ends; TAIL 1 is a plain end, in TAIL 2 a nested comment has to be open.
CHECK = numrule/check.lean.  Real Lean (doc_lean.lean) has to accept what nano accepts, with the same value.  Exit 1 on a finding, or if too little was compared.  UNPROVEN test glue."""
import collections, itertools, os, subprocess, sys
from multiprocessing import Pool
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(H + "/../../../.."); CH, D = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); LEN = int(sys.argv[3]) if len(sys.argv) > 3 else 3
PIECES = [" ", "\n", "\t", "\r\n", "\r", "--", "/-", "-/", "-", "/", "a", "/--", "/-!"]
K = "def k (a : UInt64) : UInt64 := a + "; M = "def m (i : List UInt8) : List UInt8 := put [] (k 0)\n"
TAIL = [f" {K}65 /- /-\n -/ {K}66 -- -/\n{M}", f" -/ {K}65\n{M}", f" -/ {K}65 -/ {K}66\n{M}"]
HAND = ["/-- -- -/" + TAIL[0], "/-- /- a -/ -- -/" + TAIL[0], "/-! -- -/" + TAIL[0], "/--\n-- -/" + TAIL[0], "/-- /--/ -/ -/" + TAIL[0], "/---/" + TAIL[0], "/-- -/ @[inline]" + TAIL[0]]
P = HAND + [o + "".join(p) + t for n in range(LEN + 1) for p in itertools.product(PIECES, repeat=n) for o in ("/--", "/-!") for t in TAIL]
def job(z):
    k, T = z; f = f"{D}/d{k}"; open(f + ".txt", "w").write("".join(" ".join(map(str, t.encode())) + "\n" for t in T)); open(f + ".ins", "w").write("0\n")
    for i, t in enumerate(T): open(f"{f}_{i}", "wb").write(t.encode())
    open(f + ".list", "w").write("".join(f"{f}_{i}\n" for i in range(len(T))))
    a = subprocess.run(["lake", "env", "lean", "--run", H + "/doc_lean.lean", f + ".txt"], cwd=R, capture_output=True, text=True); assert a.returncode == 0, a.stderr[-500:] + a.stdout[-500:]
    b = subprocess.run([CH, f + ".list", f + ".ins"], capture_output=True, text=True, check=True); a, b = a.stdout.split("\n")[:-1], [l.split(" ", 1)[1].strip() for l in b.stdout.splitlines()]; assert len(a) == len(b) == len(T)
    for i in range(len(T)): os.remove(f"{f}_{i}")
    return list(zip(T, a, b))
if __name__ == "__main__":
    os.makedirs(D, exist_ok=True); B = 1500
    with Pool(4) as p: X = [x for l in p.imap_unordered(job, [(k, P[k:k + B]) for k in range(0, len(P), B)]) for x in l]
    c = collections.Counter(); show = []
    for t, l, n in X:
        ok = n.startswith("ok"); v = n[5:] if ok else None; assert not ok or v in ("65", "66"), (t, n)
        r = "same value" if ok and v == l else "WRONG ACCEPT" if ok and l == "error" else "WRONG VALUE" if ok else "both refuse" if l == "error" else "only Lean accepts"
        c[r] += 1
        if ok: c["value " + v] += 1
        if r.startswith("WRONG"): show.append((r, t, l, n))
    for s in sorted(show, key=lambda s: len(s[1]))[:6]: print("  BAD", s)
    print(f"doc_probe: {len(X)} programs: {dict(c)}"); assert c["same value"] > 100 and c["value 65"] > 50 and c["value 66"] > 20, "too little was compared"; sys.exit(1 if show else 0)
