#!/usr/bin/env python3
"""natural.py CHECK DIR LIST.txt.. : natural programs with `Nat` (natural/*.txt): does the prototype accept each as written, and are its values Lean's?
Each entry: `#### name | where`, the text as a person wrote it, `-- m`, then `def g (a b c : Nat) : Nat` that calls it; the entry point is added here."""
import os, re, subprocess, sys
CHECK, D, L = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), sys.argv[3:]; os.makedirs(D, exist_ok=True)
H = os.path.dirname(os.path.abspath(__file__)); LEAN = os.environ.get("LEAN", "lean")
PRE = open(f"{H}/../../../Nano/Main/Prelude.lean").read() + "\ndef toN (a : UInt64) : Nat := a.toNat\ndef ofN (n : Nat) : UInt64 := UInt64.ofNat n\n"
WR = """
def w8 : Nat → List UInt8 → List UInt8 → UInt64 → List UInt8
  | 0, x, o, v => o
  | n + 1, x, o, v => w8 n x (put o v) (v >>> 8)
def m (x : List UInt8) : List UInt8 := w8 8 x [] (ofN (g (toN (rd x 0)) (toN (rd x 1)) (toN (rd x 2))))
"""
INS = [[0, 0, 0], [1, 2, 3], [7, 5, 9], [12, 18, 4], [97, 13, 200], [255, 255, 255], [48, 36, 60], [100, 1, 0]]
open(f"{D}/ins", "w").write("\n".join(" ".join(map(str, i)) for i in INS) + "\n"); P = []
for f in L:
    for b in re.split(r"(?m)^#### ", open(f).read())[1:]:
        h, t = b.split("\n", 1); n, w = h.split(" | "); assert t.count("-- m\n") == 1, n; P.append((os.path.basename(f)[:-4], n, t.replace("-- m\n", "") + WR))
for i, (_, _, t) in enumerate(P): open(f"{D}/{i}.lean", "w").write(t)
open(f"{D}/list", "w").write("".join(f"{D}/{i}.lean\n" for i in range(len(P))))
R = [l.split(" ", 1)[1] for l in subprocess.run([CHECK, f"{D}/list", f"{D}/ins"], capture_output=True, text=True, check=True).stdout.splitlines()]; assert len(R) == len(P)
def lean(i):
    open(f"{D}/L{i}.lean", "w").write(PRE + P[i][2] + "".join(f"#eval IO.println (\" \".intercalate ((m {x}).map fun b => toString b.toNat))\n" for x in INS))
    r = subprocess.run([LEAN, f"{D}/L{i}.lean"], capture_output=True, text=True, timeout=300)
    return None if r.returncode or "error" in r.stdout else ";".join(l for l in r.stdout.splitlines() if re.fullmatch(r"\d+( \d+)*", l)), r.stdout
bad = 0
for i, (s, n, t) in enumerate(P):
    v, o = lean(i); r = R[i]
    if v is None: k = "LEAN REJECTS: " + o[:200]; bad += 1
    elif r.startswith("ok"):
        a, b = r[5:].split(";"), v.split(";"); assert len(a) == len(b) == len(INS), (n, a, b)
        d = [j for j in range(len(a)) if a[j] != b[j] and a[j] != "cap"]; bad += bool(d); c = a.count("cap")
        k = "WRONG VALUE " + str([(INS[j], a[j], b[j]) for j in d]) if d else "accepted" + (f", {c} of {len(a)} inputs stop" if c else "")
    else: k = "refused: " + r
    print(f"{s:5} {n:22} {k}")
print(f"{len(P)} programs, {sum(r.startswith('ok') for r in R)} accepted, {bad} wrong"); sys.exit(bool(bad))
