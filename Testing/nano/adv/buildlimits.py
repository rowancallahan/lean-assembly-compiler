#!/usr/bin/env python3
"""buildlimits.py : how long and how deep the forms that build lists may be (texts up to 256 KB): per form the largest size that compiles, how the compiler ends at the next size and at 2 and 4 times it (each must be a refusal, status 0 or 1, or a stop without output), its time there, and Lean on the largest size up to 1,000 (values).
For a compiler with step 2 of the lists.  After prep.sh."""
import os, re, subprocess, sys, time
from multiprocessing import Pool
from judge import H, W, alone, nano
F = "def f : List UInt8 → List UInt8\n  | [] => {}\n  | b :: t => {}\n"; M = "def m (i : List UInt8) : List UInt8 := f i\n"; G = "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; "
r = lambda x: lambda n: G + x(n) + "\n"; arm = lambda x: lambda n: F.format("[]", x(n)) + M
C = {"chain a :: b :: ..": r(lambda n: "a.toUInt8 :: " * n + "[]"), "[a, a, ..]": r(lambda n: "[" + ", ".join(["a.toUInt8"] * n) + "]"), "[1, 2, ..]": r(lambda n: "[" + ", ".join(str(k % 300) for k in range(n)) + "]"), "[a] ++ [a] ++ ..": r(lambda n: " ++ ".join(["[a.toUInt8]"] * n)), "i ++ i ++ ..": r(lambda n: " ++ ".join(["i"] * n)),
     "(( .. ++ [1]) ++ [1])": r(lambda n: "(" * n + "[a.toUInt8]" + " ++ [1])" * n), "[1] ++ ([1] ++ ( .. ))": r(lambda n: "[1] ++ (" * n + "[2]" + ")" * n), "( ) around a list": r(lambda n: "(" * n + "a.toUInt8 :: []" + ")" * n), "(1 :: (1 :: ..))": r(lambda n: "(1 :: " * n + "[]" + ")" * n),
     "if in else, lists": r(lambda n: "".join(f"if a < {k % 250} then [{k % 250}] else " for k in range(n)) + "[]"), "if in then, lists": r(lambda n: "if a < 200 then " * n + "[1]" + " else []" * n), "(if ..) ++ (if ..) ++ ..": r(lambda n: "(if a < 9 then [1] else []) ++ " * n + "[]"),
     "let y := y ++ [1]": r(lambda n: "let y := i ++ [2]; " + "let y := y ++ [1]; " * n + "y"), "b :: b :: .. f t": arm(lambda n: "b :: " * n + "f t"), "f t ++ [b] ++ ..": arm(lambda n: "f t" + " ++ [b]" * n), "defs that build": lambda n: "".join(f"def z{k} (a : UInt64) : List UInt8 := a.toUInt8 :: [1]\n" for k in range(n)) + "def m (i : List UInt8) : List UInt8 := z0 5\n",
     "defs that walk a list": lambda n: "".join(f"def z{k} : List UInt8 → List UInt8\n  | [] => []\n  | b :: t => b :: z{k} t\n" for k in range(n)) + "def m (i : List UInt8) : List UInt8 := z0 i\n", "defs that copy": lambda n: "".join(f"def z{k} (y : Bytes) : List UInt8 := y ++ y\n" for k in range(n)) + "def m (i : List UInt8) : List UInt8 := z0 []\n"}
def end(t):
    s = time.time()
    try: r = subprocess.run([H + "/shim", H + "/cur.x86"], input=t.encode(), capture_output=True, timeout=120)
    except subprocess.TimeoutExpired: return "over 120 s"
    a = re.search(rb"status (-?\d+), (\d+)", r.stderr); assert a, r.stderr[-200:]; assert int(a[1]) >= 0 or a[2] == b"0" or not r.stdout, r.stderr; return ("compiles" if r.stdout else f"status {a[1].decode()}") + f" {time.time() - s:.1f} s"
def row(k):
    f = C[k]; top = 1
    while len(f(2 * top)) < 2 ** 18: top *= 2
    if end(f(top)).startswith("compiles"): lo, hi = top, None
    else:
        lo, hi = 0, top
        while hi - lo > 1:
            m = (lo + hi) // 2; lo, hi = (m, hi) if end(f(m)).startswith("compiles") else (lo, m)
    q = min(lo, 1000); v = nano(f(q)) if q else None; l = alone(f(q))[0] if q else None
    return k, lo, len(f(lo)), [end(f(lo))] + [end(f(x)) for x in ((hi, 2 * hi, 4 * hi) if hi else ())], q, "same values" if v is not None and v == l else "Lean: no answer or refused" if l in (None, "slow") else "WRONG"
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); bad = 0
    with Pool(4) as p:
        for k, lo, z, e, q, v in p.imap(row, C): print(f"{k:28}{lo:6} ({z} bytes) {'; '.join(e)} | Lean at {q}: {v}", flush=True); bad += v == "WRONG"
    sys.exit(bad > 0)
