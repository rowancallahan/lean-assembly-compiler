#!/usr/bin/env python3
"""prims.py: per-primitive + hand-written edge cases. nano (B2/nanorun + real qemu-riscv64) vs Lean #eval of the Prelude.
Operands come from the input bytes at run time (16 bytes = a, b little-endian). UNPROVEN glue."""
import sys, os, itertools, collections, json
from multiprocessing import Pool
import fuzz
from nano import *
W8 = """def w (x : List UInt8) (i : UInt64) : UInt64 := rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24) ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => g n x (v >>> 8) (put o v)
"""
def prog(expr): return W8 + f"def m (x : List UInt8) : List UInt8 := g 8 x ({expr}) []\n"
V = [0, 1, 2, 3, 255, 256, 2**32-1, 2**32, 2**63-1, 2**63, 2**63+1, 2**64-2, 2**64-1, 0x0123456789abcdef]
def inp(a, b): return list(a.to_bytes(8, "little") + b.to_bytes(8, "little"))
A, B = "w x 0", "w x 8"
CASES = collections.OrderedDict()   # primitive -> [(src, [inputs])]
pairs = [inp(a, b) for a in V for b in V]
for op in ["+", "-", "*", "&&&", "|||", "^^^", "/", "%"]:
    CASES[f"UInt64 {op}"] = [(prog(f"{A} {op} {B}"), pairs)]
for sh in ["<<<", ">>>"]:
    CASES[f"UInt64 {sh} k"] = [(prog(f"{A} {sh} {k}"), [inp(a, 0) for a in V]) for k in [0, 1, 7, 8, 31, 32, 63, 64, 65, 127, 128]]
    CASES[f"UInt64 {sh} (var)"] = [(prog(f"{A} {sh} {B}"), pairs)]
for op in ["<", "=="]:
    CASES[f"UInt64 {op} (ite)"] = [(prog(f"if {A} {op} {B} then 1 else 2"), pairs)]
CASES["UInt64 > <= >= != (rejected expected)"] = [(prog(f"if {A} {op} {B} then 1 else 2"), pairs[:20]) for op in [">", "<=", ">=", "!="]]
CASES["ite nested + let + pair"] = [(prog(f"let (p, q) := (if {A} < {B} then ({A}, {B}) else ({B}, {A})); p - q"), pairs),
    (prog(f"let (p, q) := ({A}, {B}); let (r, s) := (q, p); r - s"), pairs)]
CASES["Nat literal cmp (decLt/decEq Nat)"] = [(f"def m (x : List UInt8) : List UInt8 := put [] (if {a} {op} {b} then 1 else 2)\n", [[]])
    for op in ["<", "=="] for a in [0, 1, 2**63, 2**64-1] for b in [0, 1, 2**63, 2**64-1]]
CASES["Nat fuel / len'"] = [("def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => f n x (i + 1) (put o i)\ndef m (x : List UInt8) : List UInt8 := f " + fu + " x 0 []\n", [[], [1], [1,2,3], list(range(200))]) for fu in ["(len' x)", "0", "1", "5", "300"]]
CASES["rd / len / put"] = [(f"def m (x : List UInt8) : List UInt8 := put (put (put [] (rd x {i})) (len x)) ({v})\n", [[], [7], [1,2,3], [255]*5, list(range(20))])
    for i in [0, 1, 4, 255, 2**32, 2**63, 2**64-1] for v in [0, 255, 256, 257, 2**63, 2**64-1]]
CASES["put []/empty list"] = [("def m (x : List UInt8) : List UInt8 := []\n", [[], [1]]), ("def m (x : List UInt8) : List UInt8 := put [] (len x)\n", [[], [1, 2]])]
BU = "def m (x : List UInt8) : List UInt8 := put (put (put [] (bget b1 I)) (bsize b1)) (bget b1 J)\n"
for nm, bexp in [("bnew", "bnew"), ("bpush", "(bpush (bpush bnew 5) 2**64)"), ("bset", "(bset (bpush (bpush bnew 5) 6) 1 99)")]:
    pass
bl = {"bnew": "bnew", "bpush": "(bpush (bpush bnew 5) 18446744073709551615)", "bset in range": "(bset (bpush (bpush bnew 5) 6) 1 99)",
      "bset out of range": "(bset (bpush (bpush bnew 5) 6) 2 99)", "bset huge idx": "(bset (bpush bnew 5) 18446744073709551615 99)"}
for nm, be in bl.items():
    CASES[nm] = [(f"def m (x : List UInt8) : List UInt8 := let b := {be}; put (put (put [] (bget b {i})) (bsize b)) (bget b {j})\n", [[]]) for i in [0, 1, 2, 18446744073709551615] for j in [0, 1]]
CASES["deep loop (fuel 2000, i-accumulating)"] = [("def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => f n (a * 6364136223846793005 + 1442695040888963407)\ndef m (x : List UInt8) : List UInt8 := put [] (f 2000 (rd x 0))\n", [[1], [0]])]
CASES["max-ish input (65536 bytes) sum"] = [("def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  | 0, x, i, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\ndef m (x : List UInt8) : List UInt8 := put (put [] (f (len' x) x 0 0)) (len x >>> 8)\n", [[(i * 7 + 3) & 255 for i in range(65536)], [255] * 4096])]
def main():
    items, names = [], {}
    pid = 0
    for prim, lst in CASES.items():
        for src, ins in lst:
            items.append((pid, src, [bytes(i) for i in ins])); names[pid] = prim; pid += 1
    with Pool(4) as p: nr = {a: (b, c) for a, b, c in p.imap_unordered(fuzz.nano_one, items)}
    acc = [it for it in items if nr[it[0]][0] == "ACC"]
    ch = [acc[i:i+15] for i in range(0, len(acc), 15)]
    with Pool(4) as p: los = p.map(fuzz.lean_batch, ch)
    R = collections.defaultdict(collections.Counter); bad = []
    for it in items:
        if nr[it[0]][0] != "ACC": R[names[it[0]]]["nano-rejects(program)"] += 1
    for c, (lo, txt, _) in zip(ch, los):
        for pid, src, ins in c:
            for k, inp_ in enumerate(ins):
                n = nr[pid][1][k]; l = lo.get((pid, k)); P = names[pid]
                if l is None or l == "none": R[P]["lean-rejects"] += 1; continue
                if len(n) > 2: R[P]["QEMU-DIFF"] += 1; bad.append((P, src, inp_, n, l)); continue
                st, h = n
                if st in (-1, -2): R[P][f"nano-status{st}"] += 1; continue
                if st == 1: h = ""
                if "ok:" + h == l: R[P]["pass"] += 1
                else: R[P]["MISMATCH"] += 1; bad.append((P, src, inp_, n, l))
    for P, c in R.items(): print(f"{P:45}", dict(c))
    json.dump(bad, open("/tmp/claude-0/work/prims_bad.json", "w"), default=lambda o: o.hex() if isinstance(o, bytes) else str(o))
    print("BAD", len(bad))
    for b in bad[:6]: print(json.dumps(b, default=str)[:900])
if __name__ == "__main__": main()
