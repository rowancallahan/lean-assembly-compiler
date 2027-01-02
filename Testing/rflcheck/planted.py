#!/usr/bin/env python3
"""planted.py OUTDIR: wrong readings must not be accepted.  nano reads the text BASE; Lean's defs are BASE with one change.
Every case must end in a failed theorem (not in a passing check, and not before the theorems are written)."""
import os, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
BASE = """def sub (a b : UInt64) : UInt64 := a - b
def scale (a b : UInt64) : UInt64 := a + b * 3
def pick (a b : UInt64) : UInt64 := if a < b then sub b a else sub a b
def byte (a : UInt8) : UInt8 := a + 200
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, h => h
  | n + 1, x, i, h => go n x (i + 1) (scale (pick h (rd x i)) (byte (rd x i).toUInt8).toUInt64)
def cnt : Nat → UInt64 → UInt64
  | 0, h => h
  | n + 1, h => if h == 100 then h else cnt n (h + 1)
def far (a : UInt64) : UInt64 := cnt 1099511627776 a
def m (x : List UInt8) : List UInt8 := put [] (go (len' x) x 0 (far 7))
"""
CASES = [  # name, the part of BASE, what Lean's side has in its place
    ("precedence", "a + b * 3", "(a + b) * 3"),
    ("swapped_operands", ":= a - b", ":= b - a"),
    ("swapped_arguments", "then sub b a", "then sub a b"),
    ("comparison", "if a < b", "if a ≤ b - 1"),
    ("byte_wraps", "(byte (rd x i).toUInt8).toUInt64", "((rd x i).toUInt8.toUInt64 + 200)"),
    ("step_off_by_one", "go n x (i + 1)", "go n x (i + 2)"),
    ("zero_clause", "| 0, x, i, h => h", "| 0, x, i, h => h + 1"),
    ("loop_count", "go (len' x) x 0 (far 7)", "go (len' x + 1) x 0 (far 7)"),
    ("big_count_differs", "cnt 1099511627776 a", "cnt 1099511627775 a"),
    ("big_count_body_differs", "cnt 1099511627776 a", "cnt 1099511627776 (a + 1)"),
]

def run(out, name, lean_text):
    d = os.path.join(out, name)
    os.makedirs(d, exist_ok=True)
    open(d + "/base.nano", "w").write(BASE)
    open(d + "/lean.lean", "w").write(lean_text)
    p = subprocess.run([here + "/rflcheck.py", "--lean", d + "/lean.lean", d, d + "/base.nano"], capture_output=True, text=True)
    return [l for l in p.stdout.splitlines() if l.startswith(("RESULT", "  "))]

out = os.path.abspath(sys.argv[1])
res = run(out, "unchanged", BASE)
print("unchanged", res[-1])
assert res[-1].startswith(("RESULT rfl", "RESULT unfold")), res
for name, a, b in CASES:
    assert BASE.count(a) == 1, name
    res = run(out, name, BASE.replace(a, b))
    bad = [l.split()[0] for l in res[:-1] if l.split()[2] == "failed"]
    print(name, res[-1], "failed defs:", *bad)
    assert res[-1].startswith("RESULT failed") and bad, res
print("planted: all", len(CASES), "refused")
