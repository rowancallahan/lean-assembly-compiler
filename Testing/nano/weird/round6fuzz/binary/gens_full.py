#!/usr/bin/env python3
"""gens_full.py: re-derivations of round6.py's AXES generators (loop_accum, discard, branch, loopbound,
mixed_conv) that return FULL-PRECISION expected values (not mod 256), since the real machine-code harness reads
back a full 8-byte little-endian UInt64 word via fuzz4.py's `w8` MAIN template, not just one low byte.
Semantics are copied verbatim from Testing/nano/weird/round6fuzz/round6.py (same commit), only the final
"% 256" truncation in each expect_val is dropped (replaced with "% T64" so it's still a valid UInt64 wrap, a no-op
here since values are always < 2^64 on the non-stop branch).
"""
import sys, os
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, "../../../nat4"))
import fuzz4 as F  # CV, MAIN, PRE

T64 = 2 ** 64
GRID = sorted(set(list(range(0, 41)) + [50, 63, 64, 100, 127, 128, 150, 191, 200, 220, 230, 240, 250, 253, 254, 255]))

def rnd_big(r, lo=0, hi=T64 - 1):
    return r.randrange(lo, hi + 1)

def gen_loop_accum(r):
    op = r.choice(["+", "*"])
    if op == "+":
        ci = r.choice(GRID)
        inc = rnd_big(r, 1, 2 ** 40); start = max(0, T64 - (ci + 1) * inc + r.randrange(-2, 3))
    else:
        ci = r.randrange(1, 40)
        inc = rnd_big(r, 2, 2 ** 12); start = max(1, T64 // max(inc ** max(ci, 1), 1) + r.randrange(-2, 3))
    src = (F.CV + f"def step (acc : Nat) : Nat := acc {op} {inc}\n"
           "def loopAcc : Nat -> Nat -> Nat\n  | 0, acc => acc\n  | j + 1, acc => loopAcc j (step acc)\n"
           f"def g (cnt : UInt64) : Nat := loopAcc (toN cnt) {start}\n" + F.MAIN % "ofN (g (rd x 0))")
    def model_seq(cnt):
        v = start
        for _ in range(cnt):
            v = v + inc if op == "+" else v * inc
            if v >= T64: return None
        return v
    def expect_big_at(cnt): return model_seq(cnt) is None
    def expect_val(cnt):
        v = model_seq(cnt); return None if v is None else v % T64
    return (f"loop_accum[op={op},start={start},inc={inc}]", src, expect_big_at, expect_val)

def gen_discard(r):
    a = rnd_big(r, 1); b = rnd_big(r, 1)
    az = f"({a} + (toN u) % 1)"
    kind = r.choice(["let_ignored_add", "let_ignored_mul", "tuple_dropped", "match_dropped"])
    if kind == "let_ignored_add":
        body = f"def g (u : UInt64) : UInt64 := let _big : Nat := {az} + {b}; u + 1\n"; stops = (a + b) >= T64
    elif kind == "let_ignored_mul":
        body = f"def g (u : UInt64) : UInt64 := let _big : Nat := {az} * {b}; u + 1\n"; stops = (a * b) >= T64
    elif kind == "tuple_dropped":
        body = f"def g (u : UInt64) : UInt64 := let big : Nat := {az} + {b}; let (p, _q) := (u, big); p + 1\n"; stops = (a + b) >= T64
    else:
        body = f"def g (u : UInt64) : UInt64 := let big : Nat := {az} * {b}; match big with | 797030 => 0 | _ => u + 1\n"; stops = (a * b) >= T64
    src = F.CV + body + F.MAIN % "g (rd x 0)"
    def expect_big_at(_u): return stops
    def expect_val(u): return None if stops else (u + 1) % T64
    return (f"discard[{kind},a={a},b={b}]", src, expect_big_at, expect_val)

def gen_branch(r):
    thresh = r.choice(GRID); a = rnd_big(r, 1); b = rnd_big(r, 1); use_match = r.random() < 0.5
    az = f"({a} + (toN c) % 1)"
    if use_match:
        body = f"def g (c : UInt64) : Nat :=\n  match c with\n  | {thresh} => {az} + {b}\n  | _ => 5\n"
    else:
        body = f"def g (c : UInt64) : Nat := if c == {thresh} then ({az} + {b}) else 5\n"
    src = F.CV + body + F.MAIN % "ofN (g (rd x 0))"
    bigsum = (a + b) >= T64
    def expect_big_at(c): return bigsum and c == thresh
    def expect_val(c): return None if (c == thresh and bigsum) else ((a + b) % T64 if c == thresh else 5)
    return (f"branch[match={use_match},thresh={thresh},a={a},b={b}]", src, expect_big_at, expect_val)

def gen_loopbound(r):
    op = r.choice(["+", "*"]); k = r.choice(GRID)
    if op == "+":
        b = rnd_big(r, 0, 2 ** 32); a = T64 - k - b + r.randrange(-2, 3)
    else:
        b = rnd_big(r, 1, 2 ** 20); a = T64 - k * b + r.randrange(-2 * max(b, 1), 2 * max(b, 1) + 1)
    a = a % T64
    body = ("def tot : Nat -> Nat -> Nat\n  | 0, s => s\n  | j + 1, s => tot j (s + 1)\n"
            f"def g (u : UInt64) : Nat :=\n  let bound : Nat := {a} + (toN u) {op} {b}\n  tot (bound % 50) 0\n")
    src = F.CV + body + F.MAIN % "ofN (g (rd x 0))"
    def boundval(u): return a + (u * b if op == "*" else u + b)
    def expect_big_at(u): return boundval(u) >= T64
    def expect_val(u):
        bv = boundval(u)
        return None if bv >= T64 else (bv % 50) % T64
    return (f"loopbound[op={op},a={a},b={b}]", src, expect_big_at, expect_val)

def gen_mixed_conv(r):
    op = r.choice(["+", "*"])
    if r.random() < 0.5:
        k = r.choice(GRID)
        if op == "+":
            small = r.randrange(0, 5); near = T64 - k - small + r.randrange(-2, 3)
        else:
            small = r.randrange(1, 4); near = (T64 // max(k + small, 1)) + r.randrange(-2, 3)
        near = max(near, 0)
    else:
        near = r.choice([0, 1, 2, 2 ** 32 - 1, 2 ** 32, 2 ** 32 + 1, 2 ** 63 - 1, 2 ** 63, 2 ** 63 + 1])
        small = r.randrange(0, 4) if op == "*" else r.randrange(0, 300)
    body = f"def g (u : UInt64) : Nat := {near} {op} (toN u + {small})\n"
    src = F.CV + body + F.MAIN % "ofN (g (rd x 0))"
    def expect_big_at(u):
        v = u + small
        return (near + v if op == "+" else near * v) >= T64
    def expect_val(u):
        v = u + small; r2 = near + v if op == "+" else near * v
        return None if r2 >= T64 else r2 % T64
    return (f"mixed_conv[near={near},op={op},small={small}]", src, expect_big_at, expect_val)

AXES = {"loop_accum": gen_loop_accum, "discard": gen_discard, "branch": gen_branch,
        "loopbound": gen_loopbound, "mixed_conv": gen_mixed_conv}
