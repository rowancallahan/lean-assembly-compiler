#!/usr/bin/env python3
"""feat_hand.py DIR FILE... : hand-written probes for the round-1 features (feat_hand/*.txt: bodies of
`def g (a b c : UInt64) : UInt64 :=`, separated by `====` lines; helpers `h a = a * 3 + 1`, `k a b = a - b`).  Each
is wrapped like feat_fuzz.py's programs and gets its verdict (nano on every target in DIR vs Lean, 11 inputs).
PRELUDE env: the prelude to inline.  Prints one line per probe; exit 1 if any is STRICT / VALUE / TARGETS.  UNPROVEN test glue."""
import os, random, sys
D, FILES = sys.argv[1], sys.argv[2:]
sys.argv = ["feat_hand", D, "777", "1"]; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import feat_fuzz as F
ins = F.inputs(random.Random(3)) + [[b for v in ws for b in v.to_bytes(8, "little")] for ws in [(1, 2, 3), (5, 5, 64), (2**64 - 1, 1, 63), (7, 2**63, 65), (0, 1, 200)]]
H = "def h (a : UInt64) : UInt64 := a * 3 + 1\n\ndef k (a b : UInt64) : UInt64 := a - b\n\n"
bad = n = 0
for fn in FILES:
    for body in open(fn).read().split("\n====\n"):
        if not body.strip(): continue
        src = (F.RD + "\n" + H + "def g (a b c : UInt64) : UInt64 :=\n" + body.rstrip("\n") + "\n\n" + F.WR("[]")
               + "\ndef m (x : List UInt8) : List UInt8 := w x (g (r x 0) (r x 8) (r x 16))\n")
        nr = F.nano(("hp", src, ins)); l = F.lean_one(("hp", src, "m", ins)); v = F.verdict(nr, l); n += 1
        acc = "ACC" if any(x is not None for x in nr.values()) else "rej"
        bad += isinstance(v, tuple) and v[0] != "RESOURCE"
        print(f"{'!!! ' + str(v) if isinstance(v, tuple) else 'ok  '} nano={acc} lean={'ok ' if l is not None else 'REJ'} :: {body.strip()[:110]!r}", flush=True)
print(f"feat_hand: {n} probes, {bad} findings")
sys.exit(1 if bad else 0)
