#!/usr/bin/env python3
"""sample.py N SEED : N random ones of the trials of cmall_after.tsv that a program of ours meets (reach_before.tsv, not only cover.json) and nobody notices: number, line, def, test, forced value, first program that meets it."""
import json, random, sys
rd = lambda f: [l.rstrip("\n").split("\t") for l in open(f)]
B, A, C, R = rd("cmall_before.tsv"), rd("cmall_after.tsv"), json.load(open("cover.json")), iter(rd("reach_before.tsv")); M = []
for i, (b, a) in enumerate(zip(B, A)):
    assert b[:4] == a[:4]
    if b[4] in ("UNNOTICED", "more") or b[4][:5] == "gate:" and b[4] != "gate:right":
        r = next(R); assert r[2:4] == b[2:4], (r, b)
        if a[4] in ("UNNOTICED", "more") and r[4] != "never": M.append((i, *a[:4], r[4], a[4]))
assert next(R, None) is None and len(M) == 822, len(M); n, seed = map(int, sys.argv[1:3])
for m in sorted(random.Random(seed).sample(M, n)): print(*m, sep="\t")
