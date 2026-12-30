#!/usr/bin/env python3
"""fixed.py [add FILE.json] : the fixed set, fixed.json: per program where it is from, the text, what Lean says (null: refuses; else its values), and `nano` false where nano refuses a program that Lean takes.
Most of them are witnesses: with one comparison of the compiler broken they came out wrong, and no other test saw it (sixty.tsv, witness.py); the first word is the number of the trial.  Fails on any other verdict or value.  About a second.  After prep.sh.
`add`: puts the [number, text] of FILE.json in, after asking Lean."""
import json, sys
from multiprocessing import Pool
from judge import H, W, alone, nano
import os
F = H + "/fixed.json"
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); S = json.load(open(F)) if os.path.exists(F) else []
    if sys.argv[1:2] == ["add"]:
        have = {s[1] for s in S}
        for n, t in json.load(open(sys.argv[2])):
            if t in have: continue
            v = alone(t)[0]; assert v != "slow", t; g = nano(t); assert g is None or g == v, ("WRONG", t, g, v); S.append([str(n), t, v, g is not None]); have.add(t)
        open(F, "w").write("[\n" + ",\n".join(json.dumps(s, ensure_ascii=False) for s in S) + "\n]\n"); print(len(S), "programs"); sys.exit()
    with Pool(4) as p: N = p.map(nano, [s[1] for s in S])
    B = [(s, n) for s, n in zip(S, N) if n != (s[2] if s[3] else None)]
    for s, n in B: print("DIFFERENT", s[0], repr(s[1]), "nano", n, "expected", s[2] if s[3] else "a refusal")
    print(f"fixed: {len(S)} programs, {sum(s[3] for s in S)} accepted, {len(B)} different"); assert S and not B
