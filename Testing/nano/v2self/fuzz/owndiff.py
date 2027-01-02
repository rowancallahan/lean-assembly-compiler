#!/usr/bin/env python3
"""ownership-stage differential: random typed S programs with Buf variables (pargen.py ... own) → B1 `parse` (Par1) →
verdict of C.o41 (B1 `own`) vs the Python model own_ref.py; the fixed aliasing cases vs their expected verdicts.
An accepted program comes back with its frees: taken out by `erase` here (written from the form of the frees, not from the stage's own eraser), it must be the input again.
usage: owndiff.py B1 DIR N SEED   (exit 1 on a fixed-case failure; model disagreements are listed, the model is a reference, not the spec)"""
import subprocess, sys, struct, os, collections
B1, D, N, SEED = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, ".."))
import own_ref
M = int(subprocess.run(["python3", f"{here}/pargen.py", D, str(N), SEED, "own"], check=True, capture_output=True, text=True).stdout.split()[-1])
exp = dict((int(a), b) for a, b in (l.split() for l in open(f"{D}/own_expect.txt")))
own_ref.PA[10] = 1   # free: only in the output of the stage
def erase(d, old):
    """the def d without what the stage put in: `let z := free q; b` is b, and a new name (slots from old['ns'] on) used once is its value; returns it and the number of frees"""
    base, val, frees = old['ns'], {}, 0
    def go(n):
        nonlocal frees
        t = n[0]
        if t == 'c': return n
        if t == 'l':
            if n[1] < base: return n
            assert n[1:] in val, f"new name {n[1:]} out of place or used twice"
            return val.pop(n[1:])
        if t == 'L' and n[1] >= base:
            if n[3][:2] == ('P', 10): assert n[2] == 1 and n[3][2][0][0] == 'l' and n[3][2][0][2] == 1; frees += 1; return go(n[4])
            e = go(n[3]); assert n[1:3] not in val; val[n[1:3]] = e[1][0] if e[0] == 'p' and len(e[1]) == 1 else e   # the stage writes a pair of one around the value
            b = go(n[4]); assert n[1:3] not in val, f"new name {n[1:3]} never used"
            return b
        assert t != 'P' or n[1] != 10, "a free outside a let"
        return tuple([go(c) for c in k] if isinstance(k, list) else go(k) if isinstance(k, tuple) else k for k in n)
    b = go(d['body']); assert not val and d['ns'] >= base
    return dict(d, ns=base, body=b), frees
def selfcall(n, k): return isinstance(n, (tuple, list)) and (isinstance(n, tuple) and n[0] == 'C' and n[1] >= k or any(selfcall(c, k) for c in n))
words = lambda b: list(struct.unpack('<%dQ' % (len(b) // 8), b))
cnt = collections.Counter(); bad = []; fixed_bad = []
for i in range(M):
    src = open(f"{D}/p{i}.txt", "rb").read()
    ast = words(subprocess.run([B1, "parse"], input=src, capture_output=True, check=True).stdout)
    if not ast: cnt["parse-reject"] += 1; continue
    o = words(subprocess.run([B1, "own"], input=src, capture_output=True, check=True).stdout)
    if o:
        a, b = own_ref.decode(ast), own_ref.decode(o); assert len(a) == len(b), f"p{i}: {len(a)} defs in, {len(b)} out"
        for x, y in zip(a, b):
            e, k = erase(y, x); assert e == x, f"p{i} def {x['id']}: the output without its frees is not the input"; cnt["frees"] += k
    ds = own_ref.decode(ast); v = "ACCEPT" if o else "REJECT"
    if any(selfcall(d['body'], k) for k, d in enumerate(ds)): cnt[(v, "not compared: the model has no self-call outside the tail position")] += 1
    else:
        ref = own_ref.check(ds) == "ACCEPT"; cnt[(v, "model " + ("ACCEPT" if ref else "REJECT"))] += 1
        if ref != bool(o): bad.append((i, v))
    if i in exp and exp[i] != v: fixed_bad.append((i, v, "expected", exp[i]))
for k, c in sorted(cnt.items(), key=str): print(k, c)
assert cnt["frees"] > 0, "no program got a free: erase was not tested"
print("o41 vs model disagreements:", bad[:20])
print("fixed cases:", len(exp), "failures:", fixed_bad)
sys.exit(1 if fixed_bad else 0)
