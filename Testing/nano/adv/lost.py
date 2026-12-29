#!/usr/bin/env python3
"""lost.py OLD.x86 NEW.x86 [EVERY] : programs that the compiler OLD accepts and NEW refuses (and the number of the reverse), over all generators of lexgen.py (every EVERY-th), pool.json and gate.pack.  Lean says for each lost one if it is right; prints 400 characters of up to SHOW per generator.  What NEW accepts and OLD does not, or compiles to other code, goes through judge.py: if every generator was judged in full on OLD, this judges NEW in full.  NEW must be cur.x86.  MAX=n: at most n of these per generator, drawn at random (when all code differs).  After prep.sh, pool.py, gatepool.py."""
import collections, json, os, random, sys
from multiprocessing import Pool
import lexgen
from cmall import many, pack, texts
from judge import W, batch, judge
OLD, NEW = [os.path.abspath(x) for x in sys.argv[1:3]]; E = int((sys.argv[3:] + ["1"])[0]); MAX = int(os.environ.get("MAX", 10 ** 9)); SHOW = int(os.environ.get("SHOW", 5))
def one(a):
    k, T = a; f = f"{W}/l{os.getpid()}.pack"; pack(f, T); o = many(OLD, f); n = many(NEW, f); assert len(o) == len(n) == len(T); return [t for t, x, y in zip(T, o, n) if x > 1 and y <= 1], [t for t, x, y in zip(T, o, n) if y > 1 and x != y], sum(x > 1 for x in o), sum(x <= 1 and y > 1 for x, y in zip(o, n))
def run(what, T):
    with Pool(4) as p:
        R = p.map(one, [(k, T[k:k + 500]) for k in range(0, len(T), 500)], chunksize=1); L = [t for r in R for t in r[0]]; V = [x for l in p.imap(batch, [(f"lost{k}", L[k:k + 100]) for k in range(0, len(L), 100)]) for x in l]
    right = [t for t, v in zip(L, V) if v is not None]; print(f"{what}: {len(T)} programs, old accepts {sum(r[2] for r in R)}, lost {len(L)} (right in Lean {len(right)}), gained {sum(r[3] for r in R)}", flush=True)
    for t in right[:SHOW]: print("  LOST", repr(t[-400:]), flush=True)
    N = [t for r in R for t in r[1]]; all_ = len(N); random.Random(1).shuffle(N); N = N[:MAX]; what += f" ({len(N)} of {all_})" if all_ > MAX else ""; return right, judge(f"{what}: gained or other code", N) if N else 0
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); wrong = 0; A = {"pool": json.load(open("pool.json")), "gate": texts("gate.pack")}
    for g, f in [(g, (lambda T=T: T[::E])) for g, T in A.items()] + [(g, (lambda g=g: list(getattr(lexgen, g)(*((100000 // E, 1) if g in lexgen.RAND else ())))[::1 if g in lexgen.RAND else E])) for g in lexgen.PARTS if g != "words"]: right, bad = run(g, f()); json.dump(right, open(f"{W}/lost_{g}.json", "w")); wrong += bad
    print("wrong:", wrong)
