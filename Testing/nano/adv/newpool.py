"""newpool.py : the programs of lexgen.py that nano refuses, as gate.pack: new.pack, new.json (name, what Lean says).  For cmall.py (NEW=1)."""
import json, os, random, struct, sys
sys.argv = ["x"]; import lexgen as X
from judge import W, J, Pool, batch, comp
N = {"known": 9999, "wordsym": 9999, "near": 9000, "trivia": 9000, "own": 6000, "symbols": 3000, "numbers": 3000, "spaces": 2000}; R = random.Random(1); P = {}
os.makedirs(W, exist_ok=True)
with Pool(J) as p:
    for f, n in N.items():
        L = list(getattr(X, f)()); R.shuffle(L); L = L[:3 * n]; ok = p.map(comp, L, chunksize=50); L = [t for t, c in zip(L, ok) if not c][:n]; print(f, len(L), flush=True); [P.setdefault(t, f) for t in L]
    T = list(P); R.shuffle(T); L = [x for l in p.imap(batch, [(k, T[k:k + 150]) for k in range(0, len(T), 150)]) for x in l]
I = [i for i, l in enumerate(L) if l != "slow"]; open("new.pack", "wb").write(b"".join(struct.pack("<I", len(T[i].encode())) + T[i].encode() for i in I)); json.dump([(P[T[i]], L[i]) for i in I], open("new.json", "w"))
print(len(I), "texts, Lean refuses", sum(L[i] is None for i in I))
