"""newpool.py : the programs of lexgen.py that nano refuses, as gate.pack: new.pack, new.json (name, what Lean says), COVER=FILE.json: with the texts of cover.py; and those that nano and Lean accept: new_right.pack.  For cmall.py (NEW=1)."""
import json, os, random, struct, sys
sys.argv = ["x"]; import lexgen as X
from judge import W, J, Pool, batch, comp
N = {"known": 9999, "wordsym": 9999, "near": 9000, "trivia": 9000, "own": 6000, "symbols": 3000, "numbers": 3000, "spaces": 2000, "root": 5000, "clash": 6000, "cut": 6000, "splice": 6000, "ops": 4000, "deep": 1500, "arms": 6000, "types": 4000, "auto": 2500, "notword": 0}; R = random.Random(1); P = {}; A = {}
os.makedirs(W, exist_ok=True)
with Pool(J) as p:
    for f, n in N.items():
        L = list(X.splice(3 * n, 77) if f == "splice" else getattr(X, f)()); R.shuffle(L); L = L[:max(3 * n, 2500)]; ok = p.map(comp, L, chunksize=50); [A.setdefault(t, f) for t in [t for t, c in zip(L, ok) if c][:2500]]; L = [t for t, c in zip(L, ok) if not c][:n]; print(f, len(L), flush=True); [P.setdefault(t, f) for t in L]
    if "COVER" in os.environ:   # the texts of cover.py: the first one for each check that no program reached before
        L = list({t for _, t in json.load(open(os.environ["COVER"])).values()}); ok = p.map(comp, L, chunksize=1); print("cover", len(L), sum(map(bool, ok)), "accepted"); [(A if c else P).__setitem__(t, "cover") for t, c in zip(L, ok)]
    def lean(T): return [x for l in p.imap(batch, [(k, T[k:k + 150]) for k in range(0, len(T), 150)]) for x in l]
    T = list(P); R.shuffle(T); L = lean(T); B = list(A); B = [t for t, l in zip(B, lean(B)) if l not in (None, "slow")]
I = [i for i, l in enumerate(L) if l != "slow"]; open("new.pack", "wb").write(b"".join(struct.pack("<I", len(T[i].encode())) + T[i].encode() for i in I)); json.dump([(P[T[i]], L[i]) for i in I], open("new.json", "w"))
print(len(I), "texts, Lean refuses", sum(L[i] is None for i in I))
assert len(B) > 3000, len(B); open("new_right.pack", "wb").write(b"".join(struct.pack("<I", len(t.encode())) + t.encode() for t in B)); print(len(B), "right programs", __import__("collections").Counter(A[t] for t in B))
