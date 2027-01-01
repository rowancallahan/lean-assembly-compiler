"""gatepool.py DIR... : after pool.py.  The texts that the gate's other steps ask nano about: kw_probe.py's, and every file with a `def m` in the folders DIR (W/stages/dump, W/structnative, ... of a run of main_checks.sh).
Writes gate.pack (the texts that nano refuses), gate.json: per text where it is from and what Lean says (null: refuses, too; else its values).  cm.py asks these when the pool of the attacks notices nothing."""
import collections, json, os, random, re, struct, sys
from judge import H, W, J, Pool, batch, comp
os.makedirs(W, exist_ok=True); s = open(H + "/../v2self/fuzz/kw_probe.py").read(); k = {"__file__": H + "/../v2self/fuzz/kw_probe.py", "INP": b""}
s = s[s.index("M = lambda"):s.index("TARGETS = [")]; sys.path.insert(0, H + "/../../scripts"); from kwres_gen import WORDS; k["WORDS"] = WORDS; exec(s, k); M = k["M"]
T = {t.replace("W", w) + M(c.replace("W", w)): "kw_probe" for w in k["REJ"] for _, t, c in k["POS"]}; T.update({t + M(c): "kw_probe" for _, t, c in k["EXTRA_REJ"]})
for d in sys.argv[1:]:
    n = len(T)
    for r, _, l in os.walk(d):
        for f in l:
            if f.endswith((".bin", ".out", ".in", ".o", ".c", ".log", ".py")) or os.path.getsize(f"{r}/{f}") > 4000: continue
            try: t = open(f"{r}/{f}").read()
            except UnicodeDecodeError: continue
            if re.search(r"\bdef\s+m\b", t) and "import" not in t and "#eval" not in t and "namespace N0\n" not in t: T.setdefault(t, os.path.basename(d.rstrip("/")))
    assert len(T) > n, d
if __name__ == "__main__":
    P = list(T); random.Random(1).shuffle(P); S = [t for t in P if T[t] == "dump"] + [t for t in P if T[t] != "dump"][:3000]   # and 2000 or so that nano accepts
    with Pool(J) as p: S = [t for t, c in zip(S, p.map(comp, S, chunksize=50)) if c]
    open("gate_right.pack", "wb").write(b"".join(struct.pack("<I", len(t.encode())) + t.encode() for t in S)); print(len(S), "accepted ones"); assert "RIGHT" not in os.environ
    with Pool(J) as p: P = [t for t, c in zip(P, p.map(comp, P, chunksize=50)) if not c]; L = [x for l in p.imap(batch, [(k, P[k:k + 150]) for k in range(0, len(P), 150)]) for x in l]
    I = [i for i, l in enumerate(L) if l != "slow"]; open("gate.pack", "wb").write(b"".join(struct.pack("<I", len(P[i].encode())) + P[i].encode() for i in I)); json.dump([(T[P[i]], L[i]) for i in I], open("gate.json", "w"))
    print(len(T), "texts, refused by nano", len(P), "; Lean refuses", sum(L[i] is None for i in I), collections.Counter(T[P[i]] for i in I))
