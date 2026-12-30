#!/usr/bin/env python3
"""lostval.py OLD.x86 NEW.x86 [EVERY] : as lost.py, for two compilers whose machine code differs everywhere: over the complete sets, which programs only one of them accepts (Lean judges those), and for all that both accept the VALUES of the two codes on the five inputs of judge.py and on 300 bytes (a run of the old code over 10 s is counted, not compared).
Each pair (code of OLD, code of NEW) is run once: many programs differ only in blanks or names and give the same two codes.  So it takes under an hour.  An OLD run that stops (status below 0) is counted, not compared.  OLD must have been judged by Lean before.  SETS=forms: the newer forms (optforms, listforms, textforms, bothforms, small, holes) in place of the complete sets.  After prep.sh."""
import hashlib, json, os, random, re, subprocess, sys, time
from multiprocessing import Pool
import lexgen
from cmall import many, pack, texts
from judge import H, INS, W, batch, judge
OLD, NEW = [os.path.abspath(x) for x in sys.argv[1:3]] if __name__ == "__main__" else ("", ""); E = int((sys.argv[3:] + ["1"])[0]) if __name__ == "__main__" else 1; INP = [bytes(json.loads(i)) for i in INS] + [bytes(random.Random(5).randrange(256) for _ in range(300))]
def code(x, t): r = subprocess.run([H + "/shim", x], input=t.encode(), capture_output=True); assert r.returncode in (0, 1), r; return r.stdout
def ask(a):
    k, T = a; f = f"{W}/lv{os.getpid()}.pack"; pack(f, T); o = many(OLD, f); n = many(NEW, f); assert len(o) == len(n) == len(T)
    return [t for t, x, y in zip(T, o, n) if x > 1 and y <= 1], [t for t, x, y in zip(T, o, n) if x <= 1 and y > 1], [(x, y, t) for t, x, y in zip(T, o, n) if x > 1 and y > 1 and x != y], sum(x > 1 and x == y for x, y in zip(o, n))
def val(c, i, t):
    f = f"{W}/lw{os.getpid()}"; open(f + "c", "wb").write(c); open(f + "i", "wb").write(i); open(f + "o", "wb").close(); e = subprocess.run(["timeout", str(t), H + "/nanorun", f + "c", f + "i", f + "o", "1024"], capture_output=True, text=True)
    if e.returncode == 124: return "slow"
    a = re.search(r"a0 = (-?\d+)", e.stderr); assert a, e.stderr[-300:]; return "stop " + a[1] if int(a[1]) < 0 else hashlib.sha256(open(f + "o", "rb").read()).hexdigest()
def two(t):
    """inputs with another value; stops of OLD, stops of NEW, inputs on which OLD needs over 10 s (a def that calls itself twice per byte): NEW is not run there.  NEW may take 300 s where OLD took 10"""
    a, b = code(OLD, t), code(NEW, t); assert a and b; r = [(x := val(a, i, 10), "" if x == "slow" else val(b, i, 300)) for i in INP]; return [k for k, (x, y) in enumerate(r) if x != y and not x.startswith("s")], sum(x.startswith("stop") for x, _ in r), sum(y.startswith("stop") for _, y in r), sum(x == "slow" for x, _ in r)
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); bad = 0; seen = set(); S = [("pool", lambda: json.load(open("pool.json"))), ("gate", lambda: texts("gate.pack"))] + [(g, lambda g=g: list(getattr(lexgen, g)(*((100000, 1) if g in lexgen.RAND else ())))) for g in lexgen.PARTS if g != "words"]
    if os.environ.get("SETS") == "forms":   # the newer forms, against a compiler that Lean has judged on them
        import bothforms, holes, listforms, optforms, small, textforms
        S = [(f"{m.__name__} {p}", lambda m=m, p=p: list(getattr(m, p)())) for m, Q in ((optforms, "pct typed nil many"), (listforms, "pool names muts stray long rounds"), (textforms, "chars length place border names muts stray"), (bothforms, "pool base muts stray")) for p in Q.split()] + [(f"small {k}", lambda k=k: list(small.programs(k, 3))) for k in ("put", "prop", "bool", "word")] + [(f"holes {k}", lambda k=k: list(holes.holes(k))) for k in ("old", "lists", "texts")] + [(f"lexgen {p}", lambda p=p: list(getattr(lexgen, p)())) for p in ("stray", "every", "known", "pipes", "newbytes", "built", "names")]
    for g, f in S:
        T = f()[::E]; s = time.time()
        with Pool(int(os.environ.get("J", 4))) as p:
            R = p.map(ask, [(k, T[k:k + 500]) for k in range(0, len(T), 500)], chunksize=1); lost = [t for r in R for t in r[0]]; new = [t for r in R for t in r[1]]; D = {}
            for r in R:
                for x, y, t in r[2]:
                    if (x, y) not in seen: seen.add((x, y)); D[x, y] = t
            V = p.map(two, list(D.values()), chunksize=8); L = [x for l in p.imap(batch, [(f"lv{k}", lost[k:k + 100]) for k in range(0, len(lost), 100)]) for x in l]
        X = [t for t, v in zip(D.values(), V) if v[0]]; print(f"{g}: {len(T)} programs, both accept {sum(len(r[2]) + r[3] for r in R)}, lost {len(lost)} (right in Lean {sum(l is not None for l in L)}), gained {len(new)}; {len(D)} new pairs of codes run, other values {len(X)}, stops of the old {sum(v[1] for v in V)}, of the new {sum(v[2] for v in V)}, runs without an end {sum(v[3] for v in V)}; {time.time() - s:.0f} s", flush=True); bad += len(X) + sum(l is not None for l in L)
        for t in X[:4]: print("  OTHER VALUE", repr(t[-500:]), flush=True)
        for t, l in [(t, l) for t, l in zip(lost, L) if l is not None][:4]: print("  LOST", repr(t[-400:]), flush=True)
        if new: bad += judge(f"{g}: gained", new[:6000])
    print("lostval:", "WRONG" if bad else "OK", bad); sys.exit(bad > 0)
