import re, json, random, sys, subprocess
src = open("adv.py").read(); src = src[:src.index("def nano(b, src)")].replace("seed, secs = int(sys.argv[1]), float(sys.argv[2]); BINS = sys.argv[3:]", "seed, secs = 777, 0; BINS = []"); exec(src)
import hashlib
acc = lambda t: (lambda r: r.stdout if r.returncode == 0 else b"")(subprocess.run(["./shim", "cur.x86"], input=t.encode(), capture_output=True))
P = list(dict.fromkeys([s for s in SEEDS if len(s) < 4000])); n0 = len(P); q = set(P)
while len(P) < n0 + 2600:
    s = mutate(R.choice(SEEDS))
    if s not in q and len(s) < 4000 and "\0" not in s: q.add(s); P.append(s)
R.shuffle(P); G = [acc(s) for s in P]; json.dump(P, open("pool.json", "w")); json.dump([hashlib.md5(g).digest()[:6].hex() if g else "" for g in G], open("good.json", "w")); print(n0, len(P), sum(map(bool, G)))
