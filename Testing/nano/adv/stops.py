#!/usr/bin/env python3
"""stops.py : the 92 programs of stops.json that ran out of memory with the first compiler that frees lists (955b9be9): each must run through now, on the five inputs and one of 200 bytes, with Lean's values on the five.  After prep.sh."""
import json, os, sys
from multiprocessing import Pool
import frees as F
from judge import H, INS, W, batch
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); D = json.load(open(H + "/stops.json")); P = [t for _, t in D["programs"]]; F.INS = INS + [str(D["input"])]; assert len(P) == 92
    with Pool(int(os.environ.get("J", 4))) as p: N = p.map(F.one, P, chunksize=4); L = [x for l in p.imap(batch, [(k, P[k:k + 25]) for k in range(0, len(P), 25)]) for x in l]
    no = [i for i, n in enumerate(N) if not n]; stop = [i for i, n in enumerate(N) if n and any(isinstance(x, str) for x in n)]; bad = [i for i, (n, l) in enumerate(zip(N, L)) if n and l != "slow" and (l is None or any(x != y for x, y in zip(n, l) if not isinstance(x, str)))]
    print(f"stops: {len(P)} programs, refused {len(no)}, still out of memory {len(stop)}, wrong {len(bad)}, no answer from Lean {L.count('slow')}")
    for i in (bad + stop + no)[:5]: print(D["programs"][i][0], N[i] and N[i][:2], P[i][-700:])
    sys.exit(bool(no or stop or bad))
