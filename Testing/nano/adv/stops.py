#!/usr/bin/env python3
"""stops.py : the 85 programs of stops.json that ran out of memory with the first compiler that frees lists (955b9be9): each must run through now, on the five inputs and one of 200 bytes, with Lean's values on the five.  Then `forms`: a list made in each of 300 rounds whose last use is one read, in every form.  After prep.sh."""
import json, os, re, sys
from multiprocessing import Pool
import frees as F
from judge import H, INS, W, batch
def forms():
    """a list made in every round whose LAST use is one read: both kinds of list, every read, where the list comes from, where the read stands; 300 rounds"""
    H1 = "structure O where\n  buf : {T}\n  cnt : UInt64\nstructure T where\n  pp : {T}\n  qq : {T}\ndef cn : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => cn n (a + 3)\ndef mk (a : UInt64) : {T} := {push} ({push} {nil} a) 7\ndef mo (a : UInt64) : O := ⟨mk a, a⟩\ndef mq (a : UInt64) : T := ⟨mk a, {push} {nil} 5⟩\ndef mp (a : UInt64) : {T} × {T} := (mk a, {push} {nil} 6)\ndef idb (b : {T}) : {T} := b\ndef r1 (b : {T}) : UInt64 := {get} b 0 + 1\ndef r2 (b : {T}) (k : UInt64) : UInt64 := r1 b + k\n"
    S = ["let t := {push} {nil} a; ", "let t := mk a; ", "let t := idb (mk a); ", "let t := if a % 2 == 0 then mk a else {push} {nil} a; ", "let o := mo a; let t := o.buf; ", "let (t, u) := mp a; let w := {size} u; ", "let t := mk a; let t := {push} t 9; ", ("mk a",), ("{push} {nil} a",), ("(mo a).buf",), ("idb (mk a)",)]   # a tuple: no `let`, the list lives in the expression
    S += [("o.buf", "let o := mo a; "), ("p.qq", "let p := mq a; "), ("p.pp", "let p := mq a; let k := {get} p.qq 0; ")]
    R = ["{get} ({t}) 0", "{size} ({t})", "{size} ({t}) + {get} ({t}) 1", "r1 ({t})", "r2 ({t}) 4", "{get} ({t}) ({size} ({t}) - 1)"]
    Q = ["let v := {r}; f n (v + a)", "f n ({r} + a)", "f n (cn 2 ({r}))", "if {r} < 5 then f n (a + 1) else f n (a + 2)", "if {r} < 5 && a < 9 then f n 1 else f n (a + 2)", "if a < 9 && {r} < 5 then f n 1 else f n (a + 2)", "if a < 9 || {r} < 5 then f n 1 else f n (a + 2)", "if a < 9 ∧ {r} = 5 then f n 1 else f n (a + 2)", "let v := if a < 5 then {r} else 3; f n (v + a)", "let v := if {r} < 5 then a else 3; f n (v + 1)", "if a % 3 < 1 then f n ({r}) else f n (a + 1)",
         "match {r} with | 3 => f n 1 | _ => f n (a + 1)", "match a with | 3 => f n ({r}) | _ => f n (a + 1)", "f n (r1 ({push} {nil} ({r})) + a)", "let v := {r}; let c := mk v; let x := {get} c 0; f n (x + 1)", "let v := {r} + f 0 a; f n v", "f n (a + 1 + ({r}) * f 0 2)"]
    P = {}
    for K in ({"T": "Buf", "push": "bpush", "nil": "bnew", "get": "bget", "size": "bsize"}, {"T": "Bytes", "push": "put", "nil": "[]", "get": "rd", "size": "len"}):
        L = R + ([f"cn (len' ({{t}})) a", "cn (len' ({t}) + 1) (rd ({t}) 0)"] if K["T"] == "Bytes" else [])
        for x in S:
            for r_ in L:
                for q in Q:
                    e, l = ("t", x) if isinstance(x, str) else (x[0], x[1] if len(x) > 1 else ""); rr = r_.replace("({t})", "{t}") if re.fullmatch(r"[\w.]+", e) else r_; b = (l + q.replace("{r}", rr)).replace("{t}", e)
                    if len(x) == 1 and rr.count("{t}") > 1: continue   # two lists then: another program
                    t = H1 + "def f : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => " + b + "\ndef m (i : List UInt8) : List UInt8 := let r := f 300 (rd i 0); put (put [] r) (r >>> 8)\n"
                    for k, v in K.items(): t = t.replace("{" + k + "}", v)
                    P[t] = (K["T"], x, r_, q)
    return P
def check(what, P, names, inputs):
    F.INS = inputs
    with Pool(int(os.environ.get("J", 4))) as p: N = p.map(F.one, P, chunksize=10); I = [i for i, n in enumerate(N) if n]; L = [x for l in p.imap(batch, [(k, [P[i] for i in I[k:k + 100]]) for k in range(0, len(I), 100)]) for x in l]
    stop = [i for i in I if any(isinstance(x, str) for x in N[i])]; bad = [i for i, l in zip(I, L) if l != "slow" and (l is None or any(x != y for x, y in zip(N[i], l) if not isinstance(x, str)))]
    print(f"{what}: {len(P)} programs, accepted {len(I)}, out of memory {len(stop)}, wrong {len(bad)}, no answer from Lean {L.count('slow')}", flush=True); return I, stop, bad
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); D = json.load(open(H + "/stops.json")); P = [t for _, t in D["programs"]]; assert len(P) == 85; I, s1, b1 = check("stops", P, None, INS + [str(D["input"])]); f = len(I) < 85
    for i in (b1 + s1)[:5]: print(D["programs"][i][0], P[i][-700:])
    G = forms(); P = list(G); I, s2, b2 = check("forms", P, G, INS); c = {}
    for i in s2 + b2:
        for x in G[P[i]]: c[str(x)] = c.get(str(x), 0) + 1
    for k, v in sorted(c.items(), key=lambda x: -x[1]): print("  ", v, k)
    for i in (b2 + s2)[:3]: print(P[i][P[i].index("def f"):])
    sys.exit(bool(f or s1 or b1 or s2 or b2))
