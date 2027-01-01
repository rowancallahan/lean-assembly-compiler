#!/usr/bin/env python3
"""hunt.py TRIALS.tsv OUT.tsv COUNT SEED : is an unnoticed trial of sample.py a GAP of our programs?  The programs that meet the broken comparison (at most 300 per pack) are changed in 1 to 3 places, COUNT times, and given to the right and to the broken compiler: a program that comes out different goes to Lean.
Changes: a token out, doubled, exchanged, or replaced by one of another program; a name replaced by one that is one letter off a word of nano (everywhere); a line break or another indentation; a line out, doubled or moved; the tail of another program behind it.
Per trial: programs, how many are accepted by the right compiler, crashes and loops of the right and of the broken one, how many come out different, then `broken` (a right program refused, a crash, or other code: Lean accepts it), `wrong` (accepted by the broken one only, and Lean refuses it), `more` (accepted by the broken one only and right in Lean), `none`; with the shortest program.  After cmall.py (its packs)."""
import json, os, random, re, sys
from multiprocessing import Pool
import together as T, reach as Y
from judge import TOK, alone, value
WORDS = "match with let def if then else structure inductive where deriving namespace end open fun set_option partial private protected at do for in by have show from instance class theorem mutual Nat UInt64 List UInt8 Bool Buf some none Option rd len put bget bpush bset bsize true false Int Float".split()
def near(r):
    w = r.choice(WORDS); i = r.randrange(len(w)); c = r.choice("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'"); n = r.choice([w[:i] + c + w[i + 1:], w[:i] + c + w[i:], w[:i] + w[i + 1:], w + c]); return n if re.fullmatch(r"[A-Za-z_][\w']*", n) else "xith"
def change(r, t, P, V):
    k = r.randrange(9)
    if k < 5:
        m = [x for x in TOK.finditer(t)]
        if not m: return t
        x = r.choice(m); y = r.choice(m)
        if k == 0: return t[:x.start()] + t[x.end():]
        if k == 1: return t[:x.end()] + r.choice([" ", ""]) + x[0] + t[x.end():]
        if k == 2:
            a, b = sorted((x, y), key=lambda q: q.start()); return t if a is b else t[:a.start()] + b[0] + t[a.end():b.start()] + a[0] + t[b.end():]
        if k == 3: return t[:x.start()] + r.choice(V) + r.choice(["", " "]) + t[x.end():]
        return t[:x.start()] + r.choice(V) + " " + t[x.start():]
    if k == 5:
        N = [x for x in set(re.findall(r"[A-Za-z_][\w']*", t)) if x not in WORDS and x != "m"]; return re.sub(rf"(?<![\w'.]){re.escape(r.choice(sorted(N)))}(?![\w'])", near(r), t) if N else t
    if k == 6: s = [i for i, c in enumerate(t) if c == " "]; i = r.choice(s) if s else 0; return t[:i] + r.choice(["\n", "\n  ", "\n    ", "  ", "", "\n" + " " * r.randrange(12)]) + t[i + 1:]
    L = t.split("\n"); i = r.randrange(len(L))
    if k == 7: return "\n".join(r.choice([L[:i] + L[i + 1:], L[:i + 1] + L[i:], L[:i] + [" " * r.randrange(8) + L[i].lstrip()] + L[i + 1:]]))
    q = r.choice(P).split("\n"); return "\n".join(L[:i] + q[r.randrange(len(q)):])
def hunt(a):
    l, n, seed = a; no, line, d, test, w = l.rstrip("\n").split("\t")[:5]; k = int(no) // 2; m = T.X.C[k]; assert m[0] == test; x, op, y = m.groups(); r = random.Random(f"{seed} {no}"); f = f"{T.X.W}/u{os.getpid()}"
    a, b = ("1", "zz9 1152921504606846976 1") if w == "true" else ("zz9 1152921504606846976 1", "0"); t = T.S[:m.start()] + f"if (if {x} {op} {y} then {a} else {b}) == 1 then" + T.S[m.end():]; i = t.index("\ndef ") + 1; i = 0 if t.startswith("def ") else i; assert T.build(t[:i] + Y.LOOP + t[i:], f); P = []
    for p in ("new_right.pack", "right.pack", "gate_right.pack", "new.pack", "wrong.pack", "gate0.pack", "gate1.pack"): L = T.X.texts(p); q = [t for t, v in zip(L, T.X.many(f, p, 200)) if v == 1][:200]; P += [t for t in q if len(t) < 6000] * (3 if "right" in p else 1)
    P = [t for t in P if len(t) < 1500] or P; T.X.pack(f + ".pack", P); P = [t for t, g in zip(P, T.X.many(T.X.H + "/cur.x86", f + ".pack", 2000)) if g != 1]; assert P   # without those that use up the compiler's memory
    V = sorted({x for t in r.sample(P, min(80, len(P))) for x in TOK.findall(t)}); Q = []
    for _ in range(n):
        t = r.choice(P)
        for _ in range(r.choice([1, 1, 2, 3])): t = change(r, t, P, V)
        Q.append(t)
    Q = list(dict.fromkeys(Q)); p = f + ".pack"; T.X.pack(p, Q); G = T.X.many(T.X.H + "/cur.x86", p, 2000); assert T.build(T.put((m, T.forced(k, w))), f); B = T.X.many(f, p, 2000); cut = [i for i, b in enumerate(B) if b == 1][:2000]; cut = cut[-1] if len(cut) == 2000 else len(B); assert sum(g == 1 for g in G) < 2000, "the right compiler crashes"; R = {}; D = sorted([i for i, (g, b) in enumerate(zip(G, B)) if g != b and g != 1 and (b != 1 or g > 1) and i < cut], key=lambda i: len(Q[i])); ask = 0
    for i in D:
        if "wrong" in R and "broken" in R or ask == 40: break
        c = "broken" if G[i] else "wrong"
        if c in R: continue
        ask += 1; le = alone(Q[i])[0]
        if le == "slow": continue
        if G[i]: assert le is not None, ("WRONG ACCEPT OF THE RIGHT COMPILER", Q[i]); R[c] = Q[i]
        elif le is None or value(open(f, "rb").read() and run(f, Q[i])) != le: R[c] = Q[i]
        else: R.setdefault("more", Q[i])
    return "\t".join(map(str, [no, line, d, test, w, len(Q), sum(g > 1 for g in G), f"{sum(g == 1 for g in G)}/{sum(b == 1 for b in B)} of {cut}", len(D), " ".join(R) or "none", *[f"{c}: {t!r}" for c, t in R.items()]]))
def run(f, t): import subprocess; return subprocess.run([T.X.H + "/shim", f], input=t.encode(), capture_output=True).stdout
if __name__ == "__main__":
    J = [(l, int(sys.argv[3]), sys.argv[4]) for l in open(sys.argv[1])]
    with Pool(int(os.environ.get("J", 4))) as p, open(sys.argv[2], "a") as o:
        for r in p.imap(hunt, J): print(r, file=o, flush=True)
