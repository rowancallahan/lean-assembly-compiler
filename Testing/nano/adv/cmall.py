#!/usr/bin/env python3
"""cmall.py OUT.tsv [EVERY [FROM]] : every comparison `if A op B then` of the compiler's own source, forced to true and to false, one at a time (cm.py takes them at random): who notices?  After prep.sh, pool.py, gatepool.py, `cc -O2 many.c -o many`.
Per trial one line: line, def, test, forced value, answer: `no compiler` (it does not compile itself), `ordinary` (a right program comes out different), `attack` (a program of pool.json that Lean refuses, or that has other values in Lean),
`gate:NAME` (only a text of another gate step; gate:right, a right program of one), `more` (only programs that are right in Lean), `UNNOTICED`; then the text's number.  Goes on where OUT.tsv ends.
NEW=OLD.tsv : only the trials that OLD.tsv has as UNNOTICED, more or gate:NAME, now with the texts of newpool.py (and, for gate:NAME, again with the others) (SKIP=why.tsv: a check of that list has the forced value anyhow in every program, so it is UNNOTICED without a run) (ONLY=FILE.tsv: only the trials of that list, no OUT.tsv.all) (answer gate:lexgen:PART; gate:lexgen:right = a right program of new_right.pack comes out different); at the end OUT.tsv.all = OLD.tsv with the new answers put in."""
import collections, json, os, random, re, struct, subprocess, sys
from multiprocessing import Pool
from judge import H, W, batch, comp, nano
SRC = open(H + "/../v2self/self_S_input.txt").read(); A = r"(?:\([^()]*\)|[a-z0-9]+(?: (?:\([^()]*\)|[a-z0-9]+))*)"
C = list(re.finditer(rf"if ({A.replace(')*)', ')*?)')}) (==|<|≤|!=) ({A}) then", SRC)); JX = open(H + "/jxself.x86", "rb").read
POOL = json.load(open("pool.json")); Q = json.load(open("pool_lean.json")) if os.path.exists("pool_lean.json") else None; GATE = json.load(open("gate.json")); NEW = json.load(open("new.json")) if os.environ.get("NEW") else None
def many(x, pack, n=30):
    r = subprocess.run([H + "/many", x, pack, str(n)], capture_output=True, check=True).stdout; return struct.unpack(f"<{len(r) // 8}Q", r)
def pack(f, T): open(f, "wb").write(b"".join(struct.pack("<I", len(t.encode())) + t.encode() for t in T))
def texts(f):
    b = open(f, "rb").read(); i = 0; T = []
    while i < len(b): n = struct.unpack_from("<I", b, i)[0]; T.append(b[i + 4:i + 4 + n].decode()); i += 4 + n
    return T
def val(x, t):   # what the broken compiler's code computes
    from judge import value; r = subprocess.run([H + "/shim", x], input=t.encode(), capture_output=True); return value(r.stdout) if r.stdout else None
SKIP = {tuple(l.split("\t")[:4]) for l in open(os.environ["SKIP"])} if os.environ.get("SKIP") else set()
def trial(a):
    k, w, old = a; m = C[k]; x, op, y = m.groups(); new = f"if {x} {'==' if w == 'true' else '<'} {x} then"; d = re.findall(r"(?m)^def ([A-Za-z0-9_']+)", SRC[:m.start()])[-1]; o = [SRC.count("\n", 0, m.start()) + 1, d, m[0], w]; f = f"{W}/k{os.getpid()}"
    if tuple(map(str, o)) in SKIP: return o + ["UNNOTICED", "never"]
    try: rv = subprocess.run([H + "/shim", H + "/cur.x86"], input=(SRC[:m.start()] + new + SRC[m.end():]).encode(), capture_output=True, timeout=10).stdout
    except subprocess.TimeoutExpired: rv = b""
    if len(rv) < 1000: return o + ["no compiler", ""]
    open(f, "wb").write(subprocess.run([H + "/shim", H + "/jxself.x86"], input=rv, capture_output=True).stdout); R = many(f, "right.pack", 0)
    if any(r != g for r, g in zip(R, RIGHT)): return o + ["ordinary", next(i for i, (r, g) in enumerate(zip(R, RIGHT)) if r != g)]
    R = many(f, "gate_right.pack", 0)
    if any(r != g for r, g in zip(R, RIGHT2)): return o + ["gate:right", next(i for i, (r, g) in enumerate(zip(R, RIGHT2)) if r != g)]
    if NEW:
        R = many(f, "new_right.pack", 0)
        if any(r != g for r, g in zip(R, RIGHT3)): return o + ["gate:lexgen:right", next(i for i, (r, g) in enumerate(zip(R, RIGHT3)) if r != g)]
    more = 0
    for p, L, nm in (*([("new.pack", [x[1] for x in NEW], ["lexgen:" + x[0] for x in NEW])] if NEW else []), *([] if old else [("wrong.pack", QL, None), *[(f"gate{j}.pack", [GATE[i][1] for i in PART[j]], [GATE[i][0] for i in PART[j]]) for j in range(2)]])):
        T = None
        for i, r in enumerate(many(f, p)):
            if r < 2: continue   # a crash or a loop of a broken compiler is no answer
            if L[i] is None: return o + ["attack" if nm is None else "gate:" + nm[i], i]
            if L[i] != "slow":
                T = T or texts(p); more += 1
                if more < 40 and val(f, T[i]) != L[i]: return o + ["attack" if nm is None else "gate:" + nm[i], i]
    return o + ["more" if more else "UNNOTICED", more or ""]
if __name__ == "__main__":
    good = json.load(open("good.json")); right = [t for t, g in zip(POOL, good) if g]; wrong = [t for t, g in zip(POOL, good) if not g]; pack("right.pack", right); pack("wrong.pack", wrong)
    if not os.path.exists("wrong_lean.json"):
        with Pool(4) as p: json.dump([x for l in p.imap(batch, [(k, wrong[k:k + 100]) for k in range(0, len(wrong), 100)]) for x in l], open("wrong_lean.json", "w"))
    QL = json.load(open("wrong_lean.json")); assert len(QL) == len(wrong); G = texts("gate.pack"); assert len(G) == len(GATE); PART = [[i for i, g in enumerate(GATE) if g[0] in ("dump", "kw_probe")], [i for i, g in enumerate(GATE) if g[0] not in ("dump", "kw_probe")][:6000]]; [pack(f"gate{j}.pack", [G[i] for i in p]) for j, p in enumerate(PART)]
    RIGHT2 = many(H + "/cur.x86", "gate_right.pack"); assert min(RIGHT2) > 1; RIGHT = many(H + "/cur.x86", "right.pack"); assert min(RIGHT) > 1; assert not any(many(H + "/cur.x86", "wrong.pack"))
    if NEW: RIGHT3 = many(H + "/cur.x86", "new_right.pack"); assert min(RIGHT3) > 1
    J = [(k, w, 0) for k in range(len(C)) for w in ("true", "false")]; e, f = [int(x) for x in sys.argv[2:4]] + [1, 0][len(sys.argv) - 2:]; J = J[f::e]
    if NEW: O = [l.split("\t")[4] for l in open(os.environ["NEW"])]; O = [x.rstrip("\n") for x in O]; assert len(O) == len(J); assert (e, f) == (1, 0); ALL = [o in ("UNNOTICED", "more") or o[:5] == "gate:" and o != "gate:right" for o in O]; J = [(k, w, o in ("UNNOTICED", "more")) for (k, w, _), o in zip(J, O) if o in ("UNNOTICED", "more") or o[:5] == "gate:" and o != "gate:right"]
    if os.environ.get("ONLY"): L = {tuple(l.rstrip("\n").split("\t")[:4]) for l in open(os.environ["ONLY"])}; J = [j for j in J if (str(SRC.count("\n", 0, C[j[0]].start()) + 1), re.findall(r"(?m)^def ([A-Za-z0-9_']+)", SRC[:C[j[0]].start()])[-1], C[j[0]][0], j[1]) in L]; assert len(J) >= len(L), (len(J), len(L))
    out = sys.argv[1]; done = sum(1 for _ in open(out)) if os.path.exists(out) else 0; print(len(J), "trials,", done, "done", flush=True)
    with Pool(int(os.environ.get("J", 4))) as p, open(out, "a") as g:
        for r in p.imap(trial, J[done:]): g.write("\t".join(map(str, r)) + "\n"); g.flush()
    n = collections.Counter(l.rstrip("\n").split("\t")[4] for l in open(out)); print(dict(n))
    if NEW and not os.environ.get("ONLY"):
        N = iter([l.rstrip("\n").split("\t") for l in open(out)]); B = [next(N) if a else l.rstrip("\n").split("\t") for a, l in zip(ALL, open(os.environ["NEW"]))]; assert next(N, None) is None
        for (k, w, _), b in zip([(k, w, 0) for k in range(len(C)) for w in ("true", "false")], B): assert (C[k][0], w) == (b[2], b[3]), b
        open(out + ".all", "w").write("".join("\t".join(b) + "\n" for b in B)); print("all:", dict(collections.Counter(b[4] for b in B)))
