#!/usr/bin/env python3
"""growforms.py [PART [N [SEED]]] : programs whose lists grow (Testing/notes/GROWING_LISTS.md: room for 4, then twice as much each time).  The values come from a model in Python that does the same steps; small programs go to Lean as well, so the model is tested, too.
size    lists of n numbers, n around every power of two up to 2^SMAX (17; environment), every kind of growth: a loop, two lists in turn, one number behind each read, put back at the start, in a structure, through a def that is called, in a pair, out of an `if`, from the input
alive   2 to 60 lists alive at once, of random sizes, that grow, are read, changed, dropped in random order
end     the programs of the two parts with less and less work memory: the same values or a stop with status -1; from the smallest memory that suffices, every larger one suffices
Fails: another value, a status other than 0, 1 and -1 (so -2 never; TWO=1, for compilers with a fixed room of 16 MB per list: -2, and -1 with 1 GB, are allowed), a program that nano refuses.  After prep.sh."""
import os, random, re, subprocess, sys
from multiprocessing import Pool
from judge import H, W, batch, comp
M64 = 2 ** 64; SMAX = int(os.environ.get("SMAX", 17)); IN = [[], [3], [200, 7, 255, 0, 9]]; LEAN = 1500
HEAD = """structure S where
  n : UInt64
  l : %L
def fill : Nat → %L → UInt64 → UInt64 → %L
  | 0, b, _, _ => b
  | n + 1, b, v, s => fill n (%p b v) (v * 5 + s) s
def alt : Nat → %L → %L → UInt64 → %L × %L
  | 0, b, c, _ => (b, c)
  | n + 1, b, c, v => alt n (%p b v) (%p c (v + 1)) (v + 3)
def back : Nat → %L → UInt64 → %L
  | 0, b, _ => b
  | n + 1, b, i => back n (%p b (%g b i + 1)) (i + 1)
def fs : Nat → S → UInt64 → S
  | 0, s, _ => s
  | n + 1, s, v => fs n ⟨s.n + 1, %p s.l v⟩ (v * 3 + 1)
def p1 (b : %L) (v : UInt64) : %L := let c := %p b v; if %z c == 0 then %e else c
def fo : Nat → %L → UInt64 → %L
  | 0, b, _ => b
  | n + 1, b, v => fo n (p1 b v) (v + 7)
def fi : Nat → %L → UInt64 → %L
  | 0, b, _ => b
  | n + 1, b, v => fi n (if v &&& 3 == 0 then %p b v else %p (%p b 1) v) (v + 1)
def sm : Nat → %L → UInt64 → UInt64 → UInt64
  | 0, _, _, r => r
  | n + 1, b, i, r => sm n b (i + 1) (r * 31 + %g b i)
def ck (b : %L) (n : Nat) : UInt64 := sm n b 0 (%z b) + %g b (%z b) * 7
"""
KIND = {"Buf": ("Buf", "bpush", "bget", "bsize", "bnew"), "Bytes": ("Bytes", "put", "rd", "len", "[]")}
def head(k):
    t = HEAD
    for x, y in zip("%L %p %g %z %e".split(), KIND[k]): t = t.replace(x, y)
    return t
class G:
    """statements and, beside them, the model: a list of functions of the lists so far"""
    def __init__(s, r, kind): s.r, s.kind, s.L, s.T, s.F, s.k = r, kind, {}, [], [], 0   # L: name -> its length for every input (the same)
    def new(s): s.k += 1; return f"x{s.k}"
    def cut(s, v): return v & (255 if s.kind == "Bytes" else M64 - 1)
    def grow(s, n, src=None, how=None):
        """a list with n more numbers than src (which is used up)"""
        r = s.r; m = s.L.pop(src) if src else 0; a = src or KIND[s.kind][4]; how = how or r.choice("fill fill alt back fs fo fi".split()); v = r.randrange(300); d = r.randrange(9); x = s.new(); c = s.cut; e = "a" if r.random() < .5 else "0"
        if src is None: a = f"({KIND[s.kind][1]} {a} {v})"; m = 1; n = max(n - 1, 0)
        def start(E): return E[src][:] if src else [c(v)]
        if how == "back" and m == 0: how = "fill"
        if how == "fill":
            def f(E):
                b = start(E); w = (v + (E["a"] if e == "a" else 0)) % M64
                for _ in range(n): b.append(c(w)); w = (w * 5 + d) % M64
                E[x] = b
            s.T.append(f"let {x} := fill {n} {a} ({v} + {e}) {d}")
        elif how == "alt":
            y = s.new()
            def f(E):
                b = start(E); q = [c(9)]; w = v
                for _ in range(n): b.append(c(w)); q.append(c(w + 1)); w += 3
                E[x] = b; E[y] = q
            s.T.append(f"let ({x}, {y}) := alt {n} {a} ({KIND[s.kind][1]} {KIND[s.kind][4]} 9) {v}"); s.L[y] = n + 1
        elif how == "back":
            def f(E):
                b = start(E)
                for i in range(n): b.append(c(b[i] + 1))
                E[x] = b
            s.T.append(f"let {x} := back {n} {a} 0")
        elif how == "fs":
            z = s.new()
            def f(E):
                b = start(E); w = v
                for _ in range(n): b.append(c(w)); w = (w * 3 + 1) % M64
                E[x] = b
            s.T.append(f"let {z} : S := fs {n} ⟨0, {a}⟩ {v}; let {x} := {z}.l")
        elif how == "fo":
            def f(E):
                b = start(E); w = v
                for _ in range(n): b.append(c(w)); w += 7
                E[x] = b
            s.T.append(f"let {x} := fo {n} {a} {v}")
        else:   # fi: one or two numbers a round
            k = 0; w = v; q = []
            while len(q) < n: q += [w] if w % 4 == 0 else [1, w]; w += 1; k += 1
            n = len(q)
            def f(E): E[x] = start(E) + [c(t) for t in q]
            s.T.append(f"let {x} := fi {k} {a} {v}")
        s.F.append(f); s.L[x] = m + n; return x
    def check(s, x):
        n = s.L[x]
        def f(E):
            b = E[x]; r = n
            for t in b: r = (r * 31 + t) % M64
            assert len(b) == n, (x, len(b), n); E["r"] = (E["r"] * 1000003 + r) % M64
        s.F.append(f); s.T.append(f"let r := r * 1000003 + ck {x} {n}")
    def set(s, x):
        if s.kind == "Bytes" or not s.L[x]: return
        i = s.r.choice([0, s.L[x] - 1, s.L[x], s.r.randrange(s.L[x]), s.L[x] // 2]); v = s.r.randrange(M64); y = s.new(); s.L[y] = s.L.pop(x)
        def f(E): b = E[x][:]; b[i:i + 1] = [v] if i < len(b) else []; E[y] = b
        s.F.append(f); s.T.append(f"let {y} := bset {x} {i} {v}")
    def text(s): return head(s.kind) + "def m (i : List UInt8) : List UInt8 :=\n  let a := rd i 0; let r : UInt64 := 1\n  " + "\n  ".join(s.T) + "\n  put (put (put [] r) (r >>> 8)) (r >>> 40)\n"
    def want(s):
        o = []
        for i in IN:
            E = {"a": i[0] if i else 0, "r": 1}
            for f in s.F: f(E)
            o.append([E["r"] & 255, E["r"] >> 8 & 255, E["r"] >> 40 & 255])
        return o
def size(n, seed):
    N = sorted({max(0, 2 ** k + d) for k in range(SMAX + 1) for d in (-2, -1, 0, 1, 2)} | {3 * 2 ** k + d for k in range(SMAX - 1) for d in (-1, 0, 1)}); P = []
    for k in N:
        for kind in KIND:
            for how in "fill alt back fs fo fi".split():
                r = random.Random(f"{seed}/{k}/{kind}/{how}"); g = G(r, kind); x = g.grow(k, None, how); g.check(x); y = g.grow(r.choice([1, 2, 3, k]) if k < 2 ** SMAX // 2 else 1, x); g.set(y) if r.random() < .5 else 0; [g.check(z) for z in list(g.L)]; P.append((g, sum(g.L.values())))
    return P[:: max(1, len(P) // n)] if n else P
def alive(n, seed):
    P = []
    for j in range(n or 2000):
        r = random.Random(f"{seed}/a{j}"); g = G(r, r.choice(list(KIND))); top = r.choice([3, 5, 8, 10, 12, 14, SMAX]); w = r.choice([2, 4, 10, 25, 60]); tot = 0
        for _ in range(r.randint(3, 3 + 2 * w)):
            q = r.randrange(10); n1 = max(0, 2 ** r.randint(0, top) + r.choice([-1, 0, 1, 0, 5]))
            if len(g.L) < w and q < 5 or not g.L: g.grow(n1)
            elif q < 8 and len(g.L) < w + 2: g.grow(n1, r.choice(list(g.L)))
            elif q == 8: g.set(r.choice(list(g.L)))
            else: g.check(r.choice(list(g.L)))
            if sum(g.L.values()) > 3 * 10 ** 6 or len(g.T) + g.k + len(g.L) > 170: break   # a def has 250 places
        Z = list(g.L); r.shuffle(Z); [g.check(z) for z in Z[:len(Z) if r.random() < .7 else len(Z) // 2]]; P.append((g, sum(g.L.values())))
    return P
def run(c, MB):
    f = f"{W}/g{os.getpid()}"; open(f + "c", "wb").write(c); o = []
    for i in IN:
        open(f + "i", "wb").write(bytes(i)); open(f + "o", "wb").close(); e = subprocess.run([H + "/nanorun", f + "c", f + "i", f + "o", str(MB)], capture_output=True, text=True, timeout=600); a = re.search(r"a0 = (-?\d+)", e.stderr)
        o.append(list(open(f + "o", "rb").read()) if a and a[1] == "0" else f"status {a[1]}" if a else "crash " + e.stderr[-200:])
    return o
PROG = []
def one(j):
    g, _ = PROG[j]; t = g.text(); c = comp(t); w = g.want()
    if not c: return j, "refused", None
    if not END: return j, None if (o := run(c, 1024)) == w else ("memory" if "status -1" in o else o), None
    ok = None; o = []
    for MB in (1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1):   # downwards: once it stops, it must go on stopping
        v = run(c, MB)
        if any(x != y and x != "status -1" for x, y in zip(v, w)): return j, [MB, v], None
        s = v == w; o.append(s)
        if s and False in o: return j, f"runs with {MB} MB, not with more", None
        ok = MB if s else ok
    return j, None, ok
def main():
    global PROG, END; bad = 0; os.makedirs(W, exist_ok=True); part = sys.argv[1:2] or ["size", "alive", "end"]; n = int((sys.argv[2:] + ["0"])[0]); seed = int((sys.argv[3:] + ["1"])[0])
    for f in part:
        END = f == "end"; PROG = size(n and n // 2 or 60, seed) + alive(n and n // 2 or 60, seed) if END else globals()[f](n, seed)
        with Pool(int(os.environ.get("J", 4))) as p:
            R = p.map(one, range(len(PROG)), chunksize=2); S = [j for j, (g, z) in enumerate(PROG) if z < LEAN and f != "end"]; V = [x for l in p.imap(batch, [(f"g{k}", [PROG[j][0].text() for j in S[k:k + 20]]) for k in range(0, len(S), 20)]) for x in l]
        two = [r for r in R if r[1] and ("status -2" in r[1] or r[1] == "memory") and os.environ.get("TWO")]; B = [r for r in R if r[1] and r not in two]; from judge import INS
        X = [j for j, v in zip(S, V) if v is not None and v != "slow" and [v[INS.index(q)] for q in ("[]", "[200, 7, 255, 0, 9]")] != [PROG[j][0].want()[k] for k in (0, 2)] or v is None]
        print(f"{f}: {len(PROG)} programs, longest {max(max(g.L.values()) for g, _ in PROG)}, {len(B)} wrong, excused stops {len(two)}, Lean asked for {len(S)}, against the model {len(X)}" + (f", smallest memory in MB {sorted((r[2] or 0) for r in R)}" if END else ""), flush=True); bad += len(B) + len(X)
        for j, w, _ in B[:4]: print("  WRONG", w, PROG[j][0].want(), "\n" + PROG[j][0].text()[-900:])
        for j in X[:4]: print("  MODEL OR LEAN", V[S.index(j)], PROG[j][0].want(), "\n" + PROG[j][0].text()[-900:])
    print("growforms: " + ("WRONG" if bad else "OK")); sys.exit(bad > 0)
if __name__ == "__main__": main()
