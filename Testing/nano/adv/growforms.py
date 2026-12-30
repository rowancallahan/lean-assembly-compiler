#!/usr/bin/env python3
"""growforms.py [PART [N [SEED]]] : programs whose lists grow (Testing/notes/GROWING_LISTS.md: room for 4, then twice as much each time).  The values come from a model in Python that does the same steps; small programs go to Lean as well, so the model is tested, too.
size    lists of n numbers, n around every power of two up to 2^SMAX (17; environment), every kind of growth: a loop, two lists in turn, one number behind each read, put back at the start, in a structure, through a def that is called, in a pair, out of an `if`, from the input
alive   2 to 60 lists alive at once, of random sizes, that grow, are read, changed, dropped in random order
end     the programs of the two parts with 60 amounts of work memory, to the byte, around the least that suffices, and from nothing up: below it always status -1 and nothing put out, from it on always the right value
huge    lists and outputs beyond 2^21 numbers, up to 2^24, that grow, live beside small ones, are given back and taken again; SMAX=24
reuse   rounds that fill, drop and fill lists of all sizes in random order: the second hundred rounds must fit into what the first hundred gave back
leak    the programs of frees.py, listforms.py (rounds) and buildforms.py (rounds), with 300 and with 900 rounds
The work block is full of rubbish at the start.  At the end of EVERY run that gives a value the heap is walked: each block is in exactly one free list, that of its size, and one block is left, the output (a lost list costs 48 bytes and no longer fills the memory)
Fails: another value, a status other than 0, 1 and -1 (so -2 never; TWO=1, for compilers with a fixed room of 16 MB per list: -2, and -1 with 1 GB, are allowed), a program that nano refuses.  After prep.sh."""
import os, random, re, subprocess, sys, hashlib
from multiprocessing import Pool
from judge import H, W, batch, comp
if os.environ.get("COMP"):   # another compiler: a native program, source on stdin, RISC-V code on stdout (one without frees must make `leak` and `reuse` fail)
    def comp(t): r = subprocess.run([os.environ["COMP"]], input=t.encode(), capture_output=True); assert r.returncode in (0, 1), r; return r.stdout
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
HEAPWALK = r"""
/* the heap at the end of a run (layout: Nano/Run/AllocCode.lean): the heads of 27 free lists at +16, the blocks from +232 on, each: length or link, room, numbers.
   Counts the blocks in no free list; a block that is free twice, in the wrong list or no block at all ends the test */
static uint64_t LEFT, BLOCKS;
static void walk(uint64_t top) {
    uint8_t *w = mem + WOFF, *seen = calloc(top - BASE - WOFF + 64, 1); uint64_t end = top - BASE - WOFF - 8, H = 16, a, room, l;
    #define RD(p) ({ uint64_t z; memcpy(&z, w + (p), 8); z; })
    assert(RD(end) == end + 8 - H && "the word below the top");
    for (a = 232; a < end; a += 16 + 8 * room) { room = RD(a + 8); assert(room >= 4 && room <= 1ull << 28 && !(room & (room - 1)) && "a room"); seen[a] = 1; BLOCKS++; LEFT++; }
    assert(a == end && "the blocks fill the heap");
    for (int k = 0; k < 27; k++) for (l = RD(H + 8 * k); l; l = RD(H + l)) { assert(H + l < end && seen[H + l] == 1 && "a free block that is none, or is free twice"); assert(RD(H + l + 8) == 4ull << k && "a free block in the wrong list"); seen[H + l] = 2; LEFT--; }
    free(seen);
}
"""
def build():
    """nanomem: nanorun.c with the work memory in bytes, rubbish in it, and the heap's highest address in its report"""
    t = open(H + "/../v2self/run/nanorun.c").read()
    for a, b in (("(argc == 5 ? strtoull(argv[4], 0, 10) : 512) << 20;", "strtoull(argv[4], 0, 10);"), ('assert(mem && "out of host memory");', 'assert(mem && "out of host memory"); memset(mem + work_off, 0xA5, work_len); WOFF = work_off;'), ("uint64_t x[32] = {0};", "static uint64_t x[32]; SP = &x[2];"),
                 ("    memcpy(mem + o, &v, n);\n}", "    if (o >= WOFF && a + 65536 < *SP && o + n - WOFF > HEAP) HEAP = o + n - WOFF;\n    memcpy(mem + o, &v, n);\n}"), ("static inline void st(", "static uint64_t *SP, WOFF, HEAP;\nstatic inline void st("), ('fprintf(stderr, "nanorun: a0', 'if (status >= 0) walk(x[30]); fprintf(stderr, "heap=%llu left=%llu blocks=%llu changed=%d ", (unsigned long long)HEAP, (unsigned long long)LEFT, (unsigned long long)BLOCKS, status < 0 && CHANGED(out_off)); fprintf(stderr, "nanorun: a0'), ("int main(", HEAPWALK + "static int CHANGED(uint64_t o) { for (uint64_t i = o; i < WOFF; i++) if (mem[i]) return 1; return 0; }\nint main(")):
        assert t.count(a) == 1 or a == "static inline void st(", a; t = t.replace(a, b, 1)
    open(W + "/nanomem.c", "w").write(t); subprocess.run(["cc", "-O2", "-I" + H + "/../v2self/run", W + "/nanomem.c", "-o", W + "/nanomem"], check=True)
def once(c, i, B):
    """(values or status, heap)"""
    f = f"{W}/g{os.getpid()}"; open(f + "c", "wb").write(c); open(f + "i", "wb").write(bytes(i)); open(f + "o", "wb").close()
    e = subprocess.run([W + "/nanomem", f + "c", f + "i", f + "o", str(B)], capture_output=True, text=True, timeout=1200); a = re.search(r"heap=(\d+) left=(\d+) blocks=(\d+) changed=(\d) nanorun: a0 = (-?\d+)", e.stderr)
    if not a: return "crash " + e.stderr[-300:], 0
    global LEFT; LEFT = int(a[2])
    if a[5] != "0": return f"status {a[5]}" + (" with output" if a[4] == "1" or os.path.getsize(f + "o") else ""), int(a[1])
    if LEFT != 1: return f"{LEFT} blocks left", int(a[1])   # the output is one
    b = open(f + "o", "rb").read(); return list(b) if len(b) < 100 else [len(b), hashlib.sha256(b).hexdigest()], int(a[1])
def run(c, B): return [once(c, i, B)[0] for i in IN]
PROG = []; PART = ""; GIB = int(os.environ.get("BYTES", 2 ** 30))
def one(j):
    g, _ = PROG[j]; t = g.text(); c = comp(t); w = g.want()
    if not c: return j, "refused", None
    if PART != "end": return j, None if (o := run(c, GIB if PART == "huge" else GIB // 4)) == w else ("memory" if "status -1" in o else o), None
    i = IN[2]; w = w[2]; v, heap = once(c, i, 2 ** 26)
    if v != w: return j, v, None
    lo, hi = 0, 2 ** 26   # the least that suffices
    while hi - lo > 1:
        B = (lo + hi) // 2; v = once(c, i, max(B, 16))[0]
        if v == w: hi = B
        elif v == "status -1": lo = B
        else: return j, [B, v], None
    r = random.Random(j)
    for B in [*range(16, 80, 8), *[r.randrange(16, hi + 1) for _ in range(25)], *range(max(16, hi - 12), hi + 13), *[r.randrange(hi, 2 * hi + 9) for _ in range(12)]]:
        v = once(c, i, B)[0]
        if v != (w if B >= hi else "status -1"): return j, [B, hi, v], None
    return j, None, hi
class Text:
    """a program with values that are known without the model"""
    def __init__(s, t, w): s.t, s.w, s.L = t, w, {0: 0}
    def text(s): return s.t
    def want(s): return s.w
def huge(n, seed):
    P = []; D = head("Bytes") + "def fb : Nat → Buf → UInt64 → Buf\n  | 0, b, _ => b\n  | n + 1, b, v => fb n (bpush b v) (v * 5 + 3)\ndef sb : Nat → Buf → UInt64 → UInt64 → UInt64\n  | 0, _, _, r => r\n  | n + 1, b, i, r => sb n b (i + 1) (r * 31 + bget b i)\ndef drop1 (n : Nat) (a : UInt64) : UInt64 := let b := fb n bnew a; sb n b 0 (bsize b)\n"; IL = "def m (i : List UInt8) : List UInt8 :=\n  "
    def nums(k, v): 
        for _ in range(k): yield v; v = (v * 5 + 3) % M64
    def ck(k, v):
        r = k
        for x in nums(k, v): r = (r * 31 + x) % M64
        return r
    for k in [2 ** 21 - 1, 2 ** 21, 2 ** 21 + 1, 2 ** 22, 2 ** 22 + 1, 3 * 2 ** 21, 2 ** 23 + 5][:n or 7]:
        b = bytes(x & 255 for x in nums(k, 1)); P.append((Text(D + IL + f"fill {k} [] 1 3\n", [[k, hashlib.sha256(b).hexdigest()]] * 3), k))   # the output is an eighth of the work block at most, and 32 MiB
        r = ck(k, 7); o = [r & 255, r >> 8 & 255, r >> 40 & 255]; P.append((Text(D + IL + f"let b := fb {k} bnew 7; let r := sb {k} b 0 (bsize b); put (put (put [] r) (r >>> 8)) (r >>> 40)\n", [o] * 3), k))
        q = (drop := ck(k, 1)) and (ck(k, 1) * 3 + ck(k // 2, 2) * 5 + ck(k, 4) + ck(9, 6)) % M64; o = [q & 255, q >> 8 & 255, q >> 40 & 255]
        P.append((Text(D + IL + f"let s := fb 9 bnew 6; let r := drop1 {k} 1 * 3; let r := r + drop1 {k // 2} 2 * 5; let r := r + drop1 {k} 4; let r := r + sb 9 s 0 (bsize s); put (put (put [] r) (r >>> 8)) (r >>> 40)\n", [o] * 3), k))
    return P
def rounds_programs(n, seed):
    import buildforms as B, frees as F, listforms as L
    A = [("frees", lambda R, K=(seed, j): F.program(random.Random(f"{K[0]}/{K[1]}"), R)) for j in range(n or 1500)]
    for f, M in (("listforms", L), ("buildforms", B)): A += [(f, lambda R, t=t: t.replace("rr 300 i", f"rr {R} i")) for t in random.Random(seed).sample(list(M.rounds()), min(n or 1500, 1900))]
    return A
def leak1(a):
    f, T = a; c1, c2 = comp(T[0]), comp(T[1])
    if not c1 or not c2: return None
    o = []
    for i in ([], [200, 7, 255, 0, 9]):
        (v1, h1), (v2, h2) = once(c1, i, 2 ** 24), once(c2, i, 2 ** 24)
        if isinstance(v1, str) or isinstance(v2, str): return [f, "stop", v1, v2, T[0]]
        o.append((h1, h2))
    return [f, "", o, "", T[0]]
def leak(n, seed):
    A = [(f, (t(300), t(900))) for f, t in rounds_programs(n, seed)]
    with Pool(int(os.environ.get("J", 4))) as p: R = [r for r in p.imap(leak1, A, chunksize=8) if r]
    B = [r for r in R if r[1]]; O = [r for r in R if not r[1]]; print(f"leak: {len(A)} programs, accepted {len(R)}, blocks left or a stop {len(B)}; more heap with three times the rounds (lists that really get longer) {sum(any(b > 2 * a for a, b in r[2]) for r in O)}", flush=True)
    for r in B[:6]: print("  LEAK", r[0], r[2], r[3], "\n" + r[4][-900:])
    return len(B)
def reuse(n, seed):
    """a loop that fills and drops lists of the sizes 4 to 2^k in an order that depends on the round; the same with twice as many rounds may need at most a little more"""
    T = []; 
    for j in range(n or 40):
        r = random.Random(f"{seed}/r{j}"); Z = [max(1, 2 ** r.randint(0, r.choice([4, 9, 13])) + r.choice([-1, 0, 1])) for _ in range(r.randint(2, 7))]; k = r.choice(list(KIND)); _, p, g, z, e = KIND[k]
        d = "".join(f"def u{q} (a : UInt64) : UInt64 := let b := fill {x} ({p} {e} a) a {q + 1}; ck b {x + 1}\n" for q, x in enumerate(Z)); o = list(range(len(Z))); r.shuffle(o)
        b = f"let q := fill {r.choice(Z)} ({p} q a) (a + 1) 3; " if r.random() < .5 else ""; st = "".join(f"let a := a * 7 + u{q} (a &&& {r.choice([0, 1, 255])}); " for q in o)
        T.append(lambda R, d=d, st=st, b=b, k=k, p=p, e=e: head(k) + d + f"def rr : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => {'let q := ' + p + ' ' + e + ' 5; ' + b if b else ''}{st}rr n (a{' + ' + KIND[k][3] + ' q' if b else ''})\ndef m (i : List UInt8) : List UInt8 := let r := rr {R} (rd i 0); put (put [] r) (r >>> 8)\n")
    bad = 0; H1 = []
    with Pool(int(os.environ.get("J", 4))) as p: R = p.map(leak1, [("reuse", (t(12), t(24))) for t in T], chunksize=1)
    A = [r for r in R if r]; B = [r for r in A if r[1] == "stop" or any(h2 > h1 for h1, h2 in r[2])]
    print(f"reuse: {len(T)} programs, accepted {len(A)}, more heap with twice the rounds in {len(B)}, largest heap {max([h for r in A if r[1] != 'stop' for x in r[2] for h in x] + [0])} bytes", flush=True)
    for r in B[:4]: print("  MORE", r[2], r[3], "\n" + r[4][-1500:])
    return len(B)
def main():
    global PROG, PART; bad = 0; os.makedirs(W, exist_ok=True); build(); part = sys.argv[1:2] or ["size", "alive", "end", "huge", "reuse", "leak"]; n = int((sys.argv[2:] + ["0"])[0]); seed = int((sys.argv[3:] + ["1"])[0])
    for f in part:
        if f in ("leak", "reuse"): bad += globals()[f](n, seed); continue
        PART = f; END = f == "end"; PROG = size(n and n // 2 or 60, seed) + alive(n and n // 2 or 60, seed) if END else globals()[f](n, seed)
        with Pool(int(os.environ.get("J", 4))) as p:
            R = p.map(one, range(len(PROG)), chunksize=2); S = [j for j, (g, z) in enumerate(PROG) if z < LEAN and f in ("size", "alive")]; V = [x for l in p.imap(batch, [(f"g{k}", [PROG[j][0].text() for j in S[k:k + 20]]) for k in range(0, len(S), 20)]) for x in l]
        two = [r for r in R if r[1] and ("status -2" in r[1] or r[1] == "memory") and os.environ.get("TWO")]; B = [r for r in R if r[1] and r not in two]; from judge import INS
        X = [j for j, v in zip(S, V) if v is not None and v != "slow" and [v[INS.index(q)] for q in ("[]", "[200, 7, 255, 0, 9]")] != [PROG[j][0].want()[k] for k in (0, 2)] or v is None]
        print(f"{f}: {len(PROG)} programs, longest {max(max(g.L.values()) for g, _ in PROG)}, {len(B)} wrong, excused stops {len(two)}, Lean asked for {len(S)}, against the model {len(X)}" + (f", least memory in bytes {sorted((r[2] or 0) for r in R)}" if END else ""), flush=True); bad += len(B) + len(X)
        for j, w, _ in B[:4]: print("  WRONG", w, PROG[j][0].want(), "\n" + PROG[j][0].text()[-900:])
        for j in X[:4]: print("  MODEL OR LEAN", V[S.index(j)], PROG[j][0].want(), "\n" + PROG[j][0].text()[-900:])
    print("growforms: " + ("WRONG" if bad else "OK")); sys.exit(bad > 0)
if __name__ == "__main__": main()
