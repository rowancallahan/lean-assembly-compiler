#!/usr/bin/env python3
"""frees.py SEED COUNT [ROUNDS] : random programs for a compiler that frees lists (cur.x86 / cur of judge.py): does a list keep its content until its last use, does no block serve two lists, does a loop's memory stay flat?
A program: structures with lists, small helpers (readers, lenders through two defs, makers, writers, one that gives back its argument, exchange, choice in an arm), random defs and random loops over two lists, then a body.  The generator knows which list is used up and
goes against that in 4 % of the uses, so most programs are right and some must be refused.  At the end of every body a few NEW lists are made and filled with other numbers, then every list that is still there is read: a block freed too early or twice shows as another value.
Loops run ROUNDS rounds (200 by default; 64 blocks of 16 MB are there, so a list lost per round uses up the memory: STOP).  Lean says what is right (judge.py).  Lists are `Buf` (bpush, bget, bsize, bset), `Bytes` (put, rd, len, len'), or both in one program.  Exit 1 for a wrong accept or value, and for a STOP with -1: no loop here keeps more than a few lists."""
import collections, os, random, re, subprocess, sys
from multiprocessing import Pool
from judge import H, W, INS, alone, batch, comp
HEAD = """structure O where
  buf : Buf
  cnt : UInt64
structure T where
  pp : Buf
  qq : Buf
def r1 (b : Buf) (i : UInt64) : UInt64 := bget b i + bsize b * 7
def r2 (b : Buf) (i : UInt64) : UInt64 := r1 b i + r1 b (i + 1) * 3
def r3 (o : O) : UInt64 := r2 o.buf o.cnt + o.cnt
def r4 (b c : Buf) : UInt64 := r1 b 0 * 5 + r1 c 0
def ml : Nat → Buf → UInt64 → Buf
  | 0, b, _ => b
  | n + 1, b, a => ml n (bpush b a) (a * 3 + 1)
def mk (a : UInt64) : Buf := ml 3 bnew a
def ap (b : Buf) (v : UInt64) : Buf := bpush b v
def up (b : Buf) (i v : UInt64) : Buf := bset b i (bget b i + v)
def idb (b : Buf) : Buf := b
def ch (b c : Buf) (n : UInt64) : Buf := if n % 2 == 0 then bpush b n else bpush c (n + 1)
def dr (b : Buf) (n : UInt64) : UInt64 := if n % 3 == 0 then bget (bpush b n) 0 else n
def sw (b c : Buf) : Buf × Buf := (bpush c 1, b)
def wo (o : O) (v : UInt64) : O := { o with buf := bpush o.buf v, cnt := o.cnt + 1 }
def fl (a : UInt64) : UInt64 :=
  let x := bpush (bpush (bpush bnew (a + 1000)) (a + 2000)) (a + 3000); let y := bpush (bpush bnew (a + 4000)) (a + 5000); bget x 0 + bget y 1 * 3 + bget x 2 * 5 + bget y 0 * 7
"""
class Gen:
    def __init__(s, r, rounds): s.r = r; s.k = 0; s.rounds = rounds; s.loops = []; s.defs = []; s.bad = r.random() < .3; s.dep = 0; s.bytes = False
    def new(s, c="v"): s.k += 1; return f"{c}{s.k}"
    def one(s, *l): x = s.r.choice(l); return x() if callable(x) else x   # lazy: drawing an alternative uses lists up
    # an environment: W: numbers; B, O, T: lists and structures that are still there
    def pick(s, E, t, use):
        L = E[t]
        if s.bad and use and E["dead" + t] and s.r.random() < .15: return s.r.choice(E["dead" + t])   # used up already: must be refused
        if not L: return None
        x = s.r.choice(L)
        if use: L.remove(x); E["dead" + t].append(x)
        return x
    def w(s, E, d=2):
        s.dep += 1; x = s.w1(E, d if s.dep < 5 else 0); s.dep -= 1; return x
    def b(s, E, d=2):
        s.dep += 1; x = s.b1(E, d if s.dep < 5 else 0); s.dep -= 1; return x
    def w1(s, E, d):
        c = s.r.random()
        if d and c < .30:
            b = s.pick(E, "B", 0)
            if b and s.bytes and s.r.random() < .15: return f"cn (len' {b}) {s.a(E)}"
            if b: return s.one(lambda: f"bget {b} {s.a(E)}", lambda: f"bsize {b}", lambda: f"r1 {b} {s.a(E)}", lambda: f"r2 {b} 0", lambda: f"r4 {b} {s.pick(E, 'B', 0)}", lambda: f"r3 ⟨{b}, 1⟩")
        if d and c < .38:
            o = s.pick(E, "O", 0)
            if o: return s.one(f"r3 {o}", f"{o}.cnt", f"bget {o}.buf 0", f"r1 {o}.buf 1")
        if d and c < .43:
            o = s.pick(E, "T", 0)
            if o: return s.one(f"r4 {o}.pp {o}.qq", f"bget {o}.qq 0")
        if d and c < .50: return s.one(lambda: f"bget ({s.b(E, 1)}) 0", lambda: f"r1 ({s.b(E, 1)}) 1", lambda: f"dr ({s.b(E, 1)}) {s.a(E)}", lambda: f"bsize ({s.b(E, 1)})")   # a list that lives in the expression only
        if d and c < .55: return f"fl {s.a(E)}"
        if d and c < .75: return f"{s.p(E, d - 1)} {s.one('+', '-', '*', '^^^')} {s.p(E, d - 1)}"
        return s.a(E)
    def p(s, E, d): x = s.w(E, d); return f"({x})" if " " in x else x
    def a(s, E): return s.r.choice(E["W"]) if s.r.random() < .75 else str(s.one(0, 1, 2, 3, 5, 77))
    def cond(s, E): return s.one(lambda: f"{s.p(E, 1)} % 2 == 0", lambda: f"{s.p(E, 1)} < {s.p(E, 1)}", lambda: f"{s.a(E)} == {s.p(E, 1)}")
    def arms(s, E, f):   # a list used up in one arm is gone behind the `if`, whichever arm runs
        c = s.cond(E); F, G = [{k: list(v) for k, v in E.items()} for _ in "ab"]; x = f(F); y = f(G)
        for t in "BOT": E[t][:] = [v for v in E[t] if v in F[t] and v in G[t]]; E["dead" + t] = list(dict.fromkeys(F["dead" + t] + G["dead" + t]))
        return c, x, y
    def b1(s, E, d):
        c = s.r.random()
        if d == 0 or c < .22:
            v = s.pick(E, "B", 1)
            if v: return v
            return s.one(lambda: "bnew", lambda: f"mk {s.a(E)}", lambda: f"bpush bnew {s.a(E)}")
        q = lambda: (lambda x: f"({x})" if " " in x else x)(s.b(E, d - 1))
        if c < .40: return f"bpush {q()} {s.p(E, 1)}"
        if c < .48: return f"bpush {q()} {s.a(E)}" if s.bytes else f"bset {q()} {s.a(E)} {s.p(E, 1)}"   # a list of bytes has no bset
        if c < .54: return f"mk {s.p(E, 1)}"
        if c < .60: return s.one(lambda: f"ap {q()} {s.p(E, 1)}", lambda: f"up {q()} 0 {s.a(E)}")
        if c < .65: return f"idb {q()}"
        if c < .71: return f"ch {q()} {q()} {s.a(E)}"
        if c < .82: x, y, z = s.arms(E, lambda F: s.b(F, d - 1)); return f"if {x} then {y} else {z}"
        if c < .87:
            o = s.pick(E, "O", 1)
            if o: return f"{o}.buf"
        if c < .90:
            o = s.pick(E, "T", 1)
            if o: return s.one(lambda: f"{o}.pp", lambda: f"{o}.qq", lambda: f"ch {o}.pp {o}.qq {s.a(E)}")
        if s.defs and c < .96: return s.call(E, s.r.choice(s.defs))
        return f"ml 4 {q()} {s.a(E)}"
    def o(s, E):
        c = s.r.random(); v = s.pick(E, "O", 1) if c < .5 else None
        if v: return s.one(lambda: f"wo {v} {s.a(E)}", lambda: f"{{ {v} with cnt := {s.a(E)} }}", lambda: f"{{ {v} with buf := bpush {v}.buf {s.a(E)} }}", lambda: v, lambda: f"{{ {v} with buf := mk {s.a(E)} }}")
        return s.one(lambda: f"⟨{s.b(E, 1)}, {s.a(E)}⟩", lambda: f"{{ buf := {s.b(E, 1)}, cnt := {s.a(E)} }}", lambda: f"wo ⟨{s.b(E, 1)}, 1⟩ {s.a(E)}")
    def call(s, E, f):
        n, T, R = f; q = lambda t: (lambda x: f"({x})" if " " in x else x)(s.b(E, 1) if t == "B" else s.a(E)); return f"{n} " + " ".join(q(t) for t in T)
    def lets(s, E, n, sep):
        L = []
        for _ in range(n):
            c = s.r.random(); v = s.new()
            if c < .22: L.append(f"let {v} := {s.w(E)}"); E["W"].append(v)
            elif c < .60: L.append(f"let {v} := {s.b(E)}"); E["B"].append(v)
            elif c < .72: L.append(f"let {v} : O := {s.o(E)}"); E["O"].append(v)
            elif c < .78: L.append(f"let {v} : T := ⟨{s.b(E, 1)}, {s.b(E, 1)}⟩"); E["T"].append(v)
            elif c < .88: x, y = s.b(E, 1), s.b(E, 1); u = s.new(); g = s.one("({}, {})", "sw ({}) ({})").format(x, y); L.append(f"let ({v}, {u}) := {g}"); E["B"] += [v, u]
            elif c < .95 and s.loops:
                n_, T, R = s.r.choice(s.loops); q = lambda x: f"({x})" if " " in x else x; e = f"{n_} {s.one(lambda: 0, lambda: 1, lambda: 2, lambda: 3, lambda: 5, lambda: s.rounds, lambda: s.rounds + 1)} " + " ".join(q(s.b(E, 1)) if t == "B" else s.a(E) for t in T)
                L.append(f"let {v} := {e}"); E["W" if R == "W" else "B"].append(v)
            else: x, y, z = s.arms(E, lambda F: s.w(F, 1)); L.append(f"let {v} := if {x} then {y} else {z}"); E["W"].append(v)
        return sep.join(L)
    def end(s, E):   # new lists first, then everything that is left
        u = [f"r2 {b} 0" for b in E["B"]] + [f"r3 {o}" for o in E["O"]] + [f"r4 {t}.pp {t}.qq" for t in E["T"]] + E["W"][-4:]; s.r.shuffle(u); u = u[:s.r.randint(1, 8)] or ["0"]; a = s.a(E)
        x = s.new("z"); return f"let {x} := fl {a}; " + f"let {x}' := bpush (bpush bnew 91) 92; " + f"{x} + bget {x}' 1 + " + " + ".join(f"({e}) * {i + 2}" for i, e in enumerate(u))
    def env(s, W, B=()): return {"W": list(W), "B": list(B), "O": [], "T": [], "deadB": [], "deadO": [], "deadT": []}
    def loop(s):
        n = s.new("l"); R = s.one("W", "B"); E = s.env(["a"], ["b", "c"]); sep = "; "; st = s.lets(E, s.r.randint(0, 3), sep); q = lambda x: f"({x})" if " " in x else x
        def go(F): x = s.one(*F["B"]) if F["B"] and s.r.random() < .7 else None; [F["B"].remove(x), F["deadB"].append(x)] if x else 0; return (x or q(s.b(F, 1)))
        def self(F): x, y = go(F), go(F); return f"{n} n {x} {y} {q(s.w(F, 1))}"
        if s.r.random() < .4: c, x, y = s.arms(E, self); t = f"if {c} then {x} else {y}"
        else: t = self(E)
        F = s.env(["a"], ["b", "c"]); z = s.end(F) if R == "W" else s.b(F, 1); s.loops.append((n, "BBW", R))
        return f"def {n} : Nat → Buf → Buf → UInt64 → {'UInt64' if R == 'W' else 'Buf'}\n  | 0, b, c, a => {z}\n  | n + 1, b, c, a => {st + '; ' if st else ''}{t}\n"
    def fn(s):
        n = s.new("f"); E = s.env(["a"], ["b", "c"]); t = s.lets(E, s.r.randint(0, 3), "; "); r = s.b(E, 2); s.defs.append((n, "BBW", "B")); return f"def {n} (b c : Buf) (a : UInt64) : Buf :=\n  {t + '; ' if t else ''}{r}\n"
    def program(s):
        D = [s.r.choice([s.loop, s.fn])() for _ in range(s.r.randint(0, 3))]; E = s.env(["a", "b"]); t = s.lets(E, s.r.randint(3, 9), "\n  "); e = s.end(E)
        return HEAD + "".join(D) + f"def g (a b : UInt64) : UInt64 :=\n  {t}\n  {e}\ndef m (i : List UInt8) : List UInt8 :=\n  let r := g (rd i 0) (rd i 1); put (put (put [] r) (r >>> 8)) (r >>> 16)\n"
NAMES = "O T r1 r2 r3 r4 ml mk ap up idb ch dr sw wo fl buf cnt pp qq".split()
def other(t):
    """the same program with lists of the other kind: `Bytes`, put, rd, len; every name of its own gets an L"""
    t = re.sub(r"bset b i \(bget b i \+ v\)", "bpush b (bget b i + v)", t); t = re.sub(rf"\b({'|'.join(NAMES)}|[lfvz][0-9]+'?)(?![\w'])", lambda m: m[1].rstrip("'") + "L" + "'" * m[1].endswith("'"), t); t = t.replace("bpush bnew ", "put [] ").replace("bnew", "(emp 0)")
    for a, b in (("Buf", "Bytes"), ("bpush", "put"), ("bget", "rd"), ("bsize", "len")): t = re.sub(rf"\b{a}\b", b, t)
    return t
EMP = "def emp (a : UInt64) : Bytes := []\ndef cn : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => cn n (a + 3)\n"
def program(r, rounds):
    """a third with lists of words, a third with lists of bytes, a third with both, their statements mixed"""
    k = r.randrange(3); A, B = Gen(r, rounds), Gen(r, rounds); B.bytes = True; D = "def g (a b : UInt64) : UInt64 :=\n  "; M = "\ndef m ("; ta, tb = A.program(), other(B.program())
    if k == 0: return ta
    if k == 1: return EMP + tb
    (ha, ga), (hb, gb) = [t.split(D) for t in (ta, tb)]; ga, tail = ga.split(M); gb, _ = gb.split(M); x, y = ga.split("\n  "), gb.split("\n  "); L = []; ea, eb = x.pop(), y.pop()
    while x or y: q = x if x and (not y or r.random() < len(x) / (len(x) + len(y))) else y; L.append(q.pop(0))
    pa, va = ea.rsplit("; ", 1); pb, vb = eb.rsplit("; ", 1); return EMP + ha + hb + D + "\n  ".join(L + [pa + "; " + pb + f"; ({va}) * 13 + ({vb})"]) + M + tail
def run(c, MB=1024):
    """the values on the five inputs; `stop` where the work memory is used up"""
    o = []; f = f"{W}/v{os.getpid()}"; open(f + "c", "wb").write(c)
    for i in INS:
        open(f + "i", "wb").write(bytes(eval(i))); open(f + "o", "wb").close()
        try: e = subprocess.run([H + "/nanorun", f + "c", f + "i", f + "o", str(MB)], capture_output=True, text=True, timeout=60).stderr
        except subprocess.TimeoutExpired: e = ""
        a = re.search(r"a0 = (-?\d+)", e); a = int(a[1]) if a else None   # None: it crashed or runs for ever, never right
        o.append(["crash", e[-200:]] if a not in (0, 1, -1, -2) else f"stop {a}" if a < 0 else list(open(f + "o", "rb").read()))
    return o
if os.environ.get("COMP"):   # another compiler: a native program, source on stdin, RISC-V code on stdout (freecontrol.py)
    def comp(t): r = subprocess.run([os.environ["COMP"]], input=t.encode(), capture_output=True); assert r.returncode in (0, 1), r; return r.stdout
def one(t): c = comp(t); return run(c) if c else None
def make(a): return program(random.Random(f"{a[0]}/{a[1]}"), a[2])
def test(P, names, show=int(os.environ.get("SHOW", 8))):
    J = int(os.environ.get("J", 4))
    with Pool(J) as p:
        N = p.map(one, P, chunksize=10); I = [i for i, n in enumerate(N) if n]; L = [x for l in p.imap(batch, [(k, [P[i] for i in I[k:k + 50]]) for k in range(0, len(I), 50)]) for x in l]; stop = []; bad = []; slow = 0
        for i, l in zip(I, L):
            if "stop -1" in N[i]: stop.append(i)
            if l == "slow": slow += 1; continue
            if l is None or any(x != y for x, y in zip(N[i], l) if not isinstance(x, str)): bad.append(i)
        A = [(i, a) for i, a in zip(bad, p.map(alone, [P[i] for i in bad])) if a[0] is None or a[0] == "slow" or any(x != y for x, y in zip(N[i], a[0]) if not isinstance(x, str))]
    assert I or len(P) < 100, "no program is accepted: this tests nothing"
    print(f"frees: {len(P)} programs, accepted {len(I)}, wrong {len(A)}, stopped for lack of memory {len(stop)}, no answer from Lean {slow}", flush=True)
    for i, a in A[:show]: print("  WRONG", names[i], N[i][:3], a[0] or re.findall(r"error[^\n]*", a[1])[:1], "\n" + P[i][P[i].index("bget y 0 * 7") + 13 if "bget y 0 * 7" in P[i] else 0:])
    for i in stop[:show]: print("  STOP", names[i], N[i][:2], "\n" + P[i][P[i].index("bget y 0 * 7") + 13 if "bget y 0 * 7" in P[i] else 0:])
    return len(A), stop
if __name__ == "__main__":
    os.makedirs(W, exist_ok=True); seed, n = map(int, sys.argv[1:3]); rounds = int(sys.argv[3]) if sys.argv[3:] else 200; K = [(seed, i, rounds) for i in range(n)]; bad, stop = test([make(k) for k in K], K); sys.exit(bad > 0 or len(stop) > 0)
