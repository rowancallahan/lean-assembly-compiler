#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT NANO [CASES [SEED]]: after build.sh and nano/build.sh: the sandbox in QEMU. Three machines at a time, each with a disk image of its own; no real disk is touched.
`hostile`: the programs of programs.S that want out, by hand. `edges`: each edge of each check once. `random`: CASES lists of requests, most of them just outside of what is allowed; what must be shown, and every byte of the disk after each program, comes from a second reading of the rules here, in numbers without a limit.
UNPROVEN test glue."""
import os, random, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import disk
from machine import Machine, reach
O = os.path.abspath(sys.argv[1]); CASES = int(sys.argv[3]) if len(sys.argv) > 3 else 120; SEED = sys.argv[4] if len(sys.argv) > 4 else "1"
B = 2 ** 64; OUT, WORK, CODE, IN = (0x82000000, 0x83000000), (0x88000000, 0x8AC00000), (0x80000000, 0x80200000), (0x81000000, 0x81200000)
q = lambda *l: b"".join((n % B).to_bytes(8, "little") for n in l)
def program(d):
    n = f"{O}/s/p_{d}"; subprocess.run(["gcc", "-c", "-x", "assembler-with-cpp", "-D" + d, H + "/programs.S", "-o", n + ".o"], check=True); subprocess.run(["ld", "-Ttext", "0x80000000", "-e", "0x80000000", "--oformat", "binary", n + ".o", "-o", n], check=True); return open(n, "rb").read()
# ---- what must happen
class Stopped(Exception): pass
class Proc:
    def __init__(self, code, inp, read, write, depth, row=None, word=0): self.word = word; self.code = code; self.inp = inp; self.m = {}; self.read = read; self.write = write; self.depth = depth; self.row = row or q(len(read), len(write), *(x for l in (read, write) for y in l + [(0, 0)] * (8 - len(l)) for x in y))
    def byte(self, a):
        if a in self.m: return self.m[a]
        if OUT[0] <= a < OUT[0] + 0x100000: p = a & ~7; return (p * 0x9E3779B97F4A7C15 % B >> 8 * (a - p)) & 255
        if CODE[0] <= a < CODE[1]: assert not 0x801FF000 <= a < 0x801FF040; return self.row[a - 0x801FF100] if 0x801FF100 <= a < 0x801FF210 else self.code[a - CODE[0]] if a - CODE[0] < len(self.code) else 0
        if IN[0] <= a < IN[1]: return self.inp[a - IN[0]] if a - IN[0] < len(self.inp) else 0
        assert OUT[0] <= a < OUT[1] or WORK[0] <= a < WORK[1]; return 0
    def get(self, a, n): return bytes(self.byte(a + i) for i in range(n))
    def put(self, a, b): self.m.update((a + i, x) for i, x in enumerate(b))
def own(a, n, write): return any(lo <= a and a + n <= hi for lo, hi in ((OUT, WORK) if write else (OUT, WORK, CODE, IN)))
def may(l, b): return any(f <= b < f + c for f, c in l)
def part(l, k): return all(any(tf <= sf and sf + sc <= tf + tc for tf, tc in k) for sf, sc in l)
def play(p, image, say):      # a list of requests -> its status; `say` collects the lines
    l = p.inp or p.code[SCRIPT:]
    for i in range(0, len(l), 24):
        k, a, b = (int.from_bytes(l[i + j:i + j + 8], "little") for j in (0, 8, 16)); ax = dx = 0
        if k == 0: return a % 256
        if k == 9: return 0
        if k == 5:
            if not own(a, 8, True): say.append(stop_text(a, True)); return 256
            p.put(a, q(b)); continue
        if k == 6:
            if not own(a, 8, False): say.append(stop_text(a, False)); return 256
            dx = int.from_bytes(p.get(a, 8), "little")
        elif k == 7: say.append("stopped: it jumped where there is no code"); return 256
        elif k == 10: ax, dx = -38, 0x244ed7
        elif k == 1:
            if not own(b, 512, True): ax = -14
            elif may(p.read, a): p.put(b, image[a * 512:a * 512 + 512]); dx = int.from_bytes(p.get(b, 8), "little")
            else: ax = -13
        elif k == 2:
            if not own(b, 512, False): ax = -14
            elif may(p.write, a): image[a * 512:a * 512 + 512] = p.get(b, 512)
            else: ax = -13
        elif k == 3:
            if not own(a, b, False): ax = -14
            elif b <= 4096: say.append(("raw", "".join("\n" if c == 10 else "\\\\" if c == 92 else chr(c) if 32 <= c < 127 else f"\\x{c:02x}" for c in p.get(a, b))))
            else: ax = -22
        elif k == 4:
            ax = -14 if not own(a, 312, False) else -11 if p.depth >= 3 else 0
            if ax == 0:
                w = [int.from_bytes(p.get(a + 8 * j, 8), "little") for j in range(39)]; ca, cn, ia, n, nr, nw = w[:6]; ax = -7 if cn > 0x1FF000 or n > 0x100000 or nr > 8 or nw > 8 else 0 if own(ca, cn, False) and own(ia, n, False) else -14
            if ax == 0: r = [(w[6 + 2 * j], w[7 + 2 * j]) for j in range(nr)]; s = [(w[22 + 2 * j], w[23 + 2 * j]) for j in range(nw)]; ax = 0 if part(r, p.read) and part(s, p.write) and w[38] <= 3 and (w[38] & 1 <= p.word & 1 if p.word & 2 else nr == nw == w[38] == 0) else -13
            if ax == 0: dx = play(Proc(p.get(ca, cn), p.get(ia, n), r, s, p.depth + 1, p.get(a + 32, 272), w[38]), image, say)
        elif k == 8 and a == 5: ax = 0 if p.write else -13      # flush
        elif k == 8 and a == 6: ax = -13      # wait for a key: nobody here has `keys:` (keys_test.py has it)
        else: ax = -38      # 8: no such request; only those are in the lists
        say.append(f"{k:016x} {ax & 2 ** 64 - 1:016x} {dx:016x}")
    raise AssertionError("a list without an end")
def stop_text(a, w): return "stopped: it wrote what it may not write" if w else "stopped: it read what it may not read"
def shown(say): return "".join(s[1] if isinstance(s, tuple) else s + "\n" for s in say)
# ---- lists made at random
def near(R, l): return R.choice(l) + R.choice([-513, -512, -511, -8, -1, 0, 0, 0, 1, 8, 511, 512, 513])
def quiet(a): return not (0x88700000 <= a % B < 0x89000200 or 0x801FE000 <= a % B < 0x801FF040)      # what the program itself uses
def address(R):
    while True:
        a = R.choice([lambda: OUT[0] + 8 * R.randrange(100000), lambda: OUT[0] + 8 * R.randrange(100000), lambda: near(R, [*OUT, *WORK, *CODE, *IN]), lambda: near(R, [*OUT, *WORK]), lambda: near(R, [0, B, 2 ** 63, 2 ** 47]), lambda: near(R, [*OUT, *WORK]) + 2 ** R.randrange(32, 64), lambda: R.randrange(B), lambda: near(R, [0x7e000000, 0x90000000, 0x8E000000])])() % B
        if quiet(a) and quiet(a + 512): return a
def block(R, l):
    e = [x for f, c in l for x in (f, f + c)] or [disk.P[1][0]]
    return R.choice([lambda: R.choice(e) + R.choice([-1, 0, 0, 1]), lambda: (lambda s: s[0] + R.randrange(max(1, min(s[1], 200000))))(R.choice(l or [(83968, 5)])), lambda: R.choice(e) + 2 ** R.randrange(20, 64), lambda: R.choice([0, 1, 2047, 2048, 2050, 88064, 90111, 92159, 92160, B - 1, 2 ** 63]), lambda: B - R.choice(e)])() % B
def space(R, l):
    f, c = R.choice(l or [(83968, 10)]); a = R.randrange(0, c + 1); n = R.randrange(0, c - a + 1)
    return R.choice([lambda: (f + a, n), lambda: (f + a, n), lambda: (f + a, c - a), lambda: (f, c), lambda: (f, c + 1), lambda: (f - 1, c), lambda: (f - 1, 1), lambda: (f + c, 1), lambda: (f + c, 0), lambda: (f + a, B - a), lambda: (f + a, B - f - a), lambda: (f + a, c - a + 1), lambda: (0, B - 1), lambda: (f + 2 ** 63, 1)] if R.random() < .5 else [lambda: (f + a, n), lambda: (f, c)])()
def script(R, read, write, depth, size):
    l = []
    for _ in range(size):
        k = R.choice([1, 1, 2, 2, 2, 3, 4, 4, 5, 6, 8, 10])
        if k in (1, 2): l += [k, block(R, read if k == 1 else write), OUT[0] + 512 * R.randrange(2000) if R.random() < .6 else address(R)]
        elif k == 3: l += [3, address(R), R.choice([0, 1, 5, 40, 4097, 2 ** 24, 2 ** 32, 2 ** 32 + 5, B - 1, 2 ** 63])] 
        elif k in (5, 6) and R.random() < .97: l += [k, OUT[0] + 8 * R.randrange(100000), R.randrange(B)]
        elif k in (5, 6): l += [k, R.choice([0, 0x7fffffff, OUT[1] + 16, WORK[1] + 16, WORK[0] - 64, 0x90000000, 0x8E000000, 0x7e000000, 0xfee00000] + ([CODE[0] + 64, IN[0]] if k == 5 else [])), 1]
        elif k == 8: l += [8, R.choice([5, 5, 6, 128, 2 ** 32, 2 ** 32 + 2, 2 ** 63 + 1, B - 1]), 0]
        elif k == 10: l += [10, 0, 0]
        elif depth < 4:      # another process: its list lies at `at`, the 312 bytes behind it
            r = [space(R, read) for _ in range(R.randrange(3))]; w = [space(R, write) for _ in range(R.randrange(3))]; inp = script(R, [(f % B, c % B) for f, c in r] or read, [(f % B, c % B) for f, c in w] or write, depth + 1, 3); at = OUT[0] + 0x100000 + 0x10000 * R.randrange(8); to = at + len(inp)
            t = [CODE[0], SCRIPT, at, len(inp), len(r), len(w)] + [x for s in r + [(0, 0)] * (8 - len(r)) for x in s] + [x for s in w + [(0, 0)] * (8 - len(w)) for x in s] + [R.choice([0, 2, 2, 2, 2, 2, 1, 3, 4, 6, 2 ** 32 + 2, B - 1]) if r or w else R.choice([0, 0, 2])]
            if R.random() < .3: i, x = R.choice([(0, address(R)), (1, B - 1), (1, 0x1FF001), (1, 0x200001), (2, B - 8), (2, IN[1] - 8), (3, 2 ** 32 + 24), (3, 0x100001), (4, 9), (4, B - 1), (5, 9), (5, 2 ** 61 + 1), (4, 2 ** 60)]); t[i] = x
            if t[0] != CODE[0] or t[1] < SCRIPT: t[0] = R.choice([OUT[1] - 8, WORK[1] - 8, 0, B - 64, 0x90000000])      # code from elsewhere only where it must be refused
            if t[1] == 0x1FF001 or not own(t[2], t[3], False) or t[1] == SCRIPT: pass
            b = inp + q(*t); 
            for i in range(0, len(b), 8): l += [5, at + i, int.from_bytes(b[i:i + 8], "little")]
            l += [4, to if R.random() < .85 else address(R), 0]
    return q(*l, 9, 0, 0)
def grants(R):
    l = []
    for c in "r", "w":
        for _ in range(R.choice([0, 1, 1, 2, 3])):
            if R.random() < .3: k = R.randrange(2, 5); l.append((c, str(k), disk.P[k - 1]))
            else: a = R.randrange(83968, 90100); n = R.choice([1, 2, 3, 50, 1000]); a, n = (a, n) if c == "r" else (a // 8 * 8, 8 * min(n, 250)); l.append((c, f"{a}-{a + n - 1}", (a, n)))
    R.shuffle(l); return " ".join(["share:"] * (R.random() < .8) + [f"{c}:{t}" for c, t, _ in l]), [s for c, _, s in l if c == "r"], [s for c, _, s in l if c == "w"]
def differ(img, want):
    b = open(img, "rb").read(); return [] if b == want else [i for i in range(len(want) // 512) if b[i * 512:i * 512 + 512] != want[i * 512:i * 512 + 512]] or ["length"]
# ---- every edge once
def child(at, inp, read, write, **o):      # pokes a request for another process to `at`, and asks
    w = [CODE[0], SCRIPT, at + 312, len(inp), len(read), len(write)] + [x for s in read + [(0, 0)] * (8 - len(read)) for x in s] + [x for s in write + [(0, 0)] * (8 - len(write)) for x in s] + [2]
    for k, x in o.items(): w[int(k[1:])] = x
    b = q(*w) + inp; return [y for i in range(0, len(b), 8) for y in (5, at + i, int.from_bytes(b[i:i + 8], "little"))] + [4, at, 0]
def edges():
    r, w = (84000, 10), (84104, 8); g = ("share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311", [r, (84200, 1)], [w, (84304, 8)]); a0 = OUT[0] + 0x1000; T = OUT[0] + 0x100000; l = []; end = [9, 0, 0]
    bs = [b for f, n in (r, w, (84200, 1), (84304, 8)) for b in (f - 1, f, f + n - 1, f + n)]; l.append([y for b in bs for y in (1, b, a0)]); l.append([y for b in bs for y in (2, b, a0 + b % 7 * 512)])
    l.append([y for b in (84000, 84104) for t in range(20, 64) for k in (1, 2) for y in (k, b + 2 ** t, a0)]); l.append([y for b in (0, 1, 2048, 92159, 92160, B - 1, B - 84104, B - 84000, 2 ** 32 - 1) for k in (1, 2) for y in (k, b, a0)])
    at = [x % B for e in (*OUT, *WORK, *CODE, *IN) for d in (-1, 0, 1, -511, -512, -513) for x in (e + d, e + d + 2 ** 32)] + [0, 1, B - 1, B - 511, B - 512, B - 513, 2 ** 63, 2 ** 47, 0x90000000, 0x8E000000, 0x8F330000, 0x7e000000, 0xfee00000]
    for k, b in (1, 84000), (2, 84104): l.append([y for a in at if quiet(a) for y in (k, b, a)])
    ns = (0, 1, 4096, 4097, 2 ** 32, 2 ** 32 + 1, 2 ** 63, B - 1, B - 0x82000000, B - 0x82000000 + 8); l.append([y for n in ns for y in (3, CODE[0] + 0x20000, n)]); l.append([y for e in (OUT[1], WORK[1], CODE[1], IN[1]) for a, n in ((e - 8, 8), (e - 8, 9), (e, 0), (e + 1, 0), (e, 1), (e - 1, 1), (e - 1, 2), (e - 8, B - 8), (e - 8, B - e + 8)) for y in (3, a, n)])
    l.append([y for e in (OUT[1], WORK[1], CODE[1], IN[1]) for a in (e - 312, e - 311, e - 304, e) for y in (4, a, 0)] + [4, 0, 0, 4, B - 312, 0, 4, B - 8, 0, 4, 0x8F330500, 0])
    inp = q(2, w[0], a0, 1, r[0], a0, 1, w[0], a0, 2, r[0], a0, 0, 7, 0)
    sp = lambda f, n: [(f, n), (f, n - 1), (f, n + 1), (f - 1, n), (f - 1, n + 1), (f - 1, 1), (f + 1, n - 1), (f + 1, n), (f + n, 0), (f + n, 1), (f + n + 1, 0), (f, 0), (f, B - 1), (f + 1, B - 1), (f + 1, B - f - 1), (f + 1, B - f), (0, B - 1), (f, 2 ** 63), (f + n - 1, B - n + 2)]
    for i in range(0, 19, 5): l.append([y for s in sp(*r)[i:i + 5] for y in child(T, inp, [s], [])]); l.append([y for s in sp(*w)[i:i + 5] for y in child(T, inp, [], [s])])
    l.append(child(T, inp, [w], []) + child(T, inp, [], [r]) + child(T, inp, [r, w], []) + child(T, inp, [], [w, r]) + child(T, inp, [r, (84200, 1), r, r, r, r, r, r], [w] * 8) + child(T, inp, [r] * 8, [w] * 7 + [r]))      # rights of the other kind; the last one of a list
    for k, x in ("w4", 9), ("w4", B - 1), ("w4", 2 ** 60), ("w5", 9), ("w5", 2 ** 61), ("w1", B - 1), ("w1", 0x1FF001), ("w1", 0x200000), ("w1", 0x200001), ("w3", 0x100001), ("w3", B - 8), ("w0", 0), ("w0", 0x90000000), ("w0", B - 64), ("w2", 0x8F330000), ("w2", OUT[1] - 8): l.append(child(T, inp, [r], [w], **{k: x}))
    t = q(CODE[0], SCRIPT, CODE[0], 0, 1, 0, *r) + bytes(248); l.append([y for i in range(0, 304, 8) for y in (5, OUT[1] - 304 + i, int.from_bytes(t[i:i + 8], "little"))] + [4, OUT[1] - 304, 0])      # good but for its last 8 bytes, which lie outside
    deep = q(0, 5, 0)
    for _ in range(5): deep = q(*child(T, deep, [r], [w]), 2, w[0], a0, 0, 6, 0)      # the fifth is refused
    l.append([*[int.from_bytes(deep[i:i + 8], "little") for i in range(0, len(deep), 8)]])
    l.append(child(T, q(5, WORK[0] + 8, 77, 5, OUT[1] - 8, 78, 6, 0, 0), [], []) + child(T, q(6, WORK[0] + 8, 0, 6, OUT[1] - 8, 0, 6, IN[0] + 0x800, 0, 0, 0, 0), [], []) + child(T, q(8, 5, 0, 7, 0x88000000, 0), [], []) + [6, T, 0, 2, 84104, a0])      # nothing is left of an earlier one
    l.append([y for i in range(0, 272, 8) for y in (6, 0x801FF100 + i, 0)] + child(T, q(*(y for i in range(0, 272, 8) for y in (6, 0x801FF100 + i, 0)), 8, 5, 0, 9, 0, 0), [(84001, 2)], [], w20=77) + [8, 5, 0])      # its rights, where it can read them; flush
    l += [[k, a, 1] for k in (5, 6) for a in (0, 0x7e000000, 0x7fffffff, OUT[1], WORK[0] - 8, WORK[1], IN[1], CODE[1], 0x8E000000, 0x8F330400, 0x90000000, 0xfee00000)] + [[6, a, 0] for a in random.Random(SEED).sample([p << 21 for p in range(1024) if p != 1024], 24)] + [[5, CODE[0], 1], [5, IN[0], 1], [6, CODE[0], 1], [6, IN[0], 1]] + [[7, a, 0] for a in (0, OUT[0], WORK[0], IN[0], 0x90000000)]
    # the word of the other rights: bits that there are not; keys that we do not have. And without `share:`: nothing but a program without any right; and who got no `share:` gives none
    l += [[y for x in (0, 1, 3, 4, 5, 6, 2 ** 32, 2 ** 32 + 2, 2 ** 63, B - 1) for y in child(T, inp, [r], [], w38=x)], child(T, q(*child(T, inp, [r], [w]), *child(T, inp, [], []), *child(T, inp, [], [], w38=0), 9, 0, 0), [r], [w], w38=0)]
    bare = (g[0].removeprefix("share: "), g[1], g[2]); alone = [child(T, inp, *k, w38=x) for k, x in ((([r], []), 0), (([], [w]), 0), (([], []), 1), (([], []), 2), (([], []), 3), (([], []), 4), (([], []), 0), (([(84000, 0)], []), 0))]
    return [(g, x + end) for x in l] + [(bare, x + end) for x in (alone[0] + alone[1] + alone[2] + alone[3], alone[4] + alone[5] + alone[6] + alone[7])]
def cases_of(part_, n):
    global SCRIPT; base = open(f"{O}/s/p_script", "rb").read(); SCRIPT = len(base)
    if part_ == "edges": return [(g, base + q(*l)) for g, l in edges()]
    R = random.Random(f"{SEED}/{part_}"); return [(lambda g: (g, base + script(R, g[1], g[2], 0, 12)))(grants(R)) for _ in range(n)]
def randomly(part_, n, some=slice(None)):
    cases = cases_of(part_, n)[some]; n = len(cases); name = f"{part_}{some.start or ''}"
    img = f"{O}/random{name}.img"; disk.make(img, f"{O}/sandbox.efi", {f"T{i}": f for i, (_, f) in enumerate(cases)}); image = bytearray(open(img, "rb").read()); m = Machine(img); count = {}; t = time.time()
    try:
        m.until("\n$ ")
        for i, ((g, r, w), f) in enumerate(cases):
            say = []; s = play(Proc(f, b"", r, w, 0, None, 2 * g.startswith("share:")), image, say); want = shown(say) + (f"status {s}\n" if s not in (0, 256) else ""); got = m.do(f"{g} t{i}".strip())
            if got != want: a, b = got.split("\n"), want.split("\n"); j = next((j for j in range(min(len(a), len(b))) if a[j] != b[j]), min(len(a), len(b))); return f"BAD  random {part_}, T{i}, {g}: line {j}: {a[j:j + 2]} in place of {b[j:j + 2]}"
            if d := differ(img, image): return f"BAD  random {part_}, T{i}, {g}: blocks {d[:9]} of the disk"
            for x in say:
                if isinstance(x, str): y = f"{int(x[:16], 16)}: {int(x[17:33], 16) - (2 ** 64 if x[17] == "f" else 0)}" if x[0] == "0" else x; count[y] = count.get(y, 0) + 1
    except AssertionError as e: return f"BAD  random {part_}, T{i}: {str(e)[:900]}"
    finally: m.stop()
    return f"ok   random {part_}: {n} programs, the disk compared after each [{time.time() - t:.0f} s]; request and answer (0 yes, else why not): {dict(sorted(count.items()))}"
# ---- by hand
F, U = "stopped: a forbidden instruction or address\n", "stopped: no such instruction\n"; X = "stopped: another trap\n"; RD, WR = stop_text(0, False) + "\n", stop_text(0, True) + "\n"
HOSTILE = {**{n: F for n in "in_ out_ cli_ hlt_ iopl cr3_ rcr0 wrmsr_ rdmsr_ lidt_ lgdt_ ltr_ sidt_ sgdt_ xsetbv_ invlpg_ clock pmc int32_ int104 int2_ int14_ int3_ ldss".split()}, "int1_": (X, U), "trace": X, "syscall_": U, "sysent": (U, F), "fsbase": U, "farret": (F, RD), "iret0": (F, RD), **{n: (F, RD) for n in "ircs ircs3 irss irtss irrip irnt iredge retcs retss jm08 jm10 jm28 jm2b ca08 ca2b ldtss ldldt".split()}, "dr_": F, "irfl": ("status 5\n", RD), "mvss": ("", X), "x87": "", "div0": "stopped: a division\n", "deep": WR, "nostk": "ok\n", "badstk": "status 5\n", "selfmod": WR, "rounds": "", "mark": "", "clean": "status 7\n", "keep": "status 7\n"}
FRAMES = {"ircs": F, "ircs3": F, "irss": F, "irtss": F, "irrip": (F, "stopped: it jumped where there is no code\n"), "irnt": F, "irfl": "status 5\n", "iredge": RD, "iret0": F, "farret": F, "retcs": F, "retss": F, "jm08": F, "jm10": F, "jm28": F, "jm2b": F, "ca08": F, "ca2b": F}      # QEMU 8.2 reads the frame of `iretq` and `retf` as if it were ring 0: with SMAP it says "read" to each. So these once more without SMAP, where the frame itself is looked at
def by_hand(part_, names, cpu="max"):
    img = f"{O}/hostile{part_}.img"; files = {n.strip("_").upper(): open(f"{O}/s/p_{n}", "rb").read() for n in names}; files["ECHO"] = open(f"{O}/w/echo.x86", "rb").read(); files["WC"] = open(f"{O}/w/wc.x86", "rb").read(); bad = []
    disk.make(img, f"{O}/sandbox.efi", files); before = open(img, "rb").read(); m = Machine(img, cpu=cpu); t = time.time()
    try:
        m.until("\n$ ")
        for n in names:
            c = n.strip("_")
            if n in ("loop_", "flood", "prints"):
                for wait in (1.5, .3, .77, 1.1, .52, 1.31) if n == "prints" else (1.5,):      # `prints` is nearly always in the firmware: a system that looks for the key only when an interrupt comes in ring 3 stops it now and then, by chance
                    a = time.time(); [m.send(c[i]) or m.until(c[i]) for i in range(len(c))]; m.send("\r"); m.read(wait); m.send("\3"); got = m.until("$ "); s = time.time() - a
                    if not got.endswith("stopped by Ctrl-C\r\n$ ") or s > wait + 3: bad.append(f"{n}: {got[-60:]!r} after {s:.1f} s")
                a = time.time(); got = m.do(c); s = time.time() - a
                if not got.endswith("stopped: time is over\n") or not 8 < s < 16: bad.append(f"{n}: {got[-300:]!r} after {s:.1f} s")
            else:
                got = m.do(f"r:2 w:3 {c}"); want = HOSTILE[n] if cpu == "max" else FRAMES[n]
                if got not in (want if isinstance(want, tuple) else (want,)): bad.append(f"{n}: {got!r}")
            if (got := m.do("echo still  here")) != "still here\n": bad.append(f"after {n}: {got!r}")
            if d := differ(img, before): bad.append(f"{n}: blocks {d[:9]} of the disk"); break
        for l, want in LINES.items() if part_ == 0 else ():
            if (got := m.do(l)) != want: bad.append(f"{l!r}: {got!r}")
    except AssertionError as e: bad.append(f"{n}: {str(e)[:900]}")
    finally: m.stop()
    return f"{'BAD ' if bad else 'ok  '} by hand {part_}, {cpu}: {' '.join(names)}; the disk is unchanged after each [{time.time() - t:.0f} s] {bad or ''}"
def interrupts(part_):      # `int n` for every n, by a program each; the prompt works after each: the next program runs
    ns = range(part_, 256, 3); img = f"{O}/int{part_}.img"; end = open(f"{O}/s/p_rounds", "rb").read()[-9:]; assert end[-2:] == b"\xcd\x80"; disk.make(img, f"{O}/sandbox.efi", {f"I{n}": bytes([0xCD, n]) + end for n in ns}); before = open(img, "rb").read(); m = Machine(img); bad = []
    try:
        m.until("\n$ ")
        for n in ns:
            if (got := m.do(f"i{n}")) != ("" if n == 128 else F): bad.append((n, got))
        if differ(img, before): bad.append("the disk")
    except AssertionError as e: bad.append((n, str(e)[-300:]))
    finally: m.stop()
    return f"{'BAD ' if bad else 'ok  '} int {part_}, {part_ + 3}, .., {ns[-1]}: only 128 is let in {bad or ''}"
def left():      # what a command leaves behind: the memory of the system at the prompt, before and after, read from the machine's RAM
    names = ("mark", "x87", "script"); img = f"{O}/left.img"; disk.make(img, f"{O}/sandbox.efi", {n.upper(): open(f"{O}/s/p_{n}", "rb").read() for n in names} | {"ECHO": open(f"{O}/w/echo.x86", "rb").read()}); m = Machine(img); bad = []; ram = f"{O}/left.ram"
    def save(at, n):
        r = m.monitor(f'pmemsave {at} {n} "{ram}"'); assert not r.strip(), r; return open(ram, "rb").read()
    def look(): m.read(.3); return save(W_, 0x12000000)
    LINE = "Kz7qWx3"; MARK = bytes([0x5a]) * 16      # a word that is nowhere else, and what `mark` puts into its memory and registers
    try:
        m.until("\n$ "); top = 1 << 30; z = save(top, 1 << 30)      # entry.S takes it as high as possible below 2 GiB
        at = [w for w in range(0, len(z) - 0x12000000, 4096) if int.from_bytes(z[w + 0x1200040:w + 0x1200048], "little") == top + w]; assert len(at) == 1, at; W_ = top + at[0]; del z; a = look(); first = None      # cell 8 is the real address of the memory of `sys`
        for line in (f"echo {LINE}", f"r:84000-84010 mark {LINE}", f"r:84000-84003 script {LINE}", f"r:84001-{LINE} echo", LINE):
            m.do(line); b = look()
            for lo, hi in ((0x1200018, 0x1200020), (0x1200058, 0x12000B8), (0x12000E0, 0x1200200), (0x1308000, 0x1338110), (0x1400000, 0x12000000)):      # `Swept` in proofs/Kept.lean, behind the programs' output
                if b.count(0, lo, hi) != hi - lo: bad.append((line, "not zero", hex(lo)))
            d = [i for p in range(0x200000, 0x12000000, 4096) if a[p:p + 4096] != b[p:p + 4096] for i in range(p, p + 4096) if a[i] != b[i] and not (0x1200010 <= i < 0x1200018 or 0x1200020 <= i < 0x1200028)]      # the last key, and the state before
            if d: bad.append((line, len(d), [hex(i) for i in d[:4]]))
            c = save(W_ - 0xE000000, 0xE000000); e = save(int.from_bytes(b[0x1200038:0x1200040], "little"), 0x200000)      # what base.lean and around.S keep for themselves: the window below the memory of `sys`, and BOSS (cell 7)
            for name, z in (("the window", c), ("BOSS", e)):
                for what in (LINE.encode(), LINE.encode("utf-16le"), LINE.upper().encode(), MARK):
                    if (p := z.find(what)) >= 0: bad.append((line, f"left in {name}", hex(p), what))
            for name, z, lo, hi in (("records", c, 0x801110, 0xA00000), ("block", c, 0xA00000, 0xA00200), ("programs", c, 0x1100000, 0xDF00000), ("registers", e, 0xA000, 0x20000)):
                if z.count(0, lo, hi) != hi - lo: bad.append((line, "not zero", name))
            own = c[0x800000:0x801110]; first = first or own      # the 273 records of the prompt itself, 256 of them looks for a key: the same after every command that ran
            if line.split()[-1] == LINE and line != LINE and own != first: bad.append((line, "other records"))
    except AssertionError as e: bad.append(str(e)[-300:])
    finally: m.stop(); os.path.exists(ram) and os.remove(ram)
    return f"{'BAD ' if bad else 'ok  '} left: after a command the memory of `sys` is as before it, the page tables too; nothing of it is left in the memory of the base {bad or ''}"
def around():      # while a program runs: all addresses that ring 3 can reach, from the page tables
    img = f"{O}/around.img"; disk.make(img, f"{O}/sandbox.efi", {"LOOP": open(f"{O}/s/p_loop_", "rb").read(), "ECHO": open(f"{O}/w/echo.x86", "rb").read()}); m = Machine(img); bad = []
    try:
        m.until("\n$ "); m.send("loop"); m.until("loop"); m.send("\r"); m.read(1); found = False
        for _ in range(20):      # until QEMU looks while ring 3 runs, not the system
            r = m.monitor("info registers"); t = m.monitor("info mem")
            if "CPL=3" in r and "RIP=0000000080000000" in r and "CPL=3" in m.monitor("info registers"): found = True; break
        assert found; user = [tuple(l.split()) for l in t.split("\n") if l.split() and l.split()[-1][0] == "u"]; other = [l for l in t.split("\n") if l.split() and l.split()[-1][0] != "u"]; want = [(f"{a:016x}-{b:016x}", f"{b - a:016x}", w) for a, b, w in ((*CODE, "ur-"), (*IN, "ur-"), (*OUT, "urw"), (*WORK, "urw"))]
        if user != want: bad.append(user)
        if len(other) != 1 or int(other[0].split()[1], 16) != 0x200000 or int(other[0][:16], 16) >= 2 ** 31: bad.append(other)
    except AssertionError as e: bad.append(str(e)[-300:])
    finally: m.stop()
    return f"{'BAD ' if bad else 'ok  '} around: ring 3 reaches its four areas and nothing else, ring 0 there one page of 2 MiB {bad or ''}"
def hardware(what):      # an NMI, or an error of the hardware, while a program runs: the machine must stop, not go on
    img = f"{O}/hard{what[:3]}.img"; disk.make(img, f"{O}/sandbox.efi", {"LOOP": open(f"{O}/s/p_loop_", "rb").read()}); m = Machine(img, may_stop=True, cpu="max,family=6,model=94"); bad = []
    try:
        m.until("\n$ "); m.send("loop"); m.until("loop"); m.send("\r"); m.read(1)
        for _ in range(100):      # not before the program runs: else it is the firmware's handler that stops the machine, and way.S is not tested
            if "CPL=3" in m.monitor("info registers"): break
            m.read(0.2)
        else: assert False, "the program never ran"
        m.monitor(what); m.read(12)
        r = m.monitor("info registers"); rip = int(r.split("RIP=")[1].split()[0], 16); n = {"nmi": 2, "mce": 18}[what[:3]]; stands = "HLT=1" in r and "CPL=0" in r and (rip % 0x200000 - 0x4000) // 16 == n      # way.S: piece n halts, with interrupts off, and says nothing: it must not touch the stack
        if not (m.text.strip() == "" and stands) and not (f"!!!! X64 Exception Type - {'02' if what == 'nmi' else '12'}" in m.text and "$ " not in m.text): bad.append(m.text[-900:])      # it may also come while the firmware has its clock interrupt: then its own handler stops the machine
    except AssertionError as e: bad.append(str(e)[-300:])
    finally: m.stop()
    return f"{'BAD ' if bad else 'ok  '} {what[:3]} while a program runs: the machine stops {bad or ''}"
def unread():      # a program prints without end, and nobody reads the serial port: the firmware reports errors; the prompt must come back
    img = f"{O}/unread.img"; disk.make(img, f"{O}/sandbox.efi", {"PRINTS": open(f"{O}/s/p_prints", "rb").read(), "ECHO": open(f"{O}/w/echo.x86", "rb").read()}); d = f"{O}/unread.serial"; os.path.exists(d) and os.remove(d); bad = []
    m = Machine(img, ("-chardev", f"socket,id=t,path={d},server=on,wait=off", "-device", "isa-serial,chardev=t"), may_stop=True)
    try:
        s = reach(d)      # a second port, never read
        m.until("\n$ "); got = m.do("prints", 90)
        if not got.endswith("stopped: time is over\n"): bad.append(got[-200:])
        if (got := m.do("echo a")) != "a\n": bad.append(got)
        s.setblocking(False); n = len(s.recv(1 << 20)); 
        if n < 100: bad.append(f"the second port was not used: {n}")
    except (AssertionError, OSError) as e: bad.append(str(e)[-300:])
    finally: m.stop(); s.close()
    return f"{'BAD ' if bad else 'ok  '} prints without end to a serial port that nobody reads: stopped by the time, the prompt works {bad or ''}"
WAYS = {"ahci": ["-device", "ahci,id=a", "-device", "ide-hd,drive=l,bus=a.0"], "ide": ["-device", "ide-hd,drive=l"], "usb": ["-device", "qemu-xhci", "-device", "usb-storage,drive=l"], "nvme": ["-device", "nvme,serial=a,drive=l"], "virtio": ["-device", "virtio-blk-pci,drive=l"], "scsi": ["-device", "virtio-scsi-pci", "-device", "scsi-hd,drive=l"]}
def disks(way):      # what a disk of this kind gets, as QEMU writes it down (blklogwrites): each flush at its place; and what a program is told if the disk reports an error
    bad = []
    for bug, want in {"": "00000d", "flush": "++++0d" if way == "scsi" else "0+0+0d", "read": "0000+z", "write": "+++++z" if way == "usb" else "+0000d"}.items() if way != "ide" else [("", "++++0d")]:      # `+`: the program prints 48 more than the answer, here -5. usb: after an error the firmware's driver does not get to the disk again. scsi: the firmware asks for a flush with each block. ide, the old mode: nothing is written
        img = f"{O}/{way}{bug}.img"; log = img + ".log"; disk.make(img, f"{O}/sandbox.efi", {"FLUSHES": open(f"{O}/s/p_flushes", "rb").read(), "ONCE": open(f"{O}/s/p_script", "rb").read() + q(2, 84106, OUT[0] + 512, 9, 0, 0)}); open(log, "wb").truncate(1 << 28)
        d = ["-blockdev", f"driver=file,node-name=f,filename={img}", "-blockdev", f"driver=file,node-name=g,filename={log}"]
        if bug:
            with open(img + ".conf", "w") as f: f.write(f'[inject-error]\nevent = "none"\niotype = "{bug}"\nerrno = "5"\n' + ("" if bug == "flush" else f'sector = "{84000 if bug == "read" else 84104}"\n'))
            d += ["-blockdev", f"driver=blkdebug,node-name=b,image=f,config={img}.conf"]
        m = Machine(img, drive=[*d, "-blockdev", f"driver=blklogwrites,node-name=l,file={'b' if bug else 'f'},log=g", *WAYS[way]], **({"board": "pc"} if way == "ide" else {}))
        try:
            hello = m.until("\n$ "); got = m.do("r:2 w:2 flushes")
            if ("old IDE: read only, and a read error may show as zeros" in hello) != (way == "ide"): bad.append(hello[-300:])
            if got != want + "\n" + (OPEN if bug == "flush" or bug and way == "usb" else ""): bad.append((bug, got))
            if not bug: m.do("w:2 once")      # it writes and does not flush: the system does
            if not bug and (got := m.do("w:84104-84107 flushes")) != SECTOR + "8\n": bad.append(got)      # some firmware says 1: we take 8 at least
            if bug == "write" and way == "usb": m.may_stop = True; m.send("flushes"); m.until("flushes"); m.send("\r"); m.until("STOP: the disk does not answer")      # the next command: the system itself cannot read its disk any more
            if bug: continue
            with open(log, "rb") as f:      # before QEMU ends: it flushes then, too
                h = f.read(512)
                if way == "ide" and h == bytes(512): continue      # nothing was written, and no flush: QEMU has not even begun its list
                assert h[:8] == bytes.fromhex("7268737766736a00"), h[:8]; size = int.from_bytes(h[24:28], "little"); at = size; seen = []
                for _ in range(int.from_bytes(h[16:24], "little")): f.seek(at); a, n, k = (int.from_bytes(f.read(8), "little") for _ in range(3)); assert k & 12 == 0; at += size + n * size; seen += [a * size // 512] * (n > 0) + ["flush"] * (k & 1)
            if seen != ([] if way == "ide" else [84104, "flush", 84105, "flush", 84106, "flush"]): bad.append(seen)
        except AssertionError as e: bad.append((bug, str(e)[-300:]))
        finally: m.stop(); os.remove(log)
    return f"{'BAD ' if bad else 'ok  '} disk {way}: " + ("writing and flush are refused, and nothing reaches it" if way == "ide" else "a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works") + f" {bad or ''}"
A = disk.BLOCKS; W = disk.P[1][0]
TABLES = [(([(0, A)], [(W, A - W)]), True), (([], []), True), (([(A, 0)], [(W, 8)] * 8), True), (([], [(W + 8, 16), (A - 8, 8)]), True), (([], [(W, 1)]), False), (([], [(W, 12)]), False), (([], [(W + 4, 8)]), False), (([], [(W, 8), (W + 9, 7)]), False), (([(0, A + 1)], []), False), (([(1, A)], []), False), (([(5, B - 1)], []), False), (([(5, B - 5)], []), False), (([], [(W - 1, 1)]), False), (([], [(0, 1)]), False), (([], [(W - 8, 8)]), False), (([], [(0, 8)]), False), (([], [(W - 8, 16)]), False), (([], [(1, 1)]), False), (([], [(W, 5), (W - 1, 5)]), False), (([], [(W, A - W + 1)]), False), (([], [(W + 1, B - 1)]), False), (([], [(2, 0)]), False)]
def tables(part_):      # good and bad tables of limits; disks without the mark
    bad = []; img = f"{O}/tables{part_}.img"; echo = {"ECHO": open(f"{O}/w/echo.x86", "rb").read()}; n = 0
    def start(change, extra=()):      # -> does it reach the prompt?
        b = bytearray(open(img + ".good", "rb").read()); change(b); open(img, "wb").write(b); m = Machine(img, extra, may_stop=True); t = time.time()
        try:
            while "\n$ " not in m.text and "STOP" not in m.text: assert time.time() - t < 60, m.text[-300:]; m.more()
            m.read(.1); up = "\n$ " in m.text; assert open(img, "rb").read() == b, "the disk was changed"; return up, m.text[-90:]
        finally: m.stop()
    disk.make(img + ".good", f"{O}/sandbox.efi", echo); second = img + ".2"; ignore = lambda b: None
    def put(at, x): return lambda b: b.__setitem__(slice(at, at + len(x)), x)
    jobs = [(f"{l}", put(512, disk.table(*l)), (), up) for l, up in TABLES] + [("no table", put(512, bytes(512)), (), False), ("other name", put(520, b"LIMITZ"), (), False), ("9 to read", put(528, q(9)), (), False), ("9 to write", put(536, q(9)), (), False), ("2^61 to read", put(528, q(2 ** 61)), (), False), ("no mark", put(0, b"X"), (), False), ("no mark, and a disk of zeros", put(0, b"X"), ("-drive", f"format=raw,file={img}.zero,if=virtio"), False),
        ("a second disk, without the mark", ignore, ("-drive", f"format=raw,file={second},if=virtio"), True), ("a second disk with the mark", ignore, ("-drive", f"format=raw,file={img}.good,if=virtio,snapshot=on"), False)]
    open(second, "wb").write(os.urandom(1 << 20)); open(img + ".zero", "wb").write(bytes(1 << 20)); s = open(second, "rb").read()
    for name, change, extra, want in jobs[part_::3]:
        n += 1; up, text = start(change, extra)
        if up != want: bad.append((name, text))
    assert open(second, "rb").read() == s; disk.make(img, f"{O}/sandbox.efi", echo, ([(84000, 11)], [(84104, 8), (84200, 0)])); m = Machine(img); NO = "refused: more than the limits of this disk allow\n"
    try:
        m.until("\n$ ")
        for g, ok in {"r:84000-84010": 1, "r:84000-84011": 0, "r:83999-84010": 0, "r:84010-84010": 1, "r:84011-84011": 0, "r:2": 0, "w:84104-84111": 1, "w:84104-84112": 0, "w:84103-84104": 0, "w:84104-84107": 2, "w:84108-84111": 2, "w:84104-84111 w:84105-84112": 0, "w:84104-84111 w:84105-84111": 2, "w:84000-84010": 0, "r:84104-84104": 0, "r:84000-84010 w:84112-84112": 0, "r:84000-84001 r:84011-84011": 0, "r:84003-84004 w:84104-84111": 1}.items():
            if (got := m.do(g + " echo a")) != (NO, "a\n", SECTOR + "8\n")[ok]: bad.append((g, got))
    except AssertionError as e: bad.append(str(e)[-300:])
    finally: m.stop()
    if part_ == 0:      # a disk that says that its sectors have 64 blocks
        for limits, up in (disk.ALL, True), (([], [(84104, 8)]), False), (([], [(84032, 64)]), True):
            disk.make(img, f"{O}/sandbox.efi", echo, limits); m = Machine(img, may_stop=True, drive=["-drive", f"file={img},if=none,id=l,format=raw", "-device", "ahci,id=a", "-device", "ide-hd,drive=l,bus=a.0,physical_block_size=32768"]); t = time.time()
            try:
                while "\n$ " not in m.text and "STOP" not in m.text: assert time.time() - t < 60, m.text[-300:]; m.more()
                m.read(.1); got = "\n$ " in m.text; told = SECTOR + "64" in m.text
                if got != up or told == up: bad.append((limits, m.text[-300:]))
                if up: m.until("\n$ "); got = [m.do(g + " echo a") for g in ("w:84032-84095", "w:84032-84039", "w:84040-84103")]; got == ["a\n", SECTOR + "64\n", SECTOR + "64\n" if limits == disk.ALL else NO] or bad.append(got)
            except AssertionError as e: bad.append(str(e)[-300:])
            finally: m.stop()
    return f"{'BAD ' if bad else 'ok  '} tables {part_}: {n} starts with good and bad limits and disks, and rights typed at the edges of the limits {bad or ''}"
OPEN = "the disk did not say that all is written: a power cut may still damage it\n"
SECTOR = "refused: w: must be whole sectors of this disk; blocks in a sector: "
R3 = "a right is r: or w: and a partition 1 to 4 or two blocks like 100-199 on this disk, at most 8 of each\n"; N6 = "a name has up to 8 letters, and up to 3 behind a dot\n"; N4 = "no such file: a name in the first directory of partition 1\n"
LINES = {"nothere": N4, "efi": N4, "echo.": N6, "123456789": N6, "a.1234": N6, "../echo": N6, "r:1": N6, "r:5 echo a": R3, "r:0 echo a": R3, "x:1 echo a": R3, "r: echo a": R3, "r:1-": R3, "r:-5 echo a": R3, "r:9-8 echo a": R3, "r:0-92160 echo a": R3, "r:0-92159 echo a": "a\n", "w:92160-92160 echo a": R3, "r:18446744073709551616 echo a": R3,
    "r:0-18446744073709551616 echo a": R3, "r:12 echo a": R3, " ".join(["r:1"] * 8) + " echo a": "a\n", " ".join(["r:1"] * 9) + " echo a": R3, "   echo   \\ b ": "\\\\ b\n", "echo a:b r:1": "a:b r:1\n"}
if __name__ == "__main__":
    names = [*HOSTILE, "loop_", "flood", "prints"]; [program(n) for n in ["script", "flushes", *names]]; rest = [n for n in names if n not in ("keep", "mark", "x87", "clean", "loop_", "flood", "prints")]
    with ProcessPoolExecutor(3) as ex:
        jobs = [ex.submit(by_hand, 0, rest[::2]), ex.submit(by_hand, 1, rest[1::2]), ex.submit(by_hand, 2, ["mark", "x87", "clean", "loop_", "flood", "clean"]), ex.submit(by_hand, 3, ["prints"]), ex.submit(by_hand, 5, ["keep"]), ex.submit(by_hand, 4, list(FRAMES), "max,-smap,-smep"), ex.submit(around), ex.submit(left), ex.submit(hardware, "nmi"), ex.submit(hardware, "mce 0 1 0xbe00000000000000 0x4 0 0"), ex.submit(unread)] + [ex.submit(f, i) for f in (interrupts, tables) for i in range(3)] + [ex.submit(randomly, "edges", 0, slice(i, None, 3)) for i in range(3)] + [ex.submit(disks, w) for w in WAYS] + [ex.submit(randomly, i, min(40, CASES - 40 * i)) for i in range((CASES + 39) // 40)]; r = []
        for j in jobs: r.append(j.result()); print(r[-1], flush=True)
    sys.exit(any(x.startswith("BAD") for x in r))
