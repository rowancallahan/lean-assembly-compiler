"""model.py: the meaning with room (PLAN_ROOM.md) in Python, written from the rules (Nano/SelfHost/Bridge/SemX.lean, Nano/Run/Alloc.lean, Grow.lean) and not from the code generator.
It runs the tree that the ownership stage hands to the code generator and counts the stack `sp` and the top of the lists `top`.  Every push asks here; `Never` says that the answer was "no",
which the theorem to be proved excludes.  UNPROVEN test glue."""
import sys
sys.setrecursionlimit(100000); M = 2 ** 64; R = 2000; NP = {1: 0, 3: 0, 5: 0, 2: 1, 6: 1, 10: 1, 8: 3}
class Room(Exception): pass
class Never(Exception): pass
def parse(w):
    assert w[0] == 2; i, D = 1, []
    def many(i, n):
        r = []
        for _ in range(n): x, i = node(i); r.append(x)
        return r, i
    def node(i):
        t = w[i]
        if t == 1: return (1, w[i + 1]), i + 2
        if t == 2: return (2, w[i + 1], w[i + 2]), i + 3
        if t in (3, 4): r, j = many(i + 2, 2 * t - 4); return (t, w[i + 1], *r), j
        if t == 5: r, j = many(i + 3, 2); return (5, w[i + 1], w[i + 2], *r), j
        if t == 6: r, j = many(i + 2, w[i + 1]); return (6, r), j
        if t == 8: r, j = many(i + 3, w[i + 2]); return (8, w[i + 1], r), j
        if t == 9: r, j = many(i + 2, NP.get(w[i + 1], 2)); return (9, w[i + 1], r), j
        if t == 10: r, j = many(i + 1, 2); return (10, *r), j
        assert t == 11; x, j = node(i + 1); return (11, x), j
    while i < len(w):
        assert w[i] == 20 and w[i + 1] == len(D); b, j = node(i + 6); assert w[j] == 21; D.append((w[i + 2], w[i + 3], w[i + 5], b)); i = j + 1
    return D
def width(D, e): return {1: lambda: 1, 2: lambda: e[2], 3: lambda: 1, 4: lambda: width(D, e[4]), 5: lambda: width(D, e[4]), 6: lambda: sum(width(D, c) for c in e[1]), 8: lambda: D[e[1]][2], 9: lambda: 1}[e[0]]()
def dp(D, e):
    """the most words open at once, the table of PLAN_ROOM.md"""
    def row(cs):
        w = m = 0
        for c in cs: m = max(m, w + dp(D, c)); w += width(D, c)
        return m
    t = e[0]
    if t == 1: return 1
    if t == 2: return e[2]
    if t == 3: return max(dp(D, e[2]), 1 + dp(D, e[3]))
    if t == 4: return max(dp(D, e[2]), 1 + dp(D, e[3]), dp(D, e[4]), dp(D, e[5]))
    if t == 5: return max(dp(D, e[3]), dp(D, e[4]))
    if t == 6: return row(e[1])
    if t == 8: return max(row(e[2]), D[e[1]][2])
    if t == 9: return max(row(e[2]), 1)
    return max(dp(D, c) for c in e[1:])
def sg(a): return a - M if a >> 63 else a
OPS = {1: lambda a, b: a + b, 2: lambda a, b: a - b, 3: lambda a, b: a * b, 4: lambda a, b: a & b, 5: lambda a, b: a | b, 6: lambda a, b: a << (b % 64), 7: lambda a, b: a >> (b % 64), 8: lambda a, b: a ^ b, 9: lambda a, b: a // b if b else 0, 10: lambda a, b: a % b if b else a}
CMP = {1: lambda a, b: a == b, 2: lambda a, b: a < b, 4: lambda a, b: b < a}
class Run:
    def __init__(s, D, inp, work):
        s.D, s.inp, s.top, s.L, s.free, s.new = D, inp, 240, {}, {}, 0; s.deep = 0; s.stack = work // 8 * 8 - 8
        if s.stack < 256 - 16 or work < 248: raise Room
    def push(s, sp):
        if s.top + 8 > sp: raise Never(f"top {s.top} sp {sp}")
        s.low = min(getattr(s, "low", sp), sp - 8 - s.top)
    def take(s, i, sp):
        if s.free.get(i):
            if s.top + 8 > sp: raise Room
            b = s.free[i].pop(); s.L[b][1] = []; return b
        n = s.top + 8 * (4 * 2 ** i + 2)
        if n + R > sp: raise Room
        s.top = n; s.new += 1; s.L[s.new] = [i, []]; return s.new
    def give(s, b): s.free.setdefault(s.L[b][0], []).append(b); s.L[b][1] = None
    def args(s, cs, env, sp):
        r = []
        for c in cs: r += s.ev(c, env, sp - 8 * len(r))
        return r
    def right(s, b, env, sp):
        return s.val(b, env) if b[0] == 1 or b[0] == 2 and b[2] == 1 else s.ev(b, env, sp - 8)[0]
    def val(s, b, env): return b[1] if b[0] == 1 else env[b[1]]
    def ev(s, e, env, sp):
        t = e[0]
        if t == 1: s.push(sp); return [e[1]]
        if t == 2:
            for k in range(e[2]): s.push(sp - 8 * k)
            return env[e[1]:e[1] + e[2]]
        if t == 3: a = s.ev(e[2], env, sp)[0]; b = s.right(e[3], env, sp); return [OPS[e[1]](a, b) % M]
        if t == 4: a = s.ev(e[2], env, sp)[0]; b = s.right(e[3], env, sp); return s.ev(e[4] if CMP[e[1]](a, b) else e[5], env, sp)
        if t == 5:
            if e[2] == 1 and e[3][0] == 9 and e[3][1] == 10: s.give(env[e[3][2][0][1]]); r = [0]
            else: r = s.ev(e[3], env, sp)
            assert len(r) == e[2]; env[e[1]:e[1] + e[2]] = r; return s.ev(e[4], env, sp)
        if t == 6: return s.args(e[1], env, sp)
        if t == 8: a = s.args(e[2], env, sp); return s.call(e[1], a, sp - 8 * len(a))
        if t == 11: raise AssertionError("a CONTINUE that is no tail")
        assert t == 9; p = e[1]; a = s.args(e[2], env, sp); q = sp - 8 * len(a)
        if p in (1, 3): s.push(sp); return [len(s.inp)]
        if p == 5: return [s.take(0, sp)]
        if p == 2: return [s.inp[a[0]] if a[0] < len(s.inp) else 0]
        if p == 6: return [len(s.L[a[0]][1])]
        l = s.L[a[0]][1]
        if p == 7: return [l[a[1]] if a[1] < len(l) else 0]
        if p == 8:
            if a[1] < len(l): l[a[1]] = a[2]
            return [a[0]]
        assert p in (4, 9); i, l = s.L[a[0]]
        if len(l) < 4 * 2 ** i: l.append(a[1]); return [a[0]]
        b = s.take(i + 1, q); s.L[b][1] = l + [a[1]]; s.give(a[0]); return [b]
    def tail(s, e, env, sp):
        """the value, or None: the loop goes on with the new `env`"""
        if e[0] == 4: a = s.ev(e[2], env, sp)[0]; b = s.right(e[3], env, sp); return s.tail(e[4] if CMP[e[1]](a, b) else e[5], env, sp)
        if e[0] == 5: s.ev((5, e[1], e[2], e[3], (6, [])), env, sp); return s.tail(e[4], env, sp)
        if e[0] == 11: r = s.ev(e[1], env, sp); env[1:1 + len(r)] = r; return None
        return s.ev(e, env, sp)
    def call(s, d, args, sp):
        npw, nl, nres, body = s.D[d]; assert len(args) == npw; env = args + [0] * (nl - npw)
        if s.top + 16 + 8 * (nl - npw) + R > sp: raise Room
        sp -= 16 + 8 * (nl - npw); n = 0
        if body[0] != 10: r = s.ev(body, env, sp)
        else:
            while True:
                if env[0] == 0: r = s.tail(body[1], env, sp); assert r is not None; break
                env[0] -= 1; r = s.tail(body[2], env, sp)
                if r is not None: break
        assert len(r) == nres; return r
def run(D, inp, work):
    try: s = Run(D, inp, work); r = s.call(len(D) - 1, [], s.stack); return bytes(x % 256 for x in s.L[r[0]][1]), s
    except Room: return None, None
def least(D, inp, hi=1 << 28):
    assert run(D, inp, hi)[0] is not None; lo = 0
    while hi - lo > 8:
        m = (lo + hi) // 16 * 8; lo, hi = (m, hi) if run(D, inp, m)[0] is None else (lo, m)
    return hi
