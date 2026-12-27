#!/usr/bin/env python3
"""NAT-TRIAL: intfuzz.py SEED COUNT [JOBS]: natfuzz.py for `Int` (values around 0, +-2^31, +-2^63); Lean's `/` and `%` (remainder never negative)."""
import random, natfuzz as F
B, H = 2 ** 64, 2 ** 63
PRE = '''structure S where
  p : Int
  w : UInt64
  q : Nat
def pick (c d : UInt64) : Int := if c < 60 then (d.toNat : Int) - 128 else if c < 110 then 9223372036854775807 - (d.toNat : Int) else if c < 160 then (d.toNat : Int) + (-9223372036854775808) else if c < 200 then 3037000499 - (d.toNat : Int) % 4 else (d.toNat : Int) * 36028797018963968 - 4611686018427387904
'''
def pick(c, d): return d - 128 if c < 60 else H - 1 - d if c < 110 else d - H if c < 160 else 3037000499 - d % 4 if c < 200 else d * 2 ** 55 - 2 ** 62
LITS = [0, 1, -1, 2, -2, 3, -7, 10, -256, 2**31, -2**31, 2**32 + 1, H - 1, 1 - H, -H, H - 2]
def ediv(a, b):
    if b == 0: return 0
    q = abs(a) // abs(b) if a >= 0 else -(-a - 1) // abs(b) if False else (-((-a - 1) // abs(b) + 1) if a < 0 else 0)
    return q if b > 0 else -q
def emod(a, b): return a - b * ediv(a, b)
class G(F.G):
    def lit(s): return s.r.choice(LITS) if s.r.random() < .5 else s.r.randrange(-9, 20)
    def nat(s, d, vs):
        r = s.r
        if d <= 0 or r.random() < .12: return ('v', r.choice(vs)) if r.random() < .75 else ('lit', s.lit())
        if r.random() < .15: return s.shape(d, vs)
        k = r.random()
        if k < .57: return (r.choice(['+', '+', '*', '*', '-', '-', '/', '/', '%', '%']), s.nat(d - 1, vs), s.nat(d - 1, vs))
        if k < .64: return ('neg', s.nat(d - 1, vs))
        if k < .72: return ('if', s.cond(d - 1, vs), s.nat(d - 1, vs), s.nat(d - 1, vs))
        if k < .79: x = s.fresh(); return ('let', x, s.nat(d - 1, vs), s.nat(d - 1, vs + [x]))
        if k < .85: return (r.choice(['abs', 'toNat', 'absS']), s.nat(d - 1, vs))
        if k < .90: return ('st', 'p', s.nat(d - 1, vs), s.nat(d - 1, vs))
        if s.fns: f = r.choice(s.fns); return ('call', f, [s.nat(d - 1, vs) for _ in range(2)])
        return ('min', s.nat(d - 1, vs), s.nat(d - 1, vs))
show0 = F.show
def show(e):
    t = e[0]
    if t == 'lit': return f'({e[1]} : Int)'
    if t == 'neg': return f'(-{show(e[1])})'
    if t == 'abs': return f'(({show(e[1])}).natAbs : Int)'
    if t == 'toNat': return f'(({show(e[1])}).toNat : Int)'
    if t == 'absS': return f'(({show(e[1])}).natAbs - 5 : Nat).toUInt64.toNat'.join(['(Int.ofNat ', ')'])
    if t == 'st': return f'((S.mk {show(e[2])} 7 ({show(e[3])}).toNat).p)'
    if t == 'let': return f'(let {e[1]} : Int := {show(e[2])}; {show(e[3])})'
    return show0(e)
F.show = show        # the recursion of the shared cases goes through here
class E(F.E):
    def fit(s, v):
        if not -H <= v < H:
            s.may = True
            if not s.off: s.must = True
        return v
    def ev1(s, e, env):
        t = e[0]
        if t in ('+', '-', '*', '/', '%'):
            a, b = s.ev(e[1], env), s.ev(e[2], env)
            return s.fit({'+': a + b, '-': a - b, '*': a * b, '/': ediv(a, b), '%': emod(a, b)}[t])
        if t == 'neg': return s.fit(-s.ev(e[1], env))
        if t == 'abs': return s.fit(abs(s.ev(e[1], env)))
        if t == 'toNat': return s.fit(max(s.ev(e[1], env), 0))
        if t == 'absS': return s.fit(max(abs(s.fit(s.ev(e[1], env))) - 5, 0) % B)
        if t == 'st': a = s.ev(e[2], env); s.ev(e[3], env); return a
        return super().ev1(e, env)
    def loop(s, f, n, a):
        if n == 0: return s.ev(f['z'], {'a': a})
        return s.loop(f, n - 1, s.ev(f['s'], {'a': a, 'n': n - 1}))
def program(seed):
    r = random.Random(seed); g = G(r); t = [PRE]
    for i in range(r.randrange(0, 3)):
        f = {'name': f'f{i}', 'ps': ['x', 'y'], 'rec': r.choice([None, 'tail'])}
        if f['rec'] is None: f['body'] = g.nat(3, ['x', 'y']); t.append(f'def f{i} (x y : Int) : Int := {show(f["body"])}\n')
        else:
            f['bound'] = r.choice([5, 9]); f['z'] = g.nat(1, ['a']); f['s'] = g.nat(2, ['a'])
            t.append(f'def l{i} : Nat → Int → Int\n  | 0, a => {show(f["z"])}\n  | n + 1, a => l{i} n {show(f["s"])}\ndef f{i} (x y : Int) : Int := l{i} (x % {f["bound"]}).toNat y\n')
        g.fns.append(f)
    es = [g.nat(4, ['u', 'w', 'z']) for _ in range(r.randrange(1, 3))]; o = '[]'
    for i in range(len(es)):
        o = f'(put {o} (if e{i} < 0 then 1 else 0))'
        for k in range(8): o = f'(put {o} (n{i} >>> {8 * k}))'
    t.append('def m (s : List UInt8) : List UInt8 :=\n  let u : Int := pick (rd s 0) (rd s 1)\n  let w : Int := pick (rd s 2) (rd s 3)\n  let z : Int := pick (rd s 4) (rd s 5)\n' +
        ''.join(f'  let e{i} : Int := {show(e)}\n  let n{i} : UInt64 := e{i}.natAbs.toUInt64\n' for i, e in enumerate(es)) + '  ' + o.replace('(put (if', '(put (if') + '\n')
    def want(inp):
        b = lambda i: inp[i] if i < len(inp) else 0
        env = {'u': pick(b(0), b(1)), 'w': pick(b(2), b(3)), 'z': pick(b(4), b(5))}; x = E()
        vs = [x.ev(e, env) for e in es]
        return bytes(c for v in vs for c in bytes([v < 0]) + (abs(v) % B).to_bytes(8, 'little')), x.must, x.may
    ins = [bytes(r.randrange(256) if r.random() < .85 else r.randrange(3) for _ in range(6)) for _ in range(F.INPUTS)]
    return ''.join(t), want, ins
if __name__ == '__main__': F.main(program)
