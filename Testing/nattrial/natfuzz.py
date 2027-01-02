#!/usr/bin/env python3
"""NAT-TRIAL: natfuzz.py SEED COUNT [JOBS] [nat|int]: random programs on Lean's `Nat` (and `Int`), values around 0, 2^32, 2^63, 2^64 in every operation.
Per program: ProofGen proves it (the text check is left out: NANO_TEXT=skip), B2 compiles, nanorun runs it on INPUTS (12) inputs. Compared with
 * Lean's own `m` (#eval), and
 * an evaluator here that also says whether a number left the range on the evaluated path (must stop) or only on a path not taken (may stop).
A wrong output is an assertion failure. Counts: proved / refused by the tool / rejected by nano; runs: equal / justified stops / unneeded stops."""
import random, subprocess, sys, os, tempfile, re, shutil
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from run import run
B = 2 ** 64
INPUTS = int(os.environ.get('INPUTS', '12'))
PRE = '''structure S where
  p : Nat
  w : UInt64
  q : Nat
def pick (c d : UInt64) : Nat := if c < 60 then d.toNat else if c < 100 then 18446744073709551615 - d.toNat else if c < 140 then 4294967168 + d.toNat else if c < 180 then 9223372036854775680 + d.toNat else if c < 220 then 18446744073709551360 + d.toNat else d.toNat * 72057594037927936 + d.toNat
'''
def pick(c, d):
    return d if c < 60 else B - 1 - d if c < 100 else 4294967168 + d if c < 140 else 9223372036854775680 + d if c < 180 else B - 256 + d if c < 220 else d * 2 ** 56 + d
LITS = [0, 1, 2, 3, 7, 10, 255, 256, 65537, 2**32 - 1, 2**32, 2**32 + 1, 2**63 - 1, 2**63, 2**64 - 2, 2**64 - 1]
class Slow(Exception): pass      # the evaluator here also walks the arms not taken: exponential for a few programs
class G:
    def __init__(s, r): s.r = r; s.n = 0; s.fns = []
    def fresh(s): s.n += 1; return f'a{s.n}'
    def lit(s): return s.r.choice(LITS) if s.r.random() < .5 else s.r.randrange(20)
    def shape(s, d, vs):
        """the result fits more often than what comes before it: (a * b) / b, a + b - b, a - b + b, (a * b) % c, a - (a + b)"""
        a, b, c = (s.nat(min(d - 1, 1), vs) for _ in range(3))
        return s.r.choice([('/', ('*', a, b), b), ('-', ('+', a, b), b), ('+', ('-', a, b), b), ('%', ('*', a, b), c), ('-', a, ('+', a, b))])
    def cond(s, d, vs):
        k = s.r.random()
        if d > 0 and k < .12: return (s.r.choice(['and', 'or']), s.cond(d - 1, vs), s.cond(d - 1, vs))
        if d > 0 and k < .18: return ('not', s.cond(d - 1, vs))
        return (s.r.choice(['<', '≤', '=', '≠', '>', '≥', '==', '!=']), s.nat(d - 1, vs), s.nat(d - 1, vs))
    def nat(s, d, vs):
        r = s.r
        if d <= 0 or r.random() < .12: return ('v', r.choice(vs)) if r.random() < .75 else ('lit', s.lit())
        if r.random() < .15: return s.shape(d, vs)
        k = r.random()
        if k < .55: return (r.choice(['+', '+', '*', '*', '-', '-', '/', '%']), s.nat(d - 1, vs), s.nat(d - 1, vs))
        if k < .62: return ('if', s.cond(d - 1, vs), s.nat(d - 1, vs), s.nat(d - 1, vs))
        if k < .70: x = s.fresh(); return ('let', x, s.nat(d - 1, vs), s.nat(d - 1, vs + [x]))
        if k < .77: x = s.fresh(); return ('match', s.nat(d - 1, vs), s.nat(d - 1, vs), x, s.nat(d - 1, vs + [x]))
        if k < .81: return ('succ', s.nat(d - 1, vs))
        if k < .87: return ('u64', r.choice(['+', '*', '-', '^^^']), s.nat(d - 1, vs), s.nat(d - 1, vs))
        if k < .90: return ('u8', s.nat(d - 1, vs))
        if k < .94: return ('st', r.choice('pq'), s.nat(d - 1, vs), s.nat(d - 1, vs), s.nat(d - 1, vs))
        if s.fns: f = r.choice(s.fns); return ('call', f, [s.nat(d - 1, vs) for _ in range(2)])
        return ('min', s.nat(d - 1, vs), s.nat(d - 1, vs))
def show(e):
    t = e[0]
    if t == 'v': return e[1]
    if t == 'lit': return f'({e[1]} : Nat)'
    if t in '+*-/%': return f'({show(e[1])} {t} {show(e[2])})'
    if t in ('<', '≤', '=', '≠', '>', '≥', '==', '!='): return f'({show(e[1])} {t} {show(e[2])})'
    if t == 'and': return f'({show(e[1])} ∧ {show(e[2])})'
    if t == 'or': return f'({show(e[1])} ∨ {show(e[2])})'
    if t == 'not': return f'(¬ {show(e[1])})'
    if t == 'if': return f'(if {show(e[1])} then {show(e[2])} else {show(e[3])})'
    if t == 'let': return f'(let {e[1]} : Nat := {show(e[2])}; {show(e[3])})'
    if t == 'match': return f'(match {show(e[1])} with | 0 => {show(e[2])} | {e[3]} + 1 => {show(e[4])})'
    if t == 'succ': return f'(Nat.succ {show(e[1])})'
    if t == 'u64': return f'(({show(e[2])}).toUInt64 {e[1]} ({show(e[3])}).toUInt64).toNat'
    if t == 'u8': return f'(({show(e[1])}).toUInt8).toNat'
    if t == 'st': return f'((S.mk {show(e[2])} ({show(e[3])}).toUInt64 {show(e[4])}).{e[1]})'
    if t == 'call': return f'({e[1]["name"]} {" ".join(show(a) for a in e[2])})'
    if t == 'min': return f'(min {show(e[1])} {show(e[2])})'
    raise AssertionError(t)
def closed(e):
    """no variable and no call: the tool lets Lean compute such a term exactly when it compiles (a value that does not fit is then refused)"""
    if isinstance(e, tuple): return e[0] not in ('v', 'call') and all(closed(x) for x in e[1:])
    return not isinstance(e, list)
class E:
    """value of a term; `must`: a number of the evaluated path is too big; `may`: one anywhere"""
    def __init__(s): s.must = False; s.may = False; s.off = 0; s.steps = 0
    def fit(s, v):
        if v >= B:
            s.may = True
            if not s.off: s.must = True
        return v
    def dead(s, f):
        s.off += 1; f(); s.off -= 1
    def cond(s, e, env):
        t = e[0]
        if t in ('and', 'or'):
            a = s.cond(e[1], env)
            if a == (t == 'and'): return s.cond(e[2], env)
            s.dead(lambda: s.cond(e[2], env)); return a
        if t == 'not': return not s.cond(e[1], env)
        a, b = s.ev(e[1], env), s.ev(e[2], env)
        return {'<': a < b, '≤': a <= b, '=': a == b, '==': a == b, '≠': a != b, '!=': a != b, '>': a > b, '≥': a >= b}[t]
    def ev(s, e, env):
        s.steps += 1
        if s.steps > 300000: raise Slow
        if s.off == 0 and closed(e):
            s.off += 1; v = s.ev(e, env); s.off -= 1; return v
        v = s.ev1(e, env)
        if v.bit_length() > 100000: raise Slow      # numbers that square themselves in a loop
        return v
    def ev1(s, e, env):
        t = e[0]
        if t == 'v': return env[e[1]]
        if t == 'lit': return e[1]
        if t in '+*-/%':
            a, b = s.ev(e[1], env), s.ev(e[2], env)
            return s.fit(a + b if t == '+' else a * b if t == '*' else max(a - b, 0) if t == '-' else (a // b if b else 0) if t == '/' else (a % b if b else a))
        if t == 'if':
            c = s.cond(e[1], env); x, y = (e[2], e[3]) if c else (e[3], e[2]); s.dead(lambda: s.ev(y, env)); return s.ev(x, env)
        if t == 'let': return s.ev(e[3], {**env, e[1]: s.ev(e[2], env)})
        if t == 'match':
            n = s.ev(e[1], env)
            if n == 0: s.dead(lambda: s.ev(e[4], {**env, e[3]: 0})); return s.ev(e[2], env)
            s.dead(lambda: s.ev(e[2], env)); return s.ev(e[4], {**env, e[3]: n - 1})
        if t == 'succ': return s.fit(s.ev(e[1], env) + 1)
        if t == 'u64':
            a, b = s.ev(e[2], env) % B, s.ev(e[3], env) % B
            return {'+': a + b, '*': a * b, '-': a - b, '^^^': a ^ b}[e[1]] % B
        if t == 'u8': return s.ev(e[1], env) % 256
        if t == 'st': a = [s.ev(x, env) for x in e[2:]]; return a[0] if e[1] == 'p' else a[2]
        if t == 'min': return min(s.ev(e[1], env), s.ev(e[2], env))
        if t == 'call':
            a = [s.ev(x, env) for x in e[2]]; f = e[1]
            if f['rec'] is None: return s.ev(f['body'], dict(zip(f['ps'], a)))
            return s.loop(f, a[0] % f['bound'], a[1])
        raise AssertionError(t)
    def loop(s, f, n, a):
        if n == 0: return s.ev(f['z'], {'a': a})
        if f['rec'] == 'tail': return s.loop(f, n - 1, s.ev(f['s'], {'a': a, 'n': n - 1}))
        r = s.loop(f, n - 1, a); return s.ev(f['s'], {'a': a, 'n': n - 1, 'r': r})
def program(seed):
    r = random.Random(seed); g = G(r); t = [PRE]
    for i in range(r.randrange(0, 4)):
        f = {'name': f'f{i}', 'ps': ['x', 'y'], 'rec': r.choice([None, 'tail', 'nontail'])}
        if f['rec'] is None:
            f['body'] = g.nat(3, ['x', 'y']); t.append(f'def f{i} (x y : Nat) : Nat := {show(f["body"])}\n')
        else:
            f['bound'] = r.choice([5, 9, 70]); f['z'] = g.nat(1, ['a']); f['s'] = g.nat(2, ['a', 'n'] if f['rec'] == 'tail' else ['a', 'n', 'r'])
            st = f'l{i} n {show(f["s"])}' if f['rec'] == 'tail' else f'let r : Nat := l{i} n a; {show(f["s"])}'
            t.append(f'def l{i} : Nat → Nat → Nat\n  | 0, a => {show(f["z"])}\n  | n + 1, a => {st}\ndef f{i} (x y : Nat) : Nat := l{i} (x % {f["bound"]}) y\n')
        g.fns.append(f)
    es = [g.nat(4, ['u', 'w', 'z']) for _ in range(r.randrange(1, 3))]
    o = '[]'
    for i in range(len(es)):
        for k in range(8): o = f'(put {o} (e{i} >>> {8 * k}))'
    t.append('def m (s : List UInt8) : List UInt8 :=\n  let u : Nat := pick (rd s 0) (rd s 1)\n  let w : Nat := pick (rd s 2) (rd s 3)\n  let z : Nat := pick (rd s 4) (rd s 5)\n' +
        ''.join(f'  let e{i} : UInt64 := ({show(e)}).toUInt64\n' for i, e in enumerate(es)) + '  ' + o + '\n')
    def want(inp):
        b = lambda i: inp[i] if i < len(inp) else 0
        env = {'u': pick(b(0), b(1)), 'w': pick(b(2), b(3)), 'z': pick(b(4), b(5))}; x = E()
        return bytes(c for e in es for c in (x.ev(e, env) % B).to_bytes(8, 'little')), x.must, x.may
    ins = [bytes(r.randrange(256) if r.random() < .8 else r.randrange(3) for _ in range(6)) for _ in range(INPUTS)]
    return ''.join(t), want, ins
def one(seed, make=program):
    text, want, ins = make(seed)
    try: wants = [want(i) for i in ins]
    except Slow: return ('skipped', seed, '')
    with tempfile.TemporaryDirectory() as d:
        open(d + '/t.lean', 'w').write(f'import ProofGen\nnamespace NanoUser\n{text}\nend NanoUser\nnamespace NanoUser\nnano_prove gen "{d}/t"\n' + ''.join(f'#eval m {list(i)}\n' for i in ins))
        def lim():
            import resource; resource.setrlimit(resource.RLIMIT_AS, (8 << 30, 8 << 30))
        r = subprocess.run(['lean', '--tstack=400000', '-DElab.async=false', '-DmaxRecDepth=100000', d + '/t.lean'], capture_output=True, text=True, timeout=300, preexec_fn=lim,
            env=dict(os.environ, LEAN_PATH=os.environ.get('PGLIB', H + '/../trialexport/.lake/build/lib/lean'), NANO_TEXT='skip'))
        if (keep := os.environ.get('KEEP')) and os.path.exists(d + '/t.nano'): shutil.copy(d + '/t.nano', f'{keep}/{os.path.basename(sys.argv[0])[:3]}{seed}.lean')   # nano's texts, for accept_cmp.py
        if 'nano_prove ok' not in r.stdout:
            return ('refused', seed, (re.search(r'error[^\n]*(\n[^\n]*)?', r.stdout) or [r.stdout[:300]])[0][:400])
        lean = [bytes(eval(x)) for x in re.findall(r'^\[[^\]]*\]', r.stdout.replace('Classical', ''), re.M) if re.fullmatch(r'[\[\]\d, \n]*', x)]
        assert len(lean) == len(ins), r.stdout[:2000]
        c = subprocess.run([H + '/nr.sh', d + '/t.nano'], capture_output=True, text=True)
        assert c.returncode == 0 or c.stdout.startswith('REJECTED '), ('nano did not run: this is no refusal', seed, c.returncode, c.stderr[-500:])
        if c.returncode: return ('rejected', seed, open(d + '/t.nano').read()[-600:])
        eq = stop = un = 0
        for i, l, (w, must, may) in zip(ins, lean, wants):
            assert w == l, ('the evaluator here differs from Lean', seed, i, w, l)
            st, _, out = run(d + '/t.bin', i)
            if st >= 0:
                assert out == l, ('WRONG ANSWER', seed, i, out, l)
                assert not must, ('no stop although a number did not fit', seed, i); eq += 1
            else:
                assert st == -12 and out is None, (seed, i, st)
                assert may, ('a stop without reason', seed, i)
                if must: stop += 1
                else: un += 1
        return ('proved', seed, (eq, stop, un))
def main(make=program):
    s, n = int(sys.argv[1]), int(sys.argv[2]); jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    with ThreadPoolExecutor(jobs) as p: res = list(p.map(lambda k: one(k, make), range(s, s + n)))
    k = {t: [x for x in res if x[0] == t] for t in ('proved', 'refused', 'rejected', 'skipped')}
    other = [x for x in k['refused'] if 'does not fit in 64 bits' not in x[2]]      # the one allowed reason: a constant of 2^64 or more
    for x in (other + k['rejected'])[:8]: print(x[0], x[1], x[2])
    print({t: len(v) for t, v in k.items()}, f'refused for another reason than a constant: {len(other)};', 'runs (equal, stop needed, stop not needed):', [sum(x[2][i] for x in k['proved']) for i in range(3)])
    assert len(res) == n and len(k['proved']) * 5 >= 4 * n, 'too few programs proved'
    sys.exit(bool(other or k['rejected']))
if __name__ == '__main__': main()
