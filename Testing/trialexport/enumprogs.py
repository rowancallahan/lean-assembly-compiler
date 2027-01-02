#!/usr/bin/env python3
"""TRIAL: enumprogs.py DIR EVERY [JOBS]: nano's own front end reads enums and `Bool` (Testing/nano/enumnative: cases.py, names.py, grid.py; boolnative/cases.py, real.py; enumeq/cases.py, grid.py, mix.py); is its table the function Lean means?
1. Every program of ACC of the three cases.py and of mix.py (with short forms of structures and a loop's counter at any place) must be proved.
2. Every EVERY-th program of names.py and grid.py, and of the three sets of real.py (facts: every 4th at least), every 6 * EVERY-th of enumeq/grid.py: proved, or refused by nano or Lean; at least 1 in 5 proved, no timeout.
3. Faults: Lean gets the program, nano a text in which the PATTERNS have other constructors (the values stay): `swap`: the first two of the enum; `other`: numbered as in another
   enum; `last`: the last two arms of a match exchanged; `bool`: the arms of `true` and `false` exchanged, or
   `if p` for a `Bool` read as `if !p`; `eq`: `==` and `!=` exchanged, or `=` and `≠`. A damaged pair may be proved only if the two texts give the same outputs in Lean (differ.py); at least half are `different`."""
import collections, importlib.util, itertools, os, re, sys
D, E = os.path.abspath(sys.argv[1]), int(sys.argv[2]); J = int(sys.argv[3]) if len(sys.argv) > 3 else 4
H = os.path.dirname(os.path.abspath(__file__)); os.makedirs(D, exist_ok=True); sys.path[:0] = [H + '/../nano/enumnative', H]
cases, grid, names = (importlib.import_module(n) for n in ('cases', 'grid', 'names'))      # enumnative's
from oracle import check
from differ import differ
def load(d, f): s = importlib.util.spec_from_file_location(d + f, f'{H}/../nano/{d}/{f}.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
boolcases, eqcases, eqgrid = load('boolnative', 'cases'), load('enumeq', 'cases'), load('enumeq', 'grid')
own = sys.modules['cases']; sys.modules['cases'] = eqcases; mix = load('enumeq', 'mix'); sys.modules['cases'] = own      # mix.py imports enumeq's cases
def items(P):
    L = []
    for n, u, t in P: open(f'{D}/{n}.lean', 'w').write(u); open(f'{D}/{n}.nano', 'w').write(t); L.append((n, f'{D}/{n}.lean', f'{D}/{n}.nano'))
    return L
bad = 0
BP = 'def P (y : UInt64) : Bool := y % 4 == 0\ndef g (a b : UInt64) (p q : Bool) : UInt64 := {}\ndef m (x : List UInt8) : List UInt8 := put (put [] (g (rd x 0) (rd x 1) (P (rd x 0)) (P (rd x 1)))) (g 7 (rd x 1) true false)\n'
OWN = {f'own {i}': BP.replace('{}', e) for i, e in enumerate([      # `=` between two values of type Bool: refused once, found by the run over all programs
    'let c := P a; if c = q then a else 7', 'let c : Bool := match b with | 1 => P (b + 1) | _ => p; if c = q then a else 7', 'if p = q then a else 7', 'if p ≠ q then a else 7', 'if p = false then a else 7'])}
A = [*OWN.items(), *cases.ACC.items(), *boolcases.ACC.items(), *eqcases.ACC.items(), *mix.ACC.items()]; F = [(f'a{i}', t) for i, (_, t) in enumerate(A)]; R = check(items([(n, t, t) for n, t in F]), jobs=J)
for x, (k, _) in zip(R, A):
    if x['verdict'] != 'proved': bad += 1; print('FIXED PROGRAM', k, x['verdict'], x['detail'][:600])
K = [(p, n, u) for p in names.PLACES for n in names.NAMES for u in names.USES]
G = [(f'n{i}', names.P + re.sub(r'\bN\b', K[i][1], names.PLACES[K[i][0]].replace('E', K[i][2])) + names.M) for i in range(0, len(K), E)]
G += [(f'g{i}', ''.join(grid.HL) + grid.text(i) + 'def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (F (rd x 0 + rd x 1)))\n') for i in range(0, len(grid.IT), E)]
del sys.modules['grid']; sys.path.insert(0, H + '/../nano/boolnative'); import real, facts      # boolnative has its own grid.py
BT = [real.fact(t, e) for l in facts.GROUPS.values() for t, e in l][::min(E, 4)] + real.nam()[::E] + real.gri(E); assert len(BT) > 100, len(BT)
G += [(f'b{i}', t if t.endswith('\n') else t + '\n') for i, t in enumerate(BT)]
G += [(f'e{i}', eqgrid.T(*z)) for i, z in enumerate(list(itertools.product(eqgrid.D, eqgrid.V, eqgrid.O, eqgrid.V, eqgrid.P))[::6 * E + 1])]      # + 1: not always the same operator and place
Q = check(items([(n, t, t) for n, t in G]), jobs=J); c = collections.Counter(x['verdict'] for x in Q); T = dict(F + G)
for x in Q:
    if x['verdict'] not in ('proved', 'nano_rejects', 'lean_rejects'): bad += 1; print('PROGRAM', x['id'], x['verdict'], x['detail'][:600], '\n' + T[x['id']])
assert len(Q) == len(G) and c['proved'] * 5 >= len(G), c
PAT = re.compile(r'\|((?:\s*(?:\w+)?\.\w+\s*\|)*\s*(?:\w+)?\.\w+)\s*=>')      # `| .red | C.green =>`
def ren(m): return lambda t: PAT.sub(lambda a: re.sub(r'\.(\w+)', lambda b: '.' + m.get(b[1], b[1]), a[0]), t)
def last(t):                          # the last two arms with one constructor each
    a = [m for m in PAT.finditer(t) if '|' not in m[1]]
    for p, q in reversed(list(zip(a, a[1:]))):
        if p[1].split('.')[1].strip() != q[1].split('.')[1].strip(): return t[:p.start(1)] + q[1] + t[p.end(1):q.start(1)] + p[1] + t[q.end(1):]
    return t
def boolean(t):
    u = re.sub(r'\| (true|false) =>', lambda m: '| ' + {'true': 'false', 'false': 'true'}[m[1]] + ' =>', t)
    return u if u != t else re.sub(r'\bif (p|q|leap y|even a) then', r'if !\1 then', t)
def eq(t):                            # in `g`, where the enums are compared
    a, s, b = t.partition('def g '); return a + s + re.sub(r'==|!=|(?<!:)=(?!>)|≠', lambda m: {'==': '!=', '!=': '==', '=': '≠', '≠': '='}[m[0]], b)
B = []
for n, f in (('swap', ren({'red': 'green', 'green': 'red'})), ('other', ren({'red': 'green', 'green': 'blue', 'blue': 'red'})), ('last', last), ('bool', boolean), ('eq', eq)):
    B += [(f'{n}_{x["id"]}', T[x['id']], f(T[x['id']])) for x in R + Q[::4] if x['verdict'] == 'proved' and f(T[x['id']]) != T[x['id']]]
Z = check(items(B), jobs=J, timeout=120); z = collections.Counter(x['verdict'] for x in Z); W = {n: (u, t) for n, u, t in B}
pr = [x['id'] for x in Z if x['verdict'] == 'proved']
wrong = 0
for i, x in differ([(i, *W[i]) for i in pr], J).items():
    if x is not None: wrong += 1; print('PROVED, BUT NANO READS ANOTHER PROGRAM', i, 'input', x, '\n' + W[i][0], '\n' + W[i][1])
assert wrong == 0, f'{wrong} times: PROVED, BUT NANO READS ANOTHER PROGRAM'      # stops here: gate.sh shows only the last 30 lines
by = {k: collections.Counter(x['verdict'] for x in Z if x['id'].startswith(k)) for k in ('swap', 'other', 'last', 'bool', 'eq')}
for k, v in by.items(): print(k, dict(v)); assert v['different'] * 2 >= sum(v.values()) and sum(v.values()) >= 20, ('the damage is not noticed', k, v)
for x in Z:
    if x['verdict'] in ('timeout', 'tool_bug'): print('NO ANSWER', x['id'], x['verdict'], x['detail'][:300], '\n' + W[x['id']][0], '\n' + W[x['id']][1])
assert z['timeout'] + z['tool_bug'] == 0, z
print(f'{len(F)} fixed programs with enums or Bool; names, grid, facts: {dict(c)}; damaged: {dict(z)}, the {len(pr)} proved ones with equal outputs; {bad} bad'); sys.exit(bad > 0)
