#!/usr/bin/env python3
"""TRIAL: oracle_test.py [N]: the gate of oracle.py.
1. Must be proved: today's examples and kernels, and structpairs.txt: structure programs with the text that STRUCT-NATIVE's prototype
   (branch keep_round1_structnative, a7c18fc2, Testing/nano/structnative/) makes of them for nano's parser.
2. N damaged pairs (default 100): ONE token of the Lean side is changed, nano's text stays. The answer must not be "proved", unless the change has no
   effect (an unused field, a branch that cannot be reached): at most 1 in 15, and each must give the original's outputs in Lean (differ.py); at least 1 in 10 must be shown different.
Exit 1 if a program of 1 is not proved, the shares of 2 are missed, or the tool breaks. The surviving changes are printed for the reader."""
import collections, glob, os, random, re, sys, tempfile
from oracle import check
from differ import differ
TOK = re.compile(r"--[^\n]*|/-.*?-/|\s+|[A-Za-z_][A-Za-z0-9_'.]*|\d+|<<<|>>>|&&&|\|\|\||\^\^\^|:=|=>|==|.", re.S)
SW = {'+': '-', '-': '+', '*': '+', '&&&': '|||', '|||': '&&&', '^^^': '|||', '<<<': '>>>', '>>>': '<<<', '<': '==', '==': '<', '/': '%', '%': '/'}
r = random.Random(20261227); N = int(sys.argv[1]) if len(sys.argv) > 1 else 100
T = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.abspath(T + '/../..'); W = tempfile.mkdtemp(); L = []; P = []; O = []; D = {}
for p in re.split(r'(?m)^## ', open(T + '/structpairs.txt').read())[1:]:
    n, rest = p.split('\n', 1); u, t = rest.split('\n-- nano:\n')
    open(f'{W}/{n}.lean', 'w').write(u + '\n'); open(f'{W}/{n}.nano', 'w').write(t); L.append((n, f'{W}/{n}.lean', f'{W}/{n}.nano'))
ns = len(L); lib = open(f'{TOP}/Nano/Lib/Math.lean').read()
for f in sorted(glob.glob(f'{TOP}/Testing/nano/v2self/examples/*.lean') + glob.glob(f'{TOP}/Testing/programs/kernels/*.lean')):
    t = open(f).read(); g = f'{W}/{os.path.basename(f)}'; open(g, 'w').write((lib if re.search(r'^-- lib: math$', t, re.M) else '') + t); L.append((os.path.basename(f), g, g))
REFUSED = {'p_lit_let_anon', 'p_lit_let_field'}       # `let k := 5; .. k ..` in a pair: since NUM_RULE.md nano refuses it (k is a Nat for good), though Lean accepts it. Proved is fine too (a later rule may accept it)
bad = [x for x in check(L) if x['verdict'] != 'proved' and not (x['id'] in REFUSED and x['verdict'] == 'nano_rejects')]
L = [x for x in L if x[0] not in REFUSED]; ns -= len(REFUSED)
for x in bad: print('NOT PROVED', x)
if bad: sys.exit(1)
L = L[:ns] * 2 + L[ns:]
# a loop whose counter is not first, with two arguments of the self-call exchanged on the Lean side: must be found out
for n, a, b in [('counter_middle', 'f (a + s) k (a * 3)', 'f (a * 3) k (a + s)'), ('counter_last', '(v, a) n', '(a, v) n')]:
    u, t = open(f'{W}/{n}.lean').read(), f'{W}/{n}.nano'; assert u.count(a) == 1, n; open(f'{W}/{n}_x.lean', 'w').write(u.replace(a, b))
    x = check([(n, f'{W}/{n}_x.lean', t)])[0]; assert x['verdict'] == 'different', ('EXCHANGED ARGUMENTS NOT NOTICED', x)
def other(x):       # another field name of the same length of path: p.x <-> p.y
    a, _, f = x.rpartition('.'); return a + '.' + {'x': 'y', 'y': 'x', 'a': 'b', 'b': 'a', '1': '2', '2': '1'}[f]
for n in range(100 * N):
    if len(P) == N: break
    i, u, t = r.choice(L); k = TOK.findall(open(u).read())
    c = [j for j, x in enumerate(k) if x in SW and ''.join(k[j-1:j+1]) != '<-' and k[j+1:j+2] != ['>'] or x.isdigit() or re.fullmatch(r'[a-z]\w*(\.\w+)*\.[xyab]', x)]
    if not c: continue
    j = r.choice(c); y = SW.get(k[j]) or (str(int(k[j]) + 1) if k[j].isdigit() else other(k[j])); f = f'{W}/{len(P)}.lean'
    open(f, 'w').write(''.join(k[:j] + [y] + k[j+1:])); D[str(len(P))] = f"{i}: {k[j]} -> {y} after {''.join(k[max(0, j-8):j])!r}"; P.append((len(P), f, t)); O.append(u)
res = check(P)
for x in res:
    if x['verdict'] in ('proved', 'tool_bug', 'timeout'): print(x['verdict'], D[x['id']], x['detail'][:150])
rd = lambda f: open(f).read()
def runs(v, n): return differ([(x['id'], rd(O[int(x['id'])]), rd(P[int(x['id'])][1])) for x in res if x['verdict'] == v][:n])
pr = runs('proved', N); df = runs('different', 20)
for i, x in pr.items(): assert x is None, ('PROVED, BUT THE CHANGED PROGRAM GIVES ANOTHER OUTPUT', D[i], x)
assert sum(x is not None for x in df.values()) * 2 >= len(df), ('the inputs of differ.py are too weak', df)
print(f'proved damaged pairs: {len(pr)}, all with the outputs of the original; the same inputs show a difference for {sum(x is not None for x in df.values())} of {len(df)} pairs with the verdict different')
print(ns, 'structure pairs and', len(L) - 2 * ns, 'programs proved;', len(P), 'damaged:', dict(collections.Counter(x['verdict'] for x in res)))
c = collections.Counter(x['verdict'] for x in res)
known = {l.split('\t')[0] for l in open(T + '/harmless.txt')}; new = [D[i] for i in pr if 'pair ' + D[i] not in known]
assert not new, ('PROVED AND NOT IN harmless.txt: look at the change, then add it with the reason', new)
assert (c['wrong_accept'] + c['lean_rejects']) * 3 <= N, 'too many damaged programs are no Lean programs'
assert len(P) == N and c['proved'] * 15 <= max(N, 15) and c['different'] * 10 >= N and c['timeout'] * 50 <= max(N, 50), 'the damage is not noticed'
sys.exit(c['tool_bug'] > 0)
