#!/usr/bin/env python3
"""TRIAL: structprogs.py DIR SEED N [JOBS]: nano's own front end reads structures; is its table the function Lean means? The program itself is the text of the oracle.
1. The programs of structpairs.txt: each must be proved, except those in STRUCT_REFUSED, which nano refuses.
2. N random programs of Testing/nano/structnative/fuzz.py: proved, or refused by nano or Lean, or Lean itself crashes; at least 1 in 7 proved, at most 1 in 100 timeouts."""
import collections, os, re, sys
D, SEED, N = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); J = int(sys.argv[4]) if len(sys.argv) > 4 else 4
H = os.path.dirname(os.path.abspath(__file__)); os.makedirs(D, exist_ok=True); os.environ['OUT'] = D + '/out'; sys.path[:0] = [H, H + '/../nano/structnative']
from oracle import check
import fuzz
STRUCT_REFUSED = {'p_lit_let_anon', 'p_lit_let_field', 'literals', 'match_gives_struct', 'match_gives_struct_loop'}      # the first two: NUM_RULE.md; the others: the types stage does not take the form
def items(P):
    L = []
    for n, s in P: open(f'{D}/{n}.lean', 'w').write(s); open(f'{D}/{n}.nano', 'w').write(s); L.append((n, f'{D}/{n}.lean', f'{D}/{n}.nano'))
    return L
F = [(p.split('\n', 1)[0], p.split('\n', 1)[1].split('\n-- nano:\n')[0] + '\n') for p in re.split(r'(?m)^## ', open(H + '/structpairs.txt').read())[1:]]
R = check(items(F), jobs=J); bad = [x for x in R if x['verdict'] != ('nano_rejects' if x['id'] in STRUCT_REFUSED else 'proved')]
for x in bad: print('FIXED PROGRAM', x['id'], x['verdict'], x['detail'][:300])
G = [(f'f{i}', fuzz.small(SEED + i) if i % 2 else fuzz.prog(SEED + i)) for i in range(N)]; Q = check(items(G), jobs=J); c = collections.Counter(x['verdict'] for x in Q); s = dict(G)
for x in Q:
    if x['verdict'] == 'timeout': print('timeout', x['id'])
    elif x['verdict'] not in ('proved', 'nano_rejects', 'lean_rejects', 'lean_crashes'): bad.append(x); print('RANDOM PROGRAM', x['id'], x['verdict'], x['detail'][:400], '\n' + s[x['id']])
assert len(Q) == N and c['proved'] * 7 >= N and c['timeout'] * 100 <= max(N, 100), ('too few programs proved, or too many timeouts', dict(c))
print(f'{len(F)} fixed structure programs, {len(STRUCT_REFUSED)} of them refused by nano; random: {dict(c)}; {len(bad)} bad'); sys.exit(bool(bad))
