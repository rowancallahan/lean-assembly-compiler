#!/usr/bin/env python3
"""TRIAL: sumprogs.py DIR EVERY [JOBS]: nano's own front end reads types whose constructors have fields, and `Option` (Testing/nano/optionnative); is its table the function Lean means?
1. Every program of attack.py marked `+`, of natural.py's first step and speed.py's sums.lean must be proved.
2. The other programs of attack.py and facts.py, every EVERY-th of sums.py and every 3 * EVERY-th of grid.py: proved, or refused by nano or Lean; no timeout.
3. Faults: Lean gets the program, nano a text that is changed: `fields`: `.rect w h` in a pattern becomes `.rect h w`; `args`: the arguments of `.rect` exchanged; `none`: the two branches of the def `f` exchanged; `ctor`: the arms of
   `none` and `some _` exchanged.  A damaged pair may be proved only if the two texts give the same outputs in Lean (differ.py); of each kind at least 5 are `different`
   and at most a third proved; each kind is tried on at least 12 programs.  Many are `refused`: the damage is in a def that `m` does not use, or uses with equal numbers."""
import collections, os, random, re, sys
D, E = os.path.abspath(sys.argv[1]), int(sys.argv[2]); J = int(sys.argv[3]) if len(sys.argv) > 3 else 4
H = os.path.dirname(os.path.abspath(__file__)); os.makedirs(D, exist_ok=True); sys.path[:0] = [H + '/../nano/optionnative', H]
import grid, natural, facts, attack      # grid first: the folder enumnative, which the others add, has its own
from oracle import check
from differ import differ
def items(P):
    for n, u, t in P: open(f'{D}/{n}.lean', 'w').write(u); open(f'{D}/{n}.nano', 'w').write(t)
    return [(n, f'{D}/{n}.lean', f'{D}/{n}.nano') for n, _, _ in P]
F = [(f'a{i}', t[1:]) for i, t in enumerate(attack.T) if t[0] == '+'] + [(f'n{i}', t[2]) for i, t in enumerate(natural.T) if t[1] == 1] + [('speed', open(H + '/../bench/nano-compile/sums.lean').read())]
G = [(f'b{i}', t[1:]) for i, t in enumerate(attack.T) if t[0] != '+'] + [(f'f{i}', s + 'def m (x : List UInt8) : List UInt8 := put [] (g 3 5 (some 7) none)\n') for i, s in enumerate(s for l in facts.GROUPS.values() for s in l)]
G += [(f'g{i}', grid.HL + grid.text(i, 0) + grid.M) for i in range(0, len(grid.IT), 3 * E)]; MORE = [(f'h{i}', grid.HL + grid.text(i, 0) + grid.M) for i in range(len(grid.IT))]
import sums      # only now: it changes grid's lists
G += [(f's{i}', grid.HL + grid.text(i, 0) + grid.M) for i in range(0, len(grid.IT), E)]; T = dict(F + G); bad = 0
R = check(items([(n, t, t) for n, t in F + G]), jobs=J); c = collections.Counter(x['verdict'] for x in R)
for x in R:
    if x['verdict'] != 'proved' and (x['id'] in dict(F) or x['verdict'] not in ('nano_rejects', 'lean_rejects')): bad += 1; print('PROGRAM', x['id'], x['verdict'], x['detail'][:900], '\n' + T[x['id']])
assert c['proved'] * 6 >= len(R), c
FA = {'fields': lambda t: re.sub(r'(\| (?:S)?\.rect) (\w+) (\w+) =>', r'\1 \3 \2 =>', t), 'args': lambda t: re.sub(r'(?<!\| )(\bS|\bShape|(?<!\w))\.rect (\w+) (\w+)(?! =>)', r'\1.rect \3 \2', t),
      'none': lambda t: re.sub(r'then none else (some \(a - 1\))', r'then \1 else none', t), 'ctor': lambda t: re.sub(r'\| none => (\w+) \| some _ => (\w+)', r'| none => \2 | some _ => \1', t)}
ok = [x['id'] for x in R if x['verdict'] == 'proved']; random.Random(E).shuffle(MORE)
for k, f in FA.items():   # a sample may hold too few programs with the text that a fault changes: more of them, until 12 are proved
    Q = [(n, t) for n, t in MORE if f(t) != t and n not in T]
    while sum(f(T[n]) != T[n] for n in ok) < 12: assert Q, ('too few programs for the fault', k); T.update(Q[:8]); ok += [x['id'] for x in check(items([(n, t, t) for n, t in Q[:8]]), jobs=J) if x['verdict'] == 'proved']; Q = Q[8:]
B = [(f'{k}_{n}', T[n], f(T[n])) for k, f in FA.items() for n in ok if f(T[n]) != T[n]]
Z = check(items(B), jobs=J, timeout=120); z = collections.Counter(x['verdict'] for x in Z); W = {n: (u, t) for n, u, t in B}; pr = [x['id'] for x in Z if x['verdict'] == 'proved']; wrong = 0
for i, x in differ([(i, *W[i]) for i in pr], J).items():
    if x is not None: wrong += 1; print('PROVED, BUT NANO READS ANOTHER PROGRAM', i, 'input', x, '\n' + W[i][0], '\n' + W[i][1])
assert wrong == 0, f'{wrong} times: PROVED, BUT NANO READS ANOTHER PROGRAM'
for k in FA: v = collections.Counter(x['verdict'] for x in Z if x['id'].startswith(k + '_')); print(k, dict(v)); assert v['different'] >= 5 and v['proved'] * 3 <= sum(v.values()), ('the damage is not noticed', k, v)
for x in Z:
    if x['verdict'] in ('timeout', 'tool_bug'): print('NO ANSWER', x['id'], x['verdict'], x['detail'][:300], '\n' + W[x['id']][1])
assert z['timeout'] + z['tool_bug'] == 0, z
print(f'{len(R)} programs with Option or types with fields: {dict(c)}; damaged: {dict(z)}, the {len(pr)} proved ones with equal outputs; {bad} bad'); sys.exit(bad > 0)
