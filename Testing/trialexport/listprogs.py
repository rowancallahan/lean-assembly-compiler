#!/usr/bin/env python3
"""TRIAL: listprogs.py DIR [JOBS]: programs that take a list of bytes apart (`b :: t`) or build one (`::`, `++`): the cases of Testing/nano/lists and the 60 ordinary programs of
lists/building/people.py, through oracle.py with the program itself as text.  nano's compiler is proved for them; the theorem that nano's program is the user's own Lean function is
NOT there for all: the others count as "compiled, NOT PROVED" in the last line, which gate.sh shows (plan: Testing/notes/PROOF_LISTS.md).
Exit 1 for a different value or a wrong accept, and if fewer of a kind are proved than PROVED says: raise it when the tool learns more."""
import collections, os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); L = H + '/../nano/lists'; D = os.path.abspath(sys.argv[1]); os.makedirs(D, exist_ok=True); sys.path.insert(0, H)
from oracle import check
PROVED = {'apart': 53, 'build': 43, 'people': 16, 'pair': 320, 'text': 110, 'flag': 12}
M = '\ndef m (x : List UInt8) : List UInt8 := '; one = re.compile(r"def f( \(\w+ : List UInt8\) :| : List UInt8 (→|->)) UInt64\s")   # as lists/both.py
P = {}
B = os.path.isdir(L + '/building')      # step 2 of the lists: `::` and `++` as a result
for k, f in [('apart', L + '/cases.txt')] + [('build', L + '/building/bcases.txt')] * B:
    for l in open(f).read().splitlines():
        if '|' not in l or l[0] == '#': continue
        n, s = l.split('|', 1); s = s.replace('@', '\n'); P[f'{k}{len(P)}'] = s if 'def m ' in s else s + M + ('f x' if k == 'build' else 'put [] ' + ('(f x)' if one.search(s) else '1'))
if B:
    t = open(L + '/building/people.py').read(); g = {}; exec(t[t.index('M="def m'):t.index('T=[p+M')], g)
    for _, _, p in g['P']: P[f'people{len(P)}'] = p + g['M']
    t = open(L + '/building/pairs.py').read(); g = {}; exec(t[t.index('IF="if'):t.index('A=both.nano')], g)      # every form with every older feature
    for p in g['T']: P[f'pair{len(P)}'] = p
    sys.path.insert(0, L + '/../texts'); import texts                                                             # constant texts and characters
    for t in texts.T:
        if t[0] == '+': P[f'text{len(P)}'] = t[1:]
for l in open(H + '/flagprogs.txt').read().splitlines()[1:]: P[f'flag{len(P)}'] = l.split('|', 1)[1].replace('@', '\n')
if not B: PROVED = {'apart': 53, 'text': 105, 'flag': 6}      # a branch without `::` and `++` as results
Q = []
for n, s in P.items(): open(f'{D}/{n}.lean', 'w').write(s.rstrip('\n') + '\n'); Q.append((n, f'{D}/{n}.lean', f'{D}/{n}.lean'))
R = check(Q, jobs=int(sys.argv[2]) if len(sys.argv) > 2 else 4); assert len(R) == len(P); bad = 0; C = collections.defaultdict(collections.Counter)
for x in R:
    v = x['verdict']; C[re.sub(r'\d', '', x['id'])]['proved' if v == 'proved' else v if v in ('nano_rejects', 'lean_rejects') else 'NOT PROVED' if v in ('refused', 'timeout') else v] += 1
    if v not in ('proved', 'nano_rejects', 'lean_rejects', 'refused', 'timeout'): bad += 1; print(v, x['id'], x['detail'][:300], '\n' + P[x['id']])
for k, c in C.items(): print(k, dict(c)); assert c['proved'] >= PROVED[k], f'{k}: before {PROVED[k]} proved'
# the counter-test: the user's program changed in one place, nano's text as before: no theorem may come out.  A change that Lean refuses, or that changes no value (`same`), is none
CH = {'byte': (r'(?<!\| )\bb :: ', '7 :: '), 'letter': (r'(puts [^"\n]*"[^"\\\n]*)"', r'\1z"'), 'char': (r"'a'", "'b'"), 'order': (r'\[b, ([^\]]*)\] \+\+', r'[\1, b] ++'), 'side': (r'x \+\+ \[(\S[^\]]*)\]', r'[\1] ++ x'),
      'arm': (r'\| \[\](,? ?\w*) => \[\]', r'| []\1 => [9]')}
W = []; n = 0
for x in R:
    if x['verdict'] != 'proved': continue
    for k, (a, b) in CH.items():
        t = re.sub(a, b, P[x['id']], count=1)
        if t != P[x['id']]: f = f"{D}/x{n}.lean"; open(f, 'w').write(t.rstrip('\n') + '\n'); W.append((f"{k}{n}", f, f"{D}/{x['id']}.lean")); n += 1
X = check(W, jobs=int(sys.argv[2]) if len(sys.argv) > 2 else 4); C2 = collections.defaultdict(collections.Counter)
for x in X: C2[re.sub(r'\d', '', x['id'])][x['verdict']] += 1
for k in CH: print('changed program,', k, dict(C2[k])); assert not B or sum(C2[k].values()) > 5, k
assert not any(c['proved'] for c in C2.values()), [x['id'] for x in X if x['verdict'] == 'proved']
ok, no = (sum(c[v] for c in C.values()) for v in ('proved', 'NOT PROVED'))
print(f'{no} programs with list patterns, `::` or `++`: compiled, NOT PROVED ({ok} proved, {bad} wrong)'); sys.exit(bad > 0)
