#!/usr/bin/env python3
"""compare.py WORKDIR [COMPILER] FILE..: programs compiled without frees and by the compiler (build.py WORKDIR; COMPILER = new): accepted alike, same status and output
on five inputs, the compiler's check never says no (COMPILER = `strict`), and no block left at the end (left.lean) but by the programs KNOWN (a list used up in one arm of
an `if` that is itself a value: arm_in_value.lean, and via_*if* of losses.py).  Every difference is printed and gives exit 1; run from the repo root."""
import os, re, resource, subprocess, sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
KNOWN = re.compile(r'/(arm_in_value|via_(ifs?|if_call|call_if|if_pair)_(push|set|call|in_if)(_loop)?)\.lean$')
def cap(): resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))   # a stage that runs away is stopped
W = os.path.abspath(sys.argv[1]); a = sys.argv[2:]; NEW = 'new' if os.path.exists(a[0]) else a.pop(0); D = W + '/cmp_' + NEW; os.makedirs(D, exist_ok=True)
X = [bytes(x) for x in ([1, 2], [200, 100], [4, 60, 3], [0, 0], list(range(9, 60)))]
for k, x in enumerate(X): open(f'{D}/in{k}', 'wb').write(x)
def text(f): return '\n'.join(l for l in re.sub(r'/-.*?-/', '', open(f).read(), flags=re.S).split('\n') if not l.startswith('--')).encode()
def run(code, k, out):
    if os.path.exists(out): os.remove(out)
    e = subprocess.run([W + '/nanorun', code, f'{D}/in{k}', out, '1500'], capture_output=True, text=True, timeout=60).stderr; m = re.search(r'a0 = (-?\d+)', e); assert m, (code, e)
    return m[1], open(out, 'rb').read() if m[1] in '01' else b''
def one(kf):
    k, f = kf; b = f'{D}/{k}'; t = text(f)
    old, new, strict, ast = [subprocess.run([f'{W}/{p}', *m], input=t, capture_output=True, preexec_fn=cap).stdout for p, m in (('plain', []), (NEW, []), ('strict' if NEW == 'new' else NEW, []), (NEW, ['own']))]
    if bool(old) != bool(new): return 'ACCEPT DIFFERS', f, ''
    if not old: return 'refused by both', f, ''
    if new != strict: return 'THE CHECK SAYS NO', f, ''
    for e, c in (('.o', old), ('.n', new), ('.ast', ast)): open(b + e, 'wb').write(c)
    r = 'same'
    for j in range(len(X)):
        p, q = run(b + '.o', j, b + '.out'), run(b + '.n', j, b + '.out')
        if p != q:
            if p[0] != '-1': return ('OUT OF MEMORY' if q[0] == '-1' else 'WRONG VALUE'), f, f'input {j}: {p} {q}'
            r = 'same, where the one without frees has enough memory'
    return r, f, b + '.ast'
with ThreadPoolExecutor(4) as e: R = list(e.map(one, enumerate(a)))
ok = [r for r in R if r[0][:4] == 'same']; left = []
for i in range(0, len(ok), 100):
    q = subprocess.run(['lake', 'env', 'lean', '--run', '../Testing/nano/memory/free/left.lean', *[r[2] for r in ok[i:i + 100]]], cwd='Main', capture_output=True, text=True); assert q.returncode == 0, q.stderr[-500:]
    left += [l.split('\t')[1] for l in q.stdout.strip().split('\n')]
assert len(left) == len(ok); bad = [(r[1], l) for r, l in zip(ok, left) if any(w != 'cap' and not w.startswith('0/') for w in l.split(' '))]
print(dict(Counter(r[0] for r in R))); [print(*r) for r in R if r[0].isupper()]
known = [b for b in bad if KNOWN.search(b[0])]; bad = [b for b in bad if b not in known]; asked = sum(bool(KNOWN.search(os.path.abspath(f))) for f in a)
print('programs that leave blocks:', len(bad)); [print(' ', *b) for b in bad]
if NEW == 'new': assert len(known) == asked, ('one of KNOWN leaves no block any more: take it out', asked, len(known))
print('known ones that do:', len(known))
sys.exit(1 if bad or any(r[0].isupper() for r in R) else 0)
