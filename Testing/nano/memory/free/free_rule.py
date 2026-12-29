#!/usr/bin/env python3
"""free_rule.py WORKDIR: the ownership rule for `free` (free_rule.lean): 16 kinds of a wrong `free` are refused, the 16 right twins accepted; on real blocks (left.lean)
every wrong one goes wrong and no right one does; and two mistakes planted in the rule in Nano/Ownership/Own.lean are found.  Run from the repo root."""
import glob, os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); own = open('Nano/Ownership/Own.lean').read(); T = open(H + '/free_rule.lean').read()
def lean(f, *a): return subprocess.run(['lake', 'env', 'lean', '-Dlinter.unusedVariables=false', '--run', f, *a], cwd='Main', capture_output=True, text=True)
r = lean(H + '/free_rule.lean', W); print(r.stdout.strip()); assert r.returncode == 0 and '0 findings' in r.stdout, r.stdout + r.stderr[-800:]
q = lean(H + '/left.lean', *sorted(glob.glob(W + '/*.wrong') + glob.glob(W + '/*.right'))); assert q.returncode == 0, q.stderr[-500:]
L = dict(l.split('\t') for l in q.stdout.strip().split('\n')); assert len(L) == 32, len(L)
for f, l in L.items(): assert ('freed block' in l or 'prim' in l) == f.endswith('.wrong'), (f, l)
M = {'a word is freed': ('(if p == 10 then (if bget s1 8 == 0 then bget v a &&& 3 else 1) else 1) == 0', '(if p == 10 then 1 else 1) == 0', {'a_word'}),
     'free only borrows': ('else if p == 10 then (if o == 0 then 1 else 4)', 'else if p == 10 then (if o == 0 then 2 else 4)', None)}
for k, (o, n, want) in M.items():
    assert own.count(o) == 1, (k, own.count(o))
    open(W + '/planted.lean', 'w').write('import Nano.Parser.ParSpec\n' + own.replace(o, n) + re.sub(r'(?m)^import .*$', '', T)); r = lean(W + '/planted.lean', W)
    got = set(re.findall(r'FINDING (\w+) wrong', r.stdout)); assert got and (want is None or got == want), (k, got, r.stderr[-500:]); print(f'planted "{k}": {len(got)} wrong programs pass')
print('free_rule: OK')
