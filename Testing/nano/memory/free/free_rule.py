#!/usr/bin/env python3
"""free_rule.py WORKDIR: the rules for `free` (free_rule.lean): 22 kinds of a wrong `free` are refused, the 22 right twins accepted; on real blocks (left.lean)
every wrong one goes wrong and no right one does; and four mistakes planted in the rules in Nano/Ownership are found.  Run from the repo root."""
import glob, os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); own = ''.join(open(f'Nano/Ownership/{f}.lean').read() for f in ('Own', 'Erase', 'Drop')); T = open(H + '/free_rule.lean').read()
def lean(f, *a): return subprocess.run(['lake', 'env', 'lean', '-Dlinter.unusedVariables=false', '--run', f, *a], cwd='Main', capture_output=True, text=True)
r = lean(H + '/free_rule.lean', W); print(r.stdout.strip()); assert r.returncode == 0 and '0 findings' in r.stdout, r.stdout + r.stderr[-800:]
q = lean(H + '/left.lean', *sorted(glob.glob(W + '/*.wrong') + glob.glob(W + '/*.right'))); assert q.returncode == 0, q.stderr[-500:]
L = dict(l.split('\t') for l in q.stdout.strip().split('\n')); assert len(L) == 44, len(L)
for f, l in L.items(): assert ('freed block' in l or 'prim' in l) == f.endswith('.wrong'), (f, l)
FREE = ('(if p == 10 then (if bget s1 8 == 0 then bget v a &&& 3 else 1) else 1) == 0', '(if p == 10 then 1 else 1) == 0'); WORD = ('(if o1 s 3 == 0 then 1 else 0) else o12', '1 else o12')
OWNED = {'a_word_parameter', 'a_word_parameter_of_two', 'a_word_as_the_next_state'}
SCOPE = ('if (if w32 z y == 0 then w34 e1 (bget z (y + 6)) p else 1) == 0 then 0 else', ''); OUT = {'set_in_one_branch_only', 'never_set'}
M = {'a word is freed (three checks refuse it)': ([FREE, WORD, SCOPE], {'a_word', *OWNED, *OUT}), 'a word reaches an owned place': ([WORD], OWNED),
     'free only borrows': ([('else if p == 10 then (if o == 0 then 1 else 4)', 'else if p == 10 then (if o == 0 then 2 else 4)')], None),
     'no scopes': ([SCOPE], {'set_in_one_branch_only'})}
for k, (R, want) in M.items():
    t = own
    for o, n in R: assert own.count(o) == 1, (k, own.count(o)); t = t.replace(o, n)
    open(W + '/planted.lean', 'w').write('import Nano.Parser.ParSpec\nimport Nano.Main.Chain\n' + re.sub(r'(?m)^import .*$', '', t + T)); r = lean(W + '/planted.lean', W)
    assert 'free_rule: 22 wrong' in r.stdout, (k, 'the changed file does not run', r.stdout[-800:], r.stderr[-300:])
    got = set(re.findall(r'FINDING (\w+) wrong', r.stdout)); assert got and (want is None or got == want), (k, got, r.stderr[-500:]); print(f'planted "{k}": {len(got)} wrong programs pass')
print('free_rule: OK')
