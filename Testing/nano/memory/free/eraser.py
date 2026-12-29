#!/usr/bin/env python3
"""eraser.py WORKDIR: the eraser (w24 of stage.nano, after build.py WORKDIR) on trees written by hand: right ones pass, wrong ones are refused; and without any one
of its conditions a wrong tree passes, so that each condition is needed and tested.  Run from the repo root."""
import os, subprocess, sys
W = os.path.abspath(sys.argv[1]); s = open(W + '/new.lean').read(); s = s[:s.rindex('end C')] + 'end C\n'
# trees as words; slots below 10 are the old ones
const = lambda c: [1, c]
loc = lambda q, w=1: [2, q, w]
let = lambda q, w, a, b: [5, q, w, *a, *b]
ite = lambda a, b, t, e: [4, 1, *a, *b, *t, *e]
pair = lambda *l: [6, len(l), *sum(l, [])]
call = lambda *l: [8, 0, len(l), *sum(l, [])]
new = [9, 5]
free = lambda z, q, b: let(z, 1, [9, 10, *loc(q)], b)
A, B = call(const(3)), call(const(4))
GOOD = {
 'nothing inserted': (call(A, B), call(A, B)),
 'a name and its free': (call(A), let(11, 1, A, let(12, 1, call(loc(11)), free(13, 11, loc(12))))),
 'a name in a name': (call(call(A)), let(12, 1, let(11, 1, A, call(loc(11))), call(loc(12)))),
 'two words': (call(pair(A, B)), let(11, 2, pair(A, B), call(loc(11, 2)))),
 'a name in each arm': (ite(A, B, call(A), call(B)), ite(A, B, let(11, 1, A, call(loc(11))), let(12, 1, B, call(loc(12))))),
 'pair of one': ([11, *pair(A, B)], [11, *pair(let(11, 2, pair(A, B), loc(11, 2)))])}
BAD = {   # the condition that alone refuses it: trees
 'used': [(A, let(11, 1, B, A)), (ite(A, B, call(A), B), let(11, 1, A, ite(A, B, call(loc(11)), B))), (ite(A, B, A, A), let(11, 1, A, ite(A, B, loc(11), A))),
          (ite(A, B, new, new), let(11, 1, A, ite(loc(11), B, new, new)))],   # this one would be harmless; the stage never writes it
 'once': [(call(A, A), let(11, 1, A, call(loc(11), loc(11)))), (call(A, A), call(let(11, 1, A, loc(11)), loc(11)))],
 'width': [(call(pair(A, B)), let(11, 2, pair(A, B), call(loc(11))))],
 'new slot': [(call(B), let(11, 1, A, let(11, 1, B, call(loc(11))))), (call(pair(A, B), A), let(11, 2, pair(A, B), let(12, 1, A, call(loc(11, 2), loc(12)))))],
 'free': [(call(A), let(11, 2, [9, 10, *loc(3)], call(A))), (call(A), let(11, 1, [9, 10, *loc(3, 2)], call(A))), (call(A), let(11, 1, [9, 10, 1, 3, 1], call(A)))],
 '': [(call(A), call(B)), (call(A), let(11, 1, A, free(11, 3, call(loc(11))))), (call(A, B), let(11, 1, A, let(12, 1, B, call(loc(12), loc(11))))), (call(A), let(3, 1, A, call(loc(3)))), (call(A), call(loc(11))),
      (call(A, A), call(loc(11), let(11, 1, A, loc(11))))]}
CUT = {   # the condition taken out of w24
 'used': ('if w11 16777216 z v 1 q == 1 then', 'if w11 16777216 z v 1 q < 2 then'),
 'once': ('(bset e (2 * q) 1)', 'e'),
 'width': ('if bget z (d - 1) == bget z (y + 2) then 1 else k0', 'if bget z (d - 1) == bget z (y + 2) then 1 else 1'),
 'new slot': ('if bget e (2 * q) == 0 then w27', 'if bget e (2 * q) < 1000 then w27'),
 'free': ('||| (bget z (y + 7) ^^^ 1)) == 0 then', '||| (bget z (y + 7) ^^^ 1)) < 1000 then')}
def ask(text, trees):
    lit = lambda l: '#[' + ', '.join(map(str, l)) + ']'
    open(W + '/eraser.lean', 'w').write(text + ''.join(f'\n#eval C.w24 100000 {lit(x)} {lit(z)} 10 0 0 1 0 bnew' for x, z in trees))
    r = subprocess.run(['lean', '-Dlinter.unusedVariables=false', W + '/eraser.lean'], capture_output=True, text=True); a = r.stdout.split(); assert r.returncode == 0 and len(a) == len(trees) and set(a) <= {'0', '1'}, r.stdout[-800:]
    return [int(c) for c in a]
names = [*GOOD, *(f'{c or "other"} {i}' for c, l in BAD.items() for i in range(len(l)))]; trees = [*GOOD.values(), *sum(BAD.values(), [])]; want = [1] * len(GOOD) + [0] * (len(trees) - len(GOOD))
got = ask(s, trees); assert got == want, [(n, g) for n, g, w in zip(names, got, want) if g != w]
for c, (o, n) in CUT.items():
    assert s.count(o) == 1, (c, s.count(o)); got = ask(s.replace(o, n), trees); more = {k for k, g, w in zip(names, got, want) if g != w}
    assert more == {f'{c} {i}' for i in range(len(BAD[c]))}, (c, more)
    print(f'without "{c}": {len(more)} wrong trees pass, the others not')
print('eraser: OK,', len(GOOD), 'right and', len(trees) - len(GOOD), 'wrong trees')
