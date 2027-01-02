#!/usr/bin/env python3
"""eraser.py WORKDIR: the eraser `w24` and the check of the scopes `w33` (after build.py WORKDIR) on trees written by hand: right ones pass, wrong ones are refused; and
without any one of their conditions a wrong tree passes, so that each condition is needed and tested.  Run from the repo root."""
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
 'a name for the number ten': (call(const(10)), let(11, 1, const(10), call(loc(11)))),
 'a name in front of CONTINUE': ([11, *call(A)], let(11, 1, A, [11, *call(loc(11))])),
 'a pair of one in a value': (call(A), let(11, 1, pair(A), call(loc(11)))),
 'a pair of one of the old program': (call(pair(A), A), call(pair(A), let(11, 1, A, loc(11)))),
 'its value in a pair of one': (call(pair(A)), let(11, 1, pair(pair(A)), call(loc(11)))),
 'a pair of one in it': (call(pair(A)), let(11, 1, A, call(pair(loc(11)))))}
BAD = {   # the condition that alone refuses it: trees
 'never used': [(A, let(11, 1, B, A))],
 'used': [(ite(A, B, call(A), B), let(11, 1, A, ite(A, B, call(loc(11)), B))), (ite(A, B, A, A), let(11, 1, A, ite(A, B, loc(11), A))),
          (ite(A, B, new, new), let(11, 1, A, ite(loc(11), B, new, new)))],   # this one would be harmless; the stage never writes it
 'one place': [(call(A, A), let(11, 1, A, call(loc(11), loc(11)))), (call(A, A), call(let(11, 1, A, loc(11)), loc(11)))],
 'old let': [(let(5, 1, B, loc(5)), let(11, 1, loc(5), let(5, 1, B, loc(11))))],
 'only freed': [(B, let(11, 1, A, free(12, 11, B)))],
 'continue': [([11, *A], let(11, 1, [11, *A], loc(11)))],
 'pair of one': [(call(pair(A)), let(11, 1, pair(A), call(loc(11))))],   # it would be harmless; the stage writes a pair of one around it
 'width': [(call(pair(A, B)), let(11, 2, pair(A, B), call(loc(11))))],
 'new slot': [(call(B), let(11, 1, A, let(11, 1, B, call(loc(11))))), (call(pair(A, B), A), let(11, 2, pair(A, B), let(12, 1, A, call(loc(11, 2), loc(12)))))],
 'free': [(call(A), let(11, 2, [9, 10, *loc(3)], call(A))), (call(A), let(11, 1, [9, 10, *loc(3, 2)], call(A))), (call(A), let(11, 1, [9, 10, 1, 3, 1], call(A)))],
 '': [([11, *A], pair([11, *A])), (call(A), call(pair(A))), (call(pair(A)), call(A)), (call(pair(A)), call(pair(B))), (call(A), let(11, 1, pair(pair(A)), call(loc(11)))),
      ([11, *pair(A, B)], [11, *pair(let(11, 2, pair(A, B), loc(11, 2)))]), (call(A), call(B)), (call(A), let(11, 1, A, free(11, 3, call(loc(11))))), (call(A, B), let(11, 1, A, let(12, 1, B, call(loc(12), loc(11))))), (call(A), let(3, 1, A, call(loc(3)))), (call(A), call(loc(11))),
      (call(A, A), call(loc(11), let(11, 1, A, loc(11))))]}
CUT = {   # the condition taken out; a name that is only freed is also never used
 'never used': ('if u == 0 then 0 else w24', 'if u == 99 then 0 else w24', 'only freed 0'),
 'used': ('if (if c == 4 then 1 else if c == 5 then (if p < b', 'if (if c == 4 then 0 else if c == 5 then (if p < b'),
 'one place': ('if bget e (4 * q + 2) == y then', 'if bget e (4 * q + 2) != 0 then'),
 'old let': ('else if c == 5 then (if p < b then 1 else 0)', 'else if c == 5 then (if p < b then 0 else 0)'),
 'only freed': ('(if c == 5 then w32 z y else 1) == 0 then w11', '(if c == 5 then 1 else 1) == 0 then w11'),
 'continue': ('(if c == 11 then k else 0) == 0', '(if c == 11 then 0 else 0) == 0'),
 'pair of one': ('(if (bget z d ^^^ 6) ||| (bget z (d + 1) ^^^ 1) == 0 then d + 2 else d)', '(if bget x i == 6 then d else if (bget z d ^^^ 6) ||| (bget z (d + 1) ^^^ 1) == 0 then d + 2 else d)', 'its value in a pair of one'),   # that one is right: it is refused then
 'width': ('if bget z (d - 1) == bget z (y + 2) then 1 else 0', 'if bget z (d - 1) == bget z (y + 2) then 1 else 1'),
 'new slot': ('if bget e (4 * q) == 0 then w27', 'if bget e (4 * q) < 1000 then w27'),
 'free': ('||| (bget z (y + 7) ^^^ 1)) == 0 then', '||| (bget z (y + 7) ^^^ 1)) < 1000 then')}
# the scopes, one tree each: slots 0 .. 2 are parameters, 3 .. 9 old, 10 .. new; the def is number 7
me = lambda *l: [8, 7, len(l), *sum(l, [])]
SGOOD = {'of a parameter': free(11, 2, A), 'in scope': let(5, 1, A, free(11, 5, B)), 'in both arms': ite(A, B, let(5, 1, A, free(11, 5, B)), let(5, 1, B, free(12, 5, A))),
 'under two names': let(5, 1, A, let(6, 1, B, free(11, 6, free(12, 5, A)))), 'an old slot again': let(5, 1, A, let(5, 1, B, free(11, 5, A))), 'a pair of one in a let': let(5, 1, pair(A), B), 'a pair of one': call(pair(A)),
 'a pair': call(pair(A, B)), 'the def itself': me(loc(0), A), 'a new name': let(11, 1, A, loc(11))}
SBAD = {'set': [free(11, 5, B)], 'begun': [let(5, 1, free(11, 5, A), B)], 'over': [ite(A, B, let(5, 1, A, loc(5)), free(11, 5, B)), call(let(5, 1, A, B), free(11, 5, B))],
 'new slot': [let(11, 1, A, let(11, 1, B, loc(11))), call(let(11, 1, A, loc(11)), let(11, 1, B, loc(11)))],
 'fuel': [me(const(3)), me(loc(1), A), me(loc(0, 2))]}
SCUT = {'set': ('if a == 0 then 0 else if a <', 'if a == 0 then 1 else if a <'), 'begun': ('if a < bget e (2 * k + 1) then', 'if a < 4294967296 then'),
 'over': ('(if bget e (2 * k - 1) < a then 1 else 0)', '1'), 'new slot': ('(if g == 1 then bget e (4 * s) else 0) == 0', '(if g == 9 then bget e (4 * s) else 0) == 0'),
 'fuel': ('((bget z (y + 3) ^^^ 2) ||| bget z (y + 4)) ||| (bget z (y + 5) ^^^ 1) else 0', '0 else 0')}
lit = lambda l: '#[' + ', '.join(map(str, l)) + ']'
def ask(text, calls):
    open(W + '/eraser.lean', 'w').write(text + ''.join(f'\n#eval C.{c}' for c in calls))
    r = subprocess.run(['lean', '-Dlinter.unusedVariables=false', W + '/eraser.lean'], capture_output=True, text=True); a = r.stdout.split(); assert r.returncode == 0 and len(a) == len(calls) and set(a) <= {'0', '1'}, r.stdout[-800:]
    return [int(c) for c in a]
def check(what, good, bad, cut, call):
    names = [*good, *(f'{c or "other"} {i}' for c, l in bad.items() for i in range(len(l)))]; calls = [call(t) for t in [*good.values(), *sum(bad.values(), [])]]; want = [1] * len(good) + [0] * (len(calls) - len(good))
    got = ask(s, calls); assert got == want, [(n, g) for n, g, w in zip(names, got, want) if g != w]
    for c, (o, n, *also) in cut.items():
        assert s.count(o) == 1, (c, s.count(o)); got = ask(s.replace(o, n), calls); more = {k for k, g, w in zip(names, got, want) if g != w}
        assert more == {f'{c} {i}' for i in range(len(bad[c]))} | set(also), (c, more)
        print(f'{what} without "{c}": {len(more)} wrong trees pass, the others not')
    assert set(bad) - {''} == set(cut); print(f'{what}: OK, {len(good)} right and {len(calls) - len(good)} wrong trees')
check('eraser', GOOD, BAD, CUT, lambda t: f'w24 100000 {lit(t[0])} {lit(t[1])} 10 0 0 1 0 bnew')
check('scopes', SGOOD, SBAD, SCUT, lambda t: f'w33 100000 {lit([20, *t])} 1 1 10 3 7 bnew')   # word 0 is no place of a node
