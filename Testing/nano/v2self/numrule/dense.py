#!/usr/bin/env python3
"""dense.py DIR SEED N [NMUT] | dense.py DIR FILE.txt : the number rule (NumSpec) against Lean.  UNPROVEN test glue.
Programs: feat_fuzz.py's dense mode and its mutator, half of them with = ≠ ≤ ≥ ∧ ∨ ¬ in all conditions, or the probes of a feat_hand list, each also with the spellings = ≠ ≤ ≥ ∧ ∨ ¬.  CHECK=path of the built check.lean.  A program nano's front end
accepts => Lean must accept it, `Sem` must give Lean's output on 6 inputs, and the rule's code must agree with the rule.  Exit 1 otherwise.
MODE=order: programs aimed at the order of operands (class Order).  NUMS=1: most variables become plain numbers.  For a list: every verdict is printed.
All modes and the self-tests with planted mistakes: run.sh."""
import os, random, re, subprocess, sys
from multiprocessing import Pool
D, A = os.path.abspath(sys.argv[1]), sys.argv[2:]; os.makedirs(D, exist_ok=True); H = os.path.dirname(os.path.abspath(__file__)); CHECK = os.environ['CHECK']
open(D + '/B2.bin', 'w').close(); os.environ['NANORUN'] = '/bin/false'; os.environ.setdefault('LEAN', 'lean')
sys.argv = ['feat_fuzz', D, A[0] if len(A) > 1 else '0', '0', 'dense']; sys.path.insert(0, H + '/../fuzz')
import feat_fuzz as F
if os.environ.get('NUMS'):
    us = F.Dense.us; F.Dense.us = lambda s: [s.num()] if s.r.random() < .6 else us(s)
PLANT = os.environ.get('PLANT')  # run.sh: CHECK holds a damaged rule, its code is not compared
class Order:
    """small valid-biased defs aimed at the order condition: operator trees and comparisons that mix plain numbers, typed operands and operands holding a
    shift, a `let` or a `match` somewhere (also deep in an argument or a condition), as a result, an argument, a let value, a branch or a scrutinee"""
    def __init__(s, r): s.r, s.n, s.v = r, 0, ['a', 'b']
    def num(s): return s.r.choice(['0', '1', '3', '5', '64', '(1 + 2)', '(3 - 5)', '(if a < b then 1 else 2)', '(if 5 < 7 then 3 else 4)'])
    def typ(s): return s.r.choice([s.r.choice(s.v)] * 4 + ['(h a)', '(h 3)', '(rd [] b)', f'(a + {s.num()})', f'({s.num()} + b)', '(if a < b then a else 7)', '(if a < b then 7 else a)'])
    def ev(s):
        r, t = s.r, s.typ; k = r.random()
        if k < .4: return f'({t()} {r.choice(["<<<", ">>>"])} {r.choice([s.num(), t()])})'
        if k < .5: return f'(h {s.ev()})'
        if k < .6: return f'(if {s.ev()} < {t()} then {t()} else {t()})'
        if k < .7: return f'(if a < b then {t()} else {s.ev()})'
        if k < .8: return f'(h (let z := {t()}; z))'
        if k < .9: return f'(h (match b with | 0 => {s.num()} | _ => {t()}))'
        return f'({t()} + {s.ev()})'
    def tree(s, k):
        if k == 0: x = s.r.random(); return s.num() if x < .3 else s.typ() if x < .72 else s.ev()
        t = f'{s.tree(k - 1)} {s.r.choice("+-*")} {s.tree(s.r.choice([0, 0, k - 1]))}'; return t if s.r.random() < .4 else f'({t})'
    def val(s):
        r = s.r; k = r.random(); t = lambda: s.tree(r.choice([0, 1, 1, 2]))
        if k < .5: return t()
        if k < .7: return f'if {t()} {r.choice(["<", "==", ">", "<=", "!=", "=", "≠", "≤", "≥"])} {t()} then {t()} else {t()}'
        if k < .8: return f'h ({t()})'
        if k < .9: return f'if a < b then {t()} else {t()}'
        return f'match {t()} with | {r.choice("035")} => {t()} | _ => {t()}'
    def program(s):
        out = ''
        for _ in range(s.r.choice([0, 1, 1, 2])):
            s.n += 1; x = s.val(); x = f'({x})' if x.startswith('match') else x
            if s.r.random() < .2: out += f'  let (p{s.n}, q{s.n}) := ({x}, {s.typ()});\n'; s.v += [f'p{s.n}', f'q{s.n}']
            else: out += f'  let k{s.n} := {x};\n'; s.v += [f'k{s.n}'] * 2
        return f'def h (a : UInt64) : UInt64 := a * 3 + 1\ndef g (a b : UInt64) : UInt64 :=\n{out}  {s.val()}\n' + F.WR('o').replace('(x : List UInt8)', '(x : List UInt8) (o : List UInt8)') + F.RD + 'def m (x : List UInt8) : List UInt8 := w x [] (g (r x 0) (r x 8))\n', 'm'
if os.environ.get('MODE') == 'order': F.program = lambda r, feat: Order(r).program()
def check(items, ins, tag):
    """[(name, source)] -> {name: (verdict, values)}"""
    d = f'{D}/{tag}'; os.makedirs(d, exist_ok=True)
    for n, s in items: open(f'{d}/{n}', 'w', newline='').write(s)
    open(d + '.lst', 'w').write(''.join(f'{d}/{n}\n' for n, _ in items)); open(d + '.in', 'w').write(''.join(' '.join(map(str, i)) + '\n' for i in ins))
    p = subprocess.run([CHECK, d + '.lst', d + '.in'], capture_output=True, text=True); assert p.returncode == 0, p.stderr[-500:]
    r = {}
    for l in p.stdout.splitlines():
        h, _, v = l.partition(' = '); w = h.split(' '); assert PLANT or 'CODE DIFFERS' not in h, l
        r[os.path.basename(w[0])] = (w[1], [[int(b) for b in o.split()] if re.fullmatch(r'[\d ]*', o) else o for o in v.split(';')] if v else None)
    assert len(r) == len(items); return r
def job(j):
    k, items, ins, every = j; r = check(items, ins, f'c{k}'); src = dict(items); bad = []
    ask = [(n, src[n]) for n, _ in items if every or r[n][0] == 'ok']
    lean = F.lean_batch((f'{A[0].split("/")[-1]}_{k}', [(n, s, 'm', ins, r[n][0] == 'ok') for n, s in ask])) if ask else {}
    for n, _ in ask:
        if r[n][0] == 'ok' and (lean[n] is None or lean[n] != r[n][1]): bad.append((n, 'STRICT' if lean[n] is None else 'VALUE', src[n], lean[n], r[n][1]))
    return [(n, r[n], (lean[n] is not None) if n in lean else None) for n, _ in items], bad
if __name__ == '__main__':
    if len(A) == 1:
        b = [x.strip('\n') for x in open(A[0]).read().split('====\n')]; W = 'def m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))\n'
        full = [x + '\n' if 'def m ' in x else ('def h (a : UInt64) : UInt64 := a * 3 + 1\n' + (x + '\n' if x.startswith('def ') else f'def g (a b c : UInt64) : UInt64 :=\n{x}\n') + W) for x in b]
        full += [t for t in map(F.respell, full) if t not in full]; b += [x for x in map(F.respell, b) if x not in b]; assert len(b) == len(full)   # each probe again with = ≠ ≤ ≥ ∧ ∨ ¬
        ins = [[0] * 3, [5, 3, 1], [63, 7, 9], [64, 2, 200], [7, 7, 7], [255, 0, 1]]; items = [(f'h{i}', s) for i, s in enumerate(full)]; res, bad = job((0, items, ins, True))
        for (n, r, l), x in zip(res, b): print(f'nano {r[0]:8} Lean {"ok " if l else "REJ"} | {" ".join(x.split())[:150]}')
    else:
        seed, n = int(A[0]), int(A[1]); nm = int(A[2]) if len(A) > 2 else 0; J = []; B = 100
        for k in range(0, n + nm, B):
            r = random.Random(f'{seed}/{k}'); ins = F.inputs(r); it = []
            for i in range(k, k + B): s = F.program(r, 'dense')[0]; s = F.respell(s) if r.random() < .5 else s; it.append((f'p{i}', F.mutate(r, s) if i >= n else s))
            J.append((k // B, it, ins, False))
        with Pool(int(os.environ.get('JOBS', '4'))) as p: out = list(p.imap_unordered(job, J))
        res = [x for o, _ in out for x in o]; bad = [x for _, b in out for x in b]; c = lambda f: sum(1 for x in res if f(x[1]))
        print(f'{len(res)} programs; accepted {c(lambda r: r[0] == "ok")}, refused by the number rule {c(lambda r: r[0] == "num")}; '
              f'wrong accepts {sum(b[1] == "STRICT" for b in bad)}, wrong values {sum(b[1] == "VALUE" for b in bad)}')
        assert 10 * c(lambda r: r[0] == "ok") >= len(res), 'the rule accepts under a tenth of the programs: the test covers little'
    for b in sorted(bad, key=lambda b: len(b[2]))[:12]: print(b[0], b[1], b[3], b[4]); print(b[2])
    sys.exit(1 if bad else 0)
