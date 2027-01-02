#!/usr/bin/env python3
"""TRIAL PROTOTYPE: the accept cases of the two earlier prototypes through run.sh (50 inputs each, RISC-V code on nanorun vs Lean's m).
The cases are in cases_struct.py and cases_enum.py beside this file: copies, byte for byte, of Testing/nano/struct/cases.py at b838437d8f495c8ecfd0d81ce121d53b7568a7d2 (keep_round1_protostruct) and of
Testing/nano/enum/enum_probe.py at 0c69bd35be88187e32cb987134e6fae6b44d73a2 (keep_round1_protoenum).  A refusal is counted and printed; a
wrong output (or any other failure of a case that was translated) stops with an error. usage: cases.py [WORKDIR]"""
import os, subprocess, sys, tempfile
from multiprocessing import Pool
T = os.path.dirname(os.path.abspath(__file__)); W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
def text(n): p = f'{T}/{n}'; assert os.path.exists(p), f'missing: {p}'; return open(p).read()
a = {}; exec(text('cases_struct.py'), a)
s = text('cases_enum.py'); b = {}; exec(s[s.index('C3 ='):s.index('\ndef lean(')], b)
CASES = [('struct ' + c[0], c[1]) for c in a['ACCEPT']] + [('enum ' + p[1], p[2]) for p in b['P'] if p[0] == 'ok']
BUF = 'structure P where\n  a : UInt64\n  b : Buf\n'
CASES += [('buf field through match', BUF + 'def f (p : P) : P := match p with | ⟨a, b⟩ => ⟨a, bpush b a⟩\ndef m (s : List UInt8) : List UInt8 := match f (P.mk (rd s 0) bnew) with | ⟨_, b⟩ => put [] (bget b 0)\n'),
  ('buf field through projections', BUF + 'def f (p : P) : P := { p with b := bpush p.b p.a }\ndef m (s : List UInt8) : List UInt8 := let p := f (P.mk (rd s 0) bnew)\n  put [] (bget p.b 0)\n')]
def go(k):
    d = f'{W}/k{k}'; os.makedirs(d, exist_ok=True); open(f'{d}/K{k}.lean', 'w').write('import Nano.Main.Prelude\n' + CASES[k][1])
    r = subprocess.run([T + '/run.sh', f'{d}/K{k}.lean', d + '/w'], capture_output=True, text=True); return r.returncode, r.stdout + r.stderr
if __name__ == '__main__':
    n = {}
    with Pool(3) as p:
        for (name, _), (rc, out) in zip(CASES, p.imap(go, range(len(CASES)))):
            assert rc == 0 or 'AssertionError' not in out, name + '\n' + out
            g = name.split()[0]; x = n.setdefault(g, [0, 0]); x[rc != 0] += 1
            if rc: print('refused:', name, '|', out.strip().splitlines()[-1][:120])
    print({g: f'{x[0]} equal to Lean, {x[1]} refused' for g, x in n.items()})
