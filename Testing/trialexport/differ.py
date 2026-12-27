#!/usr/bin/env python3
"""TRIAL: differ.py: runs two versions of a program in Lean, without the proof tool. differ([(id, text1, text2), ..]) gives {id: None, or the first input on which
the two `m` give different outputs}. Inputs: the program's own `-- case (hex)` lines, edge cases, 60 random ones (half of them small bytes)."""
import os, random, re, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__))
def inputs(t):
    r = random.Random(20261228); I = [list(bytes.fromhex(x)) for x in re.findall(r'(?m)^-- case \(hex\): *((?:[0-9a-f]{2} *)*)->', t)]
    I += [[], [0], [1], [255] * 9, list(range(40))]
    return I + [[r.randrange(256) if k % 2 else r.choice([0, 1, 2, 3, 4, 5, 7, 8, 48, 57, 64, 97, 127, 255]) for _ in range(r.randrange(1, 40))] for k in range(60)]
def one(p):
    i, a, b = p; I = inputs(a)
    with tempfile.TemporaryDirectory() as d:
        open(d + '/t.lean', 'w').write(f'import Nano.Main.Prelude\nnamespace A\n{a}\nend A\nnamespace B\n{b}\nend B\n#eval IO.println s!"R {{({I} : List (List UInt8)).findIdx fun x => A.m x != B.m x}}"\n')
        o = subprocess.run(['lean', '--tstack=400000', d + '/t.lean'], capture_output=True, text=True, timeout=600, env=dict(os.environ, LEAN_PATH=os.environ.get('PGLIB', H + '/.lake/build/lib/lean')))
    assert o.returncode == 0, (i, (o.stdout + o.stderr)[-600:]); k = int(re.findall(r'(?m)^R (\d+)$', o.stdout)[-1]); return i, I[k] if k < len(I) else None
def differ(ps, jobs=4):
    with ThreadPoolExecutor(jobs) as p: return dict(p.map(one, ps))
