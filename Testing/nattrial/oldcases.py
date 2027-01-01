#!/usr/bin/env python3
"""NAT-TRIAL: oldcases.py [JOBS]: ProofGen's own cases (structures, enums, Option, do, narrow words) through ProofGen: proof, B2, 50 inputs against Lean's `m`"""
import sys, os, re, random, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
from run import run
H = os.path.dirname(os.path.abspath(__file__)); T = H + '/../trialexport'
P = [('trial ' + f, open(f'{T}/{f}.lean').read()) for f in ['PtUser', 'SumUser', 'narrow/U32', 'narrow/U8', 'narrow/I64']]
J = int(sys.argv[1]) if len(sys.argv) > 1 else 2
sys.argv = ['cases']; sys.path.insert(0, T); import cases; P += cases.CASES
random.seed(20261226)
INS = [[], [0], [7], [255] * 9, list(range(40))] + [[random.randrange(256) for _ in range(random.randrange(1, 60))] for _ in range(45)]
def one(p):
    name, src = p; src = '\n'.join(l for l in src.split('\n') if not l.startswith('import '))
    with tempfile.TemporaryDirectory() as d:
        open(d + '/t.lean', 'w').write(f'import ProofGen\nnamespace NanoUser\n{src}\n\nend NanoUser\nnamespace NanoUser\nnano_prove gen "{d}/t"\n')
        env = dict(os.environ, LEAN_PATH=os.environ.get('PGLIB', H + '/../trialexport/.lake/build/lib/lean'), NANO_TEXT='skip')
        r = subprocess.run(['lean', '--tstack=400000', '-DElab.async=false', '-DmaxRecDepth=100000', '-o', 't.olean', 't.lean'], capture_output=True, text=True, env=env, cwd=d)
        k = re.search(r'nano_prove ok: [^;]*; m = ([^;]*);', r.stdout)
        if not k: return name, 'FAILED ' + (re.search(r'error[^\n]*(\n[^\n]*)?', r.stdout) or [r.stdout[:300] + r.stderr[:300]])[0][:400]
        c = subprocess.run([H + '/nr.sh', d + '/t.nano'], capture_output=True, text=True)
        assert c.returncode == 0 or c.stdout.startswith('REJECTED '), ('nano did not run: this is no refusal', name, c.returncode, c.stderr[-500:])
        if c.returncode: return name, 'FAILED B2 rejects the text'
        open(d + '/ev.lean', 'w').write('import t\n' + ''.join(f'#eval {k[1]} {i}\n' for i in INS))
        r = subprocess.run(['lean', d + '/ev.lean'], capture_output=True, text=True, env=dict(env, LEAN_PATH=d + ':' + env['LEAN_PATH'])); assert r.returncode == 0, r.stdout[:800]
        want = [bytes(eval(l)) for l in r.stdout.replace(',\n', ',').splitlines()]; assert len(want) == len(INS); st = 0
        for i, w in zip(INS, want):
            s, _, out = run(d + '/t.bin', bytes(i))
            if s == -12: st += 1
            else: assert out == w, ('WRONG ANSWER', name, i, out, w)
        return name, f'ok, {st} stops'
if __name__ == '__main__':
    with ThreadPoolExecutor(J) as p: res = list(p.map(one, P))
    bad = [x for x in res if x[1] != 'ok, 0 stops']; print(len(res), 'programs,', len(res) - len(bad), 'proved and equal on 50 inputs')
    for x in bad: print(x)
