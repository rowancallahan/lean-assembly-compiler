#!/usr/bin/env python3
"""NAT-TRIAL: cost.py: instructions per operation (in a loop of 1000 rounds, minus the empty loop) and code bytes per use, for UInt64 / Nat / Int"""
import subprocess, tempfile, os
from concurrent.futures import ThreadPoolExecutor
from run import run
H = os.path.dirname(os.path.abspath(__file__))
T = {'UInt64': ('rd x i', 'a'), 'Nat': ('(rd x i).toNat', 'a.toUInt64'), 'Int': ('((rd x i).toNat : Int)', 'a.natAbs.toUInt64')}
def build(t, uses):
    g, o = T[t]; d = tempfile.mkdtemp()
    body = ''.join(f'let c := {u}; ' for u in uses)
    open(d + '/t.lean', 'w').write(f'''import ProofGen
namespace NanoUser
def go : Nat → {t} → {t} → {t}
  | 0, a, b => a
  | n + 1, a, b => let c := a; {body}go n c b
def m (x : List UInt8) : List UInt8 := let i : UInt64 := 0; let b : {t} := {g}; let a := go 1000 (b + 40) b; put [] ({o})
end NanoUser
namespace NanoUser
nano_prove gen "{d}/t"
''')
    r = subprocess.run(['lean', '--tstack=400000', '-DElab.async=false', '-DmaxRecDepth=100000', d + '/t.lean'], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=H + '/../trialexport/.lake/build/lib/lean', NANO_TEXT='skip'))
    assert 'nano_prove ok' in r.stdout, r.stdout[:1500]
    subprocess.run([H + '/nr.sh', d + '/t.nano'], check=True, capture_output=True)
    s, n, _ = run(d + '/t.bin', bytes([1])); assert s in (0, 1), (t, uses, s)
    return n, os.path.getsize(d + '/t.bin')
OPS = ['c + b', 'c * b', 'c - b', 'c / b', 'c % b', '(if c < b then b else c)']
def row(o):
    out = [f'{o:26}']
    for t in T:
        n0, _ = build(t, []); n1, b1 = build(t, [o]); _, b2 = build(t, [o, o]); out.append(f'{t}: {(n1 - n0) / 1000:5.1f} instr {b2 - b1:4} bytes')
    return '  '.join(out)
if __name__ == '__main__':
    with ThreadPoolExecutor(2) as p:
        for l in p.map(row, OPS): print(l, flush=True)
    print('empty loop, instructions per round:', build('UInt64', [])[0] / 1000)
