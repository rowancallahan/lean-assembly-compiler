#!/usr/bin/env python3
"""share.py DIR [SEED N]: reading one list under several names (Testing/notes/OWN_SHARE.md); run from the repo root after `cd Main && lake build Nano.Main.SemDefs`.
DIR has B2.bin, shim_rv, and optionally GA_arm.bin + shim_arm, N_x86.bin + shim_x86 (as for own/pass.py).
 1. attacks.py and needs.py: the compiler accepts exactly the programs that the rules allow (rules.lean, search over all kinds; its copy of the rules is
    compared with OwnSpec); no a.., b.. or c.. program (one buffer written under one name, read under another) is accepted; an accepted one gives real Lean's output on every target.
 2. planted mistakes: with each of three mistakes in the rules, some attack is accepted whose value changes when writes happen in place.
 3. 4 N random programs: none that the rules allow changes its value when writes happen in place; without the write check (OFF) some do.
UNPROVEN test glue; every failure stops with an assertion."""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
D = os.path.abspath(sys.argv[1]); SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 20261229; N = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
H = 'Testing/nano/memory'; sys.path.insert(0, H); import attacks, needs
IN = [b'', b'\3\5', b'\1', b'\7\0\2']; W = D + '/share'; os.makedirs(W + '/p', exist_ok=True); ENV = dict(os.environ, LEAN_ABORT_ON_PANIC='1')
def sh(c, i=None, **k): return subprocess.run(c, input=i, capture_output=True, **k)
def must(c, **k): r = sh(c, text=True, **k); assert r.returncode == 0, (c, r.stdout[-1500:], r.stderr[-1500:]); return r.stdout
TG = {'rv': (['qemu-riscv64', D + '/shim_rv'], 'B2.bin'), 'arm': (['qemu-aarch64', D + '/shim_arm'], 'GA_arm.bin'), 'x86': ([D + '/shim_x86'], 'N_x86.bin')}
TG = {k: v for k, v in TG.items() if os.path.exists(D + '/' + v[1])}; assert 'rv' in TG
must([H + '/build.sh', W])
P = {k.replace(' ', '_'): t for k, t in (attacks.P | needs.P).items()}; F = {}
for k, t in P.items(): F[k] = f'{W}/p/{k}'; open(F[k], 'w').write(t)
L = must([W + '/files', *F.values()], env=ENV).rstrip('\n').split('\n'); C = L[0].split(); T = {}
for l in L[1:]:
    k, *r = l.split('\t'); T[k] = (dict(zip(C, r[0].split())), r[1], r[2][len('in place: '):]) if len(r) > 1 else None
assert T.keys() == P.keys()
# ---- 1
Z = [k for k in P if k[0] == 'z']; assert len(Z) == 10 and not any(T[k] for k in Z)   # a number for a list or the other way round: refused before the ownership check
def lean_no(k): f = f'{F[k]}.lean'; open(f, 'w').write(open('Nano/Main/Prelude.lean').read() + '\nnamespace T\n' + P[k] + '\nend T\n'); return ': error' in sh(['lean', f], text=True).stdout
with ThreadPoolExecutor(4) as e: assert all(e.map(lean_no, Z))
A = [k for k in P if k[0] in 'abcde']; assert len(A) == 69 and all(T[k] for k in A), [k for k in A if not T[k]]
yes = [k for k in P if T[k] and T[k][0]['123'] == 'yes']; assert not set(yes) & set(A), set(yes) & set(A)
def run(k):
    o = {}
    for t, (run, b) in TG.items():
        c = sh(run + [f'{D}/{b}'], P[k].encode()).stdout
        if not c: continue
        open(f'{F[k]}.{t}', 'wb').write(c); o[t] = [sh(run + [f'{F[k]}.{t}'], i).stdout for i in IN]
    return k, o
with ThreadPoolExecutor(4) as e: R = dict(e.map(run, P))
for k in P: assert set(R[k]) == (set(TG) if k in yes else set()), (k, 'the rules allow it' if k in yes else 'forbidden', 'accepted on', *R[k])
f = W + '/all.lean'; s = open('Nano/Main/Prelude.lean').read()
for i, k in enumerate(yes): s += f'\nnamespace T{i}\n{P[k]}\nend T{i}\n' + ''.join(f'#eval T{i}.m {list(x)}\n' for x in IN)
open(f, 'w').write(s); o = must(['lean', f]); V = [bytes(eval(l)) for l in o.split('\n') if l.startswith('[')]; assert len(V) == len(IN) * len(yes), o[-2000:]
for i, k in enumerate(yes):
    for t in TG: assert R[k][t] == V[len(IN) * i:len(IN) * (i + 1)], (k, t, R[k][t], V[len(IN) * i:len(IN) * (i + 1)])
print(f'fixed: {len(A)} attacks refused, {len(yes)} of {len(P) - len(A)} others accepted = Lean, on', *TG)
# ---- 2
for b, y in ('bad1', 'abc'), ('bad2', 'abc'), ('bad3', 'abc'), ('bad4', 'd'), ('bad5', 'e'), ('off', 'abcde'):   # y: the family aimed at this line
    c = [k for k in A if k[0] in y and T[k][0][b] == 'yes' and T[k][2] != 'same']; assert c, b + ' not found'; print(f'planted mistake {b}: found by {len(c)} attacks')
# ---- 3
with ThreadPoolExecutor(4) as e: Z = list(e.map(lambda j: must([W + '/fuzz', str(SEED + j), str(N)], env=ENV), range(4)))
n = lambda s: [sum(int(x) for x in re.findall(rf'^  {s}: accepts (\d+), wrong \d+$', "\n".join(Z), re.M)), sum(int(x) for x in re.findall(rf'^  {s}: accepts \d+, wrong (\d+)$', "\n".join(Z), re.M))]
a, z = n(r'1\+2\+3'), n('OFF'); assert a[0] > N // 50 and a[1] == 0 and z[1] > 0, (a, z)
print(f'random, seed {SEED}: {4 * N} programs, {a[0]} accepted, {a[1]} wrong; without the write check {z[1]} of {z[0]} wrong')
print('share: OK')
