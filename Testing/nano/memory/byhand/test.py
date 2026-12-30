#!/usr/bin/env python3
"""test.py DIR: the compiler with routines written by hand (Nano/Main/ByHand.lean, Testing/notes/MEMORY_INTERFACE.md).  DIR has B2.bin.
1. with the empty table the bytes are B2.bin's;  2. with routines the values are those without them, and those of this file, on RISC-V and ARM;
3. a list that gets full stops both alike;  4. 100,000 rounds of a routine that takes and gives back a block;  5. every refusal, with its reason;
6. the parser's run that Nano/Tests/ByHand/Applies assumes."""
import os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
D = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(H + '/../../../..'); P = H + '/programs/'; SEED = 5
os.makedirs(D, exist_ok=True)
sh = lambda *c, **k: subprocess.run(c, check=True, capture_output=True, **k).stdout
sh('gcc', '-O2', '-o', D + '/nanorun', R + '/Testing/nano/v2self/run/nanorun.c')
sh('aarch64-linux-gnu-gcc', '-O2', '-static', R + '/Testing/nano/v2self/run/shim/shim_arm.c', '-o', D + '/shim_arm')

def compile_(target, jobs):
    """jobs: (table, file, name of the code); the compiler's answers"""
    a = [x for t, f, o in jobs for x in (t, P + f, f'{D}/{o}')]
    out = sh('lake', 'env', 'lean', '--run', H + '/with.lean', target, *a, cwd=R + '/Main').decode().split('\n')[:-1]
    assert len(out) == len(jobs), out
    return out
def run(code, x, target='rv'):
    """(how it stopped, output, instructions)"""
    open(D + '/in', 'wb').write(x); open(D + '/out', 'wb').write(b'')
    if target == 'arm':
        r = subprocess.run(['qemu-aarch64', D + '/shim_arm', D + '/' + code], input=x, capture_output=True, timeout=600); e = r.stderr.decode()
        assert 'status ' in e, (r.returncode, e)
        return int(e.split('status ')[1].split(',')[0]), r.stdout, 0
    e = subprocess.run([D + '/nanorun', D + '/' + code, D + '/in', D + '/out', '2000'], capture_output=True, text=True, timeout=600).stderr
    assert 'a0 = ' in e, e
    return int(e.split('a0 = ')[1].split()[0]), open(D + '/out', 'rb').read(), int(e.split(', ')[-1].split()[0])

progs = ['all', 'full', 'rounds']; tab = {'all': 'all', 'full': 'app', 'rounds': 'dot'}
jobs = [(t, p + '.nano', f'{p}.{n}') for p in progs for t, n in (('none', 'none'), (tab[p], 'hand'))]
for out in ThreadPoolExecutor(2).map(lambda g: compile_(g, [(t, f, f'{o}.{g}') for t, f, o in jobs]), ('rv', 'arm')): assert all(x.endswith(' bytes') for x in out), out
# 1
for p in progs:
    r = subprocess.run([D + '/nanorun', D + '/B2.bin', f'{P}{p}.nano', D + '/b2', '2000'], capture_output=True, text=True).stderr
    assert 'a0 = 0' in r, r
    assert open(D + '/b2', 'rb').read() == open(f'{D}/{p}.none.rv', 'rb').read(), p
    assert open(f'{D}/{p}.hand.rv', 'rb').read() != open(f'{D}/{p}.none.rv', 'rb').read(), p
print('byhand: with the empty table the code is that of B2.bin, 3 programs')

# 2: what programs/all.nano computes
def value(x):
    k = x[0] if x else 0; a = list(x[1:1001])
    h = (a + a)[k:][:300]; f = (h + a)[1:]
    if len(f) > 1: f[0], f[1] = f[1], f[0]
    return bytes(w & 255 for w in h + f + [len(a) * 3 + len(h) * 5] + f[:7])
random.seed(SEED); byte = lambda: random.randrange(256)
ins = [b'', b'\0', b'\1', b'\xffa', b'\1a', b'\2ab', b'\3ab', b'\4ab', b'\5ab', b'\0abc', b'\0' + bytes(150), b'\0' + bytes(149), b'\0' + bytes(151)]
ins += [bytes([random.choice([0, 1, 5, 200, 255])] + [byte() for _ in range(random.choice([3, 150, 200, 300, 900]))]) for _ in range(40)]
n0 = n1 = 0
for x in ins:
    want = value(x)
    for target in ('rv', 'arm'):
        a = run(f'all.none.{target}', x, target); b = run(f'all.hand.{target}', x, target)
        assert a[:2] == (0, want) and b[:2] == (0, want), (target, x, a, b, want)
        if target == 'rv': n0 += a[2]; n1 += b[2]
print(f'byhand: swap01, dot2 and app give the values of the program without them on {len(ins)} inputs, RISC-V and ARM; {n0} -> {n1} instructions')
# 3
for k, stop in ((0, 0), (3, 0), (21, 0), (22, -2), (30, -2)):
    for target in ('rv', 'arm'):
        a = run(f'full.none.{target}', bytes([k, 9]), target); b = run(f'full.hand.{target}', bytes([k, 9]), target)
        assert a[:2] == b[:2] and a[0] == stop, (target, k, a, b)
print('byhand: a list that gets full stops the routine as it stops the def')
# 4
def rounds(i, r):
    for _ in range(100000): r = (r + i * 3 + r * i) % 2**64; i = (i + 1) % 2**64
    return bytes(r >> k & 255 for k in (0, 8, 16))
for x in (b'ab', b'\0\1', b'\xff\xfe'):
    want = rounds(*x)
    for c in ('none', 'hand'): r = run(f'rounds.{c}.rv', x); assert r[:2] == (0, want), (c, x, r, want)
print('byhand: 100,000 blocks taken and given back in 2000 MB')
# 5
want = [('dot', 'full.nano', 'dot2: no def of the program is this one'), ('all', 'changed.nano', 'swap01: no def of the program is this one'), ('twice', 'rounds.nano', 'two routines for one def'),
        ('given', 'all.nano', 'app: the compiler has the arguments as [0, 1, 2, 2, 0] (0 a word, 1 given, 2 lent), the routine as [0, 1, 1, 1, 0]')]
for out in ThreadPoolExecutor(2).map(lambda g: compile_(g, [(t, f, 'refused') for t, f, _ in want]), ('rv', 'arm')): assert out == ['refused: ' + w for *_, w in want], out
assert not os.path.exists(D + '/refused')
print(f'byhand: {len(want)} tables refused with their reasons')
# 6
print('byhand: the assumption of Nano/Tests/ByHand/Applies, run:', sh('lake', 'env', 'lean', '--run', H + '/applies.lean', cwd=R + '/Main').decode().strip())
