#!/usr/bin/env python3
"""J-level divu/remu check for the J -> x86-64 translator (UNPROVEN glue; the D1 block, X86K/JX86.lean `e117`).
As native_arm/edge_j/divrem_j.py: compiles native_arm/edge_j/mulj.lean (out = a * b) with B2 under nanorun, patches
its one RV `mul` word to `divu` / `remu`, translates it, and checks per input: RISC-V run (nanorun) == translated
x86-64 run (shim_x86, native) == Python model (divu x/0 = 2^64-1, remu x%0 = x).
usage: divrem_x86.py WORK N SEED   (WORK holds nanorun, shim_x86, jx86_rv.bin, from test_jx86.sh)"""
import os, sys, random, struct, subprocess
H = os.path.dirname(os.path.abspath(__file__)); V2 = os.path.abspath(os.path.join(H, '../..'))
W, N, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); R = random.Random(SEED)
def nr(code, inp):
    open(f'{W}/dr.in', 'wb').write(inp)
    if os.path.exists(f'{W}/dr.out'): os.remove(f'{W}/dr.out')
    subprocess.run([f'{W}/nanorun', code, f'{W}/dr.in', f'{W}/dr.out'], capture_output=True, timeout=120)
    return open(f'{W}/dr.out', 'rb').read() if os.path.exists(f'{W}/dr.out') else b''
def nx(code, inp):
    return subprocess.run([f'{W}/shim_x86', code], input=inp, capture_output=True, timeout=60).stdout
src = b'\n'.join(l for l in open(f'{V2}/native_arm/edge_j/mulj.lean', 'rb').read().split(b'\n') if not l.startswith(b'--'))
rv = nr(f'{V2}/B2.bin', src); assert rv, 'B2 rejects mulj'
ws = list(struct.unpack(f'<{len(rv)//4}I', rv))
mul = [i for i, w in enumerate(ws) if w & 0x7f == 51 and (w >> 12) & 7 == 0 and w >> 25 == 1]
assert len(mul) == 1, mul
M = (1 << 64) - 1
for f3, name, model in [(5, 'divu', lambda a, b: M if b == 0 else a // b), (7, 'remu', lambda a, b: a if b == 0 else a % b)]:
    w2 = list(ws); w2[mul[0]] |= f3 << 12
    open(f'{W}/{name}.rv', 'wb').write(struct.pack(f'<{len(w2)}I', *w2))
    xa = nr(f'{W}/jx86_rv.bin', open(f'{W}/{name}.rv', 'rb').read()); assert xa, f'translator rejects {name}'
    open(f'{W}/{name}.x86', 'wb').write(xa)
    edge = [0, 1, 2, 3, 7, (1 << 53) - 1, 1 << 53, (1 << 53) + 1, (1 << 63) - 1, 1 << 63, M - 1, M]
    pairs = [(a, b) for a in edge for b in edge] + [(R.getrandbits(R.choice([8, 32, 53, 54, 63, 64])),
             R.getrandbits(R.choice([1, 8, 32, 53, 54, 64]))) for _ in range(N)]
    for a, b in pairs:
        inp = a.to_bytes(8, 'big') + b.to_bytes(8, 'big'); want = model(a, b).to_bytes(8, 'little')
        o1 = nr(f'{W}/{name}.rv', inp); o2 = nx(f'{W}/{name}.x86', inp)
        assert o1 == want and o2 == want, (name, a, b, o1.hex(), o2.hex(), want.hex())
    print(f'PASS {name}: {len(pairs)} pairs (RISC-V = translated x86-64 = model)')
