#!/usr/bin/env python3
"""J-level divu/remu check for the J -> ARM translator (UNPROVEN glue).  B2 has no `/` `%` tokens yet, so this
compiles mulj.lean (out = a * b, a b = input bytes 0..7 / 8..15 big-endian) and patches its one RV `mul` word to
`divu` / `remu`.  Per input: RISC-V run == translated A64 run == Python model (divu x/0 = 2^64-1, remu x%0 = x).
usage: divrem_j.py WORK N SEED   (WORK holds shim_rv shim_arm jarm_rv.bin, from test_jarm.sh)"""
import os, sys, random, struct, subprocess
H = os.path.dirname(os.path.abspath(__file__)); V2 = os.path.abspath(os.path.join(H, '../..'))
W, N, SEED = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); R = random.Random(SEED)
QR = ['qemu-riscv64', f'{W}/shim_rv']; QA = ['qemu-aarch64', f'{W}/shim_arm']
def run(cmd, inp=b''):
    p = subprocess.run(cmd, input=inp, capture_output=True, timeout=60)
    return p.stdout, p.stderr.split(b'status')[-1].strip()[:4]
src = b'\n'.join(l for l in open(f'{H}/mulj.lean', 'rb').read().split(b'\n') if not l.startswith(b'--'))
rv, _ = run(QR + [f'{V2}/B2.bin'], src); assert rv, 'B2 rejects mulj'
ws = list(struct.unpack(f'<{len(rv)//4}I', rv))
mul = [i for i, w in enumerate(ws) if w & 0x7f == 51 and (w >> 12) & 7 == 0 and w >> 25 == 1]
assert len(mul) == 1, mul
M = (1 << 64) - 1
for f3, name, model in [(5, 'divu', lambda a, b: M if b == 0 else a // b), (7, 'remu', lambda a, b: a if b == 0 else a % b)]:
    w2 = list(ws); w2[mul[0]] |= f3 << 12
    open(f'{W}/{name}.rv', 'wb').write(struct.pack(f'<{len(w2)}I', *w2))
    ja, _ = run(QR + [f'{W}/jarm_rv.bin'], open(f'{W}/{name}.rv', 'rb').read()); assert ja, f'translator rejects {name}'
    open(f'{W}/{name}.ja', 'wb').write(ja)
    edge = [0, 1, 2, 3, 7, (1 << 53) - 1, 1 << 53, (1 << 53) + 1, (1 << 63) - 1, 1 << 63, M - 1, M]
    pairs = [(a, b) for a in edge for b in edge] + [(R.getrandbits(R.choice([8, 32, 53, 54, 63, 64])),
             R.getrandbits(R.choice([1, 8, 32, 53, 54, 64]))) for _ in range(N)]
    for a, b in pairs:
        inp = a.to_bytes(8, 'big') + b.to_bytes(8, 'big'); want = model(a, b).to_bytes(8, 'little')
        o1, s1 = run(QR + [f'{W}/{name}.rv'], inp); o2, s2 = run(QA + [f'{W}/{name}.ja'], inp)
        assert o1 == want and o2 == want, (name, a, b, o1.hex(), o2.hex(), want.hex())
    print(f'PASS {name}: {len(pairs)} pairs (RISC-V = translated A64 = model)')
