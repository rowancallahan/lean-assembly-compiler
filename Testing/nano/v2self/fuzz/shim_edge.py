#!/usr/bin/env python3
"""Shim edge-size differential test (UNPROVEN glue). usage: shim_edge.py WORKDIR [SEED]
Compiles every example with B2 under qemu-riscv64+shim_rv and with ARM-B2 under qemu-aarch64+shim_arm (codes must be equal),
translates to ARM, runs RV and ARM code on edge-size inputs (0,1,2,3,255,256,4096,65535,2^20-1,2^20) and
compares both with a Python model of the example.  Also: input 2^20+1 must be refused (exit 2) by both shims."""
import os, random, subprocess, sys
V2 = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
W = os.path.abspath(sys.argv[1]); R = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
os.makedirs(W, exist_ok=True)
sh = lambda *a, **k: subprocess.run(a, check=True, **k)
sh('riscv64-linux-gnu-gcc', '-O2', '-static', V2 + '/run/shim/shim_rv.c', '-o', W + '/shim_rv')
sh('aarch64-linux-gnu-gcc', '-O2', '-static', V2 + '/run/shim/shim_arm.c', '-o', W + '/shim_arm')
QR, QA = ['qemu-riscv64', W + '/shim_rv'], ['qemu-aarch64', W + '/shim_arm']
def run(q, code, inp, timeout=600):
    try: p = subprocess.run(q + [code], input=inp, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired: return 'TIMEOUT', b''
    return p.returncode, p.stdout, p.stderr.decode().strip().split('\n')[-1]
def fib(k):
    a, b = 0, 1
    for _ in range(k): a, b = b, (a + b) & (2**64 - 1)
    return a
def rle(x):
    o = bytearray(); i = 0
    while i < len(x):
        j = i
        while j < len(x) and x[j] == x[i] and j - i < 255: j += 1
        o += bytes([j - i, x[i]]); i = j
    return bytes(o)
MODEL = {'count': lambda x: bytes([len(x) & 255]), 'sum': lambda x: bytes([sum(x) & 255]),
         'maxbyte': lambda x: bytes([max(x, default=0)]), 'reverse': lambda x: x[::-1],
         'upper': lambda x: bytes(c - 32 if 97 <= c <= 122 else c for c in x), 'hex': lambda x: x.hex().encode(),
         'rle': rle, 'fib': lambda x: fib(x[0] if x else 0).to_bytes(8, 'little')}
SIZES = [0, 1, 2, 3, 255, 256, 4096, 65535, (1 << 20) - 1, 1 << 20]
def inputs(n):
    if n == 0: return [b'']
    return [bytes(n), b'\xff' * n, (bytes(R.randrange(256) for _ in range(min(n, 4096))) * (n // 4096 + 1))[:n],
            bytes((i // 3) & 255 for i in range(n))]
cnt = {'runs': 0, 'mismatch': 0}; out = []
def bad(msg): cnt['mismatch'] += 1; out.append(msg); print('MISMATCH', msg, flush=True)
for name, model in MODEL.items():
    src = ''.join(l for l in open(f'{V2}/examples/{name}.lean') if not l.startswith('--')).encode()
    r = run(QR, V2 + '/B2.bin', src); a = run(QA, V2 + '/arm/B2_arm.bin', src)
    if r[0] != 0 or a[0] != 0 or r[1] != a[1] or not r[1]: bad(f'{name}: compile rv rc {r[0]} arm rc {a[0]} equal={r[1] == a[1]}'); continue
    open(f'{W}/{name}.rv', 'wb').write(r[1])
    t = subprocess.run(['sh', V2 + '/arm/rv2arm.sh', f'{W}/{name}.rv'], capture_output=True,
                       env=dict(os.environ, RUN=' '.join(QA + [V2 + '/arm/rv2arm_arm.bin'])))
    assert t.returncode == 0, t.stderr
    open(f'{W}/{name}.arm', 'wb').write(t.stdout)
    for n in SIZES:
        for k, inp in enumerate(inputs(n)):
            exp = model(inp); rr = run(QR, f'{W}/{name}.rv', inp); aa = run(QA, f'{W}/{name}.arm', inp); cnt['runs'] += 2
            for tag, g in (('rv', rr), ('arm', aa)):
                if g[0] != 0 or g[1] != exp: bad(f'{name} n={n} pat={k} {tag}: rc {g[0]} {g[2] if len(g) > 2 else ""} out_ok={g[1] == exp}')
            print(name, n, k, 'ok' if rr[1] == exp == aa[1] else 'BAD', flush=True)
    big = bytes(1 << 20) + b'\x00'
    for tag, q, c in (('rv', QR, f'{W}/{name}.rv'), ('arm', QA, f'{W}/{name}.arm')):
        g = run(q, c, big); cnt['runs'] += 1
        if g[0] != 2 or g[1]: bad(f'{name} {tag}: input 2^20+1 not refused (rc {g[0]})')
print(cnt); open(W + '/edge_summary.txt', 'w').write(f'{cnt}\n' + '\n'.join(out) + '\n')
sys.exit(1 if cnt['mismatch'] else 0)
