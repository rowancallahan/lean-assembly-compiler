#!/usr/bin/env python3
"""Work-block boundary test (UNPROVEN glue). usage: shim_workedge.py WORKDIR EDGE_DIR(with PROG.rv/.arm from shim_edge.py) [PROG=hex]
Builds shim variants whose work block has an exact size W (bytes, multiple of 16), runs PROG on a 2^20-byte input and finds,
by bisection, the least W with status 0.  RV and ARM must agree; W-16 must give status -1 (exit 1, no output), W must give the same
bytes as the 1 GiB shim."""
import os, re, subprocess, sys
V2 = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
W, E = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]); P = sys.argv[3] if len(sys.argv) > 3 else 'hex'
os.makedirs(W, exist_ok=True); inp = os.urandom(1 << 20)
def build(arch, size):
    cc, src, q = (('riscv64-linux-gnu-gcc', 'shim_rv.c', 'qemu-riscv64') if arch == 'rv' else ('aarch64-linux-gnu-gcc', 'shim_arm.c', 'qemu-aarch64'))
    s = open(f'{V2}/run/shim/{src}').read(); s2 = s.replace('WORK = 1 << 30', f'WORK = {size}'); assert s2 != s
    open(f'{W}/v.c', 'w').write(s2); subprocess.run([cc, '-O2', '-static', f'{W}/v.c', '-o', f'{W}/v_{arch}'], check=True)
    return [q, f'{W}/v_{arch}', f'{E}/{P}.{"rv" if arch == "rv" else "arm"}']
def run(cmd):
    p = subprocess.run(cmd, input=inp, capture_output=True); return p.returncode, p.stdout, re.search(r'status (-?\d+)', p.stderr.decode()).group(1)
res = {}
for arch in ('rv', 'arm'):
    lo, hi = 15 << 20, 18 << 20          # lo fails, hi works (checked)
    assert run(build(arch, lo))[0] == 1 and run(build(arch, hi))[0] == 0
    while hi - lo > 16:
        mid = (lo + hi) // 32 * 16
        if run(build(arch, mid))[0] == 0: hi = mid
        else: lo = mid
    f, o = run(build(arch, lo)), run(build(arch, hi))
    full = run(build(arch, 1 << 30))
    ok = f[0] == 1 and f[1] == b'' and f[2] == '-1' and o[0] == 0 and o == full
    res[arch] = hi; print(f'{arch}: least work block {hi} bytes ({hi / 2**20:.4f} MiB); {lo} -> status {f[2]} exit {f[0]}; {hi} -> status {o[2]}, output == 1 GiB run: {o[1] == full[1]}; {"ok" if ok else "FAIL"}')
print('rv == arm boundary:', res['rv'] == res['arm'], res)
sys.exit(0 if res['rv'] == res['arm'] else 1)
