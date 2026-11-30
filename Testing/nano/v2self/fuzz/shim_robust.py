#!/usr/bin/env python3
"""Shim robustness test (UNPROVEN glue): malformed / oversized code files, empty and oversized input, bad status values,
/dev/full and closed stdout, unreadable stdin.  usage: shim_robust.py WORKDIR.  Exit 1 if any expectation fails."""
import os, struct, subprocess, sys
V2 = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
SH = os.environ.get('SHIMS', V2 + '/run/shim'); W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True)
subprocess.run(['riscv64-linux-gnu-gcc', '-O2', '-static', SH + '/shim_rv.c', '-o', W + '/shim_rv'], check=True)
subprocess.run(['aarch64-linux-gnu-gcc', '-O2', '-static', SH + '/shim_arm.c', '-o', W + '/shim_arm'], check=True)
# tiny hand-assembled code: set a0 (status), a1 (output length), return
def rv(a0, a1):  # addi a0,x0,a0 ; addi a1,x0,a1 | lui ; ret
    w = lambda r, v: [0x13 | r << 7 | (v & 0xfff) << 20] if -2048 <= v < 2048 else [0xb7 | r << 7 | (v >> 12) << 12]
    return struct.pack('<%dI' % len(w(10, a0) + w(11, a1) + [0x8067]), *(w(10, a0) + w(11, a1) + [0x8067]))
def arm(a0, a1):
    def w(r, v):
        if v >= 0: return [0xd2800000 | (v & 0xffff) << 5 | r] + ([0xf2a00000 | (v >> 16) << 5 | r] if v >= 65536 else [])
        return [0x92800000 | (~v & 0xffff) << 5 | r]
    ws = w(0, a0) + w(1, a1) + [0xd65f03c0]
    return struct.pack('<%dI' % len(ws), *ws)
ARCH = {'rv': (['qemu-riscv64', W + '/shim_rv'], rv, 0x8067), 'arm': (['qemu-aarch64', W + '/shim_arm'], arm, 0xd65f03c0)}
fails = 0
def run(q, code_bytes, inp=b'', stdout=subprocess.PIPE, stdin='pipe', codepath=None):
    cp = codepath or W + '/c.bin'
    if codepath is None: open(cp, 'wb').write(code_bytes)
    kw = dict(stderr=subprocess.PIPE, timeout=120)
    if stdin == 'pipe': kw['input'] = inp
    else: kw['stdin'] = stdin
    p = subprocess.run(q + [cp], stdout=stdout, **kw)
    return p.returncode, p.stdout if stdout == subprocess.PIPE else None, p.stderr.decode().strip().split('\n')[-1][:70]
def check(arch, what, got, rc, out=None):
    global fails
    ok = got[0] == rc and (out is None or got[1] == out)
    if not ok: fails += 1
    print(f"{'ok  ' if ok else 'FAIL'} {arch:3} {what:44} expect rc {rc:>4} got rc {got[0]:>4}  [{got[2]}]", flush=True)
for a, (q, mk, ret) in ARCH.items():
    check(a, 'no arguments', (subprocess.run(q, stdin=subprocess.DEVNULL, capture_output=True).returncode, None, ''), 2)
    check(a, 'two arguments', (subprocess.run(q + ['x', 'y'], stdin=subprocess.DEVNULL, capture_output=True).returncode, None, ''), 2)
    check(a, 'nonexistent code file', run(q, b'', codepath=W + '/nonexistent'), 2)
    check(a, 'code file is a directory', run(q, b'', codepath=W), 2)
    check(a, 'empty code file', run(q, b''), 2)
    for n in (1, 2, 3, 5, 6, 7, 4093):
        check(a, f'code length {n} (not word multiple)', run(q, mk(0, 0)[:4] * 2 + b'\0' * (n % 4 or 0) if n < 4 else mk(0, 0) + b'\0' * (n % 4)), 2)
    check(a, 'valid tiny code, empty input', run(q, mk(0, 0)), 0, b'')
    check(a, 'status 1, empty output', run(q, mk(1, 0)), 0, b'')
    check(a, 'status 0, 5 output bytes (zeros)', run(q, mk(0, 5)), 0, b'\0' * 5)
    for st in (-1, -2, 2, 3, -3, 1000):
        check(a, f'status {st} -> exit 1, nothing written', run(q, mk(st, 5)), 1, b'')
    check(a, 'output length 2^21 (limit)', run(q, mk(0, 1 << 21)), 0, b'\0' * (1 << 21))
    check(a, 'output length 2^21+4096 -> exit 1', run(q, mk(0, (1 << 21) + 4096)), 1, b'')
    check(a, 'output length -1 -> exit 1', run(q, mk(0, -1)), 1, b'')
    big = mk(0, 0) + (struct.pack('<I', ret) * ((4 << 20) // 4 - len(mk(0, 0)) // 4))
    check(a, 'code exactly 4 MiB', run(q, big), 0, b'')
    check(a, 'code 4 MiB + 4 -> exit 2', run(q, big + struct.pack('<I', ret)), 2)
    check(a, 'code 4 MiB + 1 -> exit 2', run(q, big + b'\0'), 2)
    check(a, 'input 2^20 accepted', run(q, mk(0, 0), b'\0' * (1 << 20)), 0, b'')
    check(a, 'input 2^20+1 -> exit 2', run(q, mk(0, 0), b'\0' * ((1 << 20) + 1)), 2)
    check(a, 'stdout /dev/full, 5 bytes -> exit 3', run(q, mk(0, 5), stdout=open('/dev/full', 'wb')), 3)
    check(a, 'stdout /dev/full, 0 bytes -> exit 0', run(q, mk(0, 0), stdout=open('/dev/full', 'wb')), 0)
    check(a, 'stdout /dev/full, status -1 -> exit 1', run(q, mk(-1, 5), stdout=open('/dev/full', 'wb')), 1)
    check(a, 'stdout closed, 5 bytes -> exit 3', run(q, mk(0, 5), stdout=subprocess.DEVNULL if False else open('/dev/null', 'rb')), 3)
    check(a, 'stdin closed (read error) -> exit 2', run(q, mk(0, 0), stdin=open('/dev/null', 'wb')), 2)
    check(a, 'stdin is a directory -> exit 2', run(q, mk(0, 0), stdin=os.open(W, os.O_RDONLY)), 2)
    # code that is not valid machine code: must die visibly (signal), never exit 0
    rc = run(q, b'\xff' * 64)[0]
    fails += rc == 0; print(f"{'ok  ' if rc != 0 else 'FAIL'} {a:3} {'0xff garbage code':44} rc {rc}")
    rc = run(q, b'\x00' * 64)[0]
    fails += rc == 0; print(f"{'ok  ' if rc != 0 else 'FAIL'} {a:3} {'all-zero code (falls into zeros)':44} rc {rc}")
print('failures', fails); sys.exit(1 if fails else 0)
