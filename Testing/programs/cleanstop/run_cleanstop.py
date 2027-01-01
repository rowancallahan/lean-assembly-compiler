#!/usr/bin/env python3
"""[B2=FILE] [T=rv,x86] run_cleanstop.py [WORKDIR]: compiled programs that run out of work memory, or (code of the native ARM generator GenArm only) hit its 2^21-word buffer capacity, run on
RISC-V (qemu), AArch64 (qemu: GenArm's code, and as `jarm` B2's RISC-V code through the J -> ARM translator, the proved way) and x86-64 (native; through the J -> x86-64
translator), with
every byte around the call watched (stop_host.c). UNPROVEN GLUE; the proved statements are Main/CleanStop.lean.
On RISC-V and x86-64 lists grow: 2^21 + 1 words are no limit, and status -105 is an error everywhere.
Checks, on ARM: at the capacity the right output; one past it status -105, length 0, nothing outside the work
block changed (the output block included), kept registers kept; on every target, with too little work memory: the same with status -12; the
change from -12 to the final status happens once as the work block grows. grp.lean's deepest point is a
group of leaf operands: its least work memory is GRP bytes; a def asks for its frame and 2,000 bytes at its start and the group for nothing. The output block: an output that is
longer than the block ends with status -34 and length 0 and changes nothing outside the work block, one that fits is there in full; the page behind the block is inaccessible
(stop_host.c). Exit 1 (assert) on any difference."""
import concurrent.futures as cf, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
V = os.path.join(HERE, '..', '..', 'nano', 'v2self')
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
CAP, BIG = 1 << 21, 256 << 20
GRP = {'rv': 2456, 'x86': 2456, 'jarm': 2456, 'arm': 16777456}   # GenArm: one block for a list, 2^21 words


def tool(*names):
    got = [shutil.which(n) for n in names if shutil.which(n)]
    assert got, 'none of %s on PATH' % (names,)
    return got[0]


T = {'rv': ('riscv64-linux-gnu-gcc', [tool('qemu-riscv64', 'qemu-riscv64-static')]),
     'arm': ('aarch64-linux-gnu-gcc', [tool('qemu-aarch64', 'qemu-aarch64-static')]), 'x86': ('cc', [])}
T['jarm'] = T['arm']
T = {t: T[t] for t in os.environ.get('T', 'rv,arm,jarm,x86').split(',')}
B2 = os.environ.get('B2', os.path.join(V, 'B2.bin'))          # another compiler: to see that a mistake planted in it is found
for t, (cc, _) in T.items():
    subprocess.run([cc, '-O2', '-static', '-no-pie', '-Wall', '-Werror', os.path.join(HERE, 'stop_host.c'), '-o', os.path.join(W, 'stop_' + t)], check=True)
    if t != 'x86':
        subprocess.run([cc, '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_%s.c' % t.replace('jarm', 'arm')), '-o', os.path.join(W, 'shim_' + t)], check=True)


def shim(t, code, inp, out):
    r = subprocess.run(T[t][1] + [os.path.join(W, 'shim_' + t), code], input=inp, capture_output=True)
    assert r.returncode == 0 and r.stdout, (t, code, r.stderr)
    open(out, 'wb').write(r.stdout)
    return out


def call(t, name, inp, work=BIG, out=4 << 20, told=None):
    r = subprocess.run(T[t][1] + [os.path.join(W, 'stop_' + t), os.path.join(W, name + '.' + t), str(work), str(out)] + ([] if told is None else [os.devnull, str(told)]),
                       input=inp, capture_output=True, text=False)
    assert r.returncode == 0, (t, name, inp, work, out, r.returncode, r.stderr)
    return tuple(int(a) for a in re.fullmatch(r'(-?\d+) (-?\d+) outside=(\d+) out=(\d+) kept=(\d+)\n', r.stdout.decode()).groups())


subprocess.run([sys.executable, os.path.join(V, 'native_x86', 'build_jx86.py')], check=True, stdout=subprocess.DEVNULL)
jx = shim('rv', os.path.join(V, 'B2.bin'), open(os.path.join(V, 'native_x86', 'jx86_input.txt'), 'rb').read(), os.path.join(W, 'jx86'))
subprocess.run([sys.executable, os.path.join(V, 'native_arm', 'build_jarm.py')], check=True, stdout=subprocess.DEVNULL)
ja = shim('rv', os.path.join(V, 'B2.bin'), open(os.path.join(V, 'native_arm', 'jarm_input.txt'), 'rb').read(), os.path.join(W, 'ja'))
for p in ('buf', 'out', 'grp', 'regs'):
    src = open(os.path.join(HERE, p + '.lean'), 'rb').read()
    rv = shim('rv', B2, src, os.path.join(W, p + '.rv'))
    if 'arm' in T:
        shim('arm', os.path.join(V, 'native_arm', 'GA_arm.bin'), src, os.path.join(W, p + '.arm'))
    for t, code in (('x86', jx), ('jarm', ja)):
        shim('rv', code, open(rv, 'rb').read(), os.path.join(W, p + '.' + t))


def le3(n):
    return n.to_bytes(3, 'little')


def target(t):
    log = []

    def want(what, got, status, length, out=None):
        log.append('%-4s %-44s status %3d len %8d outside %d out %d kept %d' % ((t, what) + got))
        assert got[:3] == (status, length, 0) and got[4] == 0 and (out is None or got[3] == out), log[-1]
    want('buf: 2^21 words', call(t, 'buf', le3(CAP)), 0, 3)
    full = t == 'arm'   # GenArm's lists do not grow
    want('buf: 2^21 + 1 words', call(t, 'buf', le3(CAP + 1)), *((-105, 0, 0) if full else (0, 3)))
    want('out: 2^21 bytes', call(t, 'out', le3(CAP)), 0, CAP)
    want('out: 2^21 + 1 bytes', call(t, 'out', le3(CAP + 1)), *((-105, 0, 0) if full else (0, CAP + 1)))

    def least(p, inp, last):                 # least work length (multiple of 8) at which the status is not -12
        lo, hi = 0, BIG
        while hi - lo > 8:
            mid = (lo + hi) // 16 * 8
            g = call(t, p, inp, mid)
            assert g[0] == -12 and g[1:] == (0, 0, 0, 0) or g[:3] == last + (0,) and g[4] == 0, (t, p, inp, mid, g)
            lo, hi = (mid, hi) if g[0] == -12 else (lo, mid)
        return hi
    hi = least('grp', b'ab', (0, 1))
    assert hi == GRP[t], ('least work memory of a group of leaf operands', t, hi, GRP[t])
    want('grp: work %d' % hi, call(t, 'grp', b'ab', hi), 0, 1)
    want('grp: work %d (no room for the group)' % (hi - 8), call(t, 'grp', b'ab', hi - 8), -12, 0, 0)
    for p, n, last in (('buf', 5, (0, 3)), ('out', 5, (0, 5)), ('buf', CAP + 1, (-105, 0) if full else (0, 3)), ('out', CAP + 1, (-105, 0) if full else (0, CAP + 1))):
        hi = least(p, le3(n), last)
        want('%s, n = %d: work %d' % (p, n, hi), call(t, p, le3(n), hi), *last)
        for w in (hi - 8, hi - 1, hi // 2, 15, 0):
            want('%s, n = %d: work %d (no room)' % (p, n, w), call(t, p, le3(n), w), -12, 0, 0)
    # the output block: (program, input, output length); half of the calls and more must stop
    for p, inp, n in [('out', le3(k), k) for k in (0, 1, 7, 8, 9, 1000, 4096, 65536, 65537)] + [('regs', bytes([k]), k) for k in (1, 200, 255)] + [('buf', le3(5), 3)]:
        for ol in sorted({k for k in (0, 1, n // 2, n - 8, n - 1, n, n + 1, n + 8) if k >= 0}):
            want('%s: %d bytes, block of %d' % (p, n, ol), call(t, p, inp, out=ol), *((-34, 0, 0) if ol < n else (0 if n else 1, n)))
    for n, ol in ((CAP, CAP), (CAP, CAP - 1), (CAP - 1, CAP - 1), (CAP - 1, 0)) + (() if full else ((CAP + 1, CAP), (CAP + 1, CAP + 1))):
        want('out: %d bytes, block of %d' % (n, ol), call(t, 'out', le3(n), out=ol), *((-34, 0, 0) if ol < n else (0, n)))
    # the code obeys the whole register and nothing else: the block has 100 bytes, the register says something else
    for n, told in ((100, 99), (100, 0), (1, 0), (50, 49), (100, 1 << 32), (100, 1 << 63), (100, (1 << 64) - 1), (0, 0), (0, 1 << 32)):
        want('out: %d bytes, told %d' % (n, told), call(t, 'out', le3(n), out=100, told=told - (told >> 63 << 64)), *((-34, 0, 0) if told < n else (0 if n else 1, n)))
    # A CALLER THAT LIES IS OUTSIDE OF EVERY THEOREM: the block has 100 bytes, the register says 200. An output of 150 bytes is written past the end of the block; here the inaccessible page
    # behind it ends the program, without such a page the bytes there would be overwritten. The check compares with the register, not with the real block.
    r = subprocess.run(T[t][1] + [os.path.join(W, 'stop_' + t), os.path.join(W, 'out.' + t), str(BIG), '100', os.devnull, '200'], input=le3(150), capture_output=True)
    assert r.returncode in (-11, 139) and not r.stdout, (t, 'a wrong length must write past the block', r.returncode, r.stdout)
    log.append('%-4s out: 150 bytes, block of 100, told 200: writes past the block (the caller broke the contract)' % t)
    # little work memory and no room for the output: lack of memory comes first, and the least work memory does not depend on the block
    hi = least('out', le3(5), (0, 5))
    want('out: 5 bytes, block of 4, work %d' % hi, call(t, 'out', le3(5), hi, 4), -34, 0, 0)
    want('out: 5 bytes, block of 4, work %d' % (hi - 8), call(t, 'out', le3(5), hi - 8, 4), -12, 0, 0)
    return log


with cf.ThreadPoolExecutor(4) as ex:
    for log in ex.map(target, T):
        print('\n'.join(log))
print('cleanstop: every stop is clean on %s' % ', '.join(T))
