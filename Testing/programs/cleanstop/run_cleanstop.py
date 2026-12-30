#!/usr/bin/env python3
"""run_cleanstop.py [WORKDIR]: compiled programs that run out of work memory, or (code of the native ARM generator GenArm only) hit its 2^21-word buffer capacity, run on
RISC-V (qemu), AArch64 (qemu) and x86-64 (native; the code is B2's RISC-V code through the J -> x86-64 translator), with
every byte around the call watched (stop_host.c). UNPROVEN GLUE; the proved statements are Main/CleanStop.lean.
On RISC-V and x86-64 lists grow: 2^21 + 1 words are no limit, and status -2 is an error everywhere.
Checks, on ARM: at the capacity the right output; one past it status -2, length 0, nothing outside the work
block changed (the output block included), kept registers kept; on every target, with too little work memory: the same with status -1; the
change from -1 to the final status happens once as the work block grows. grp.lean's deepest point is a
group of leaf operands (Gen's g78: one room check for all of them): its least work memory is GRP bytes, as with a check per word. Then it REPORTS (no check) what happens when
the output does not fit the output block. Exit 1 (assert) on any difference."""
import concurrent.futures as cf, os, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
V = os.path.join(HERE, '..', '..', 'nano', 'v2self')
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
CAP, BIG = 1 << 21, 256 << 20
GRP = {'rv': 480, 'x86': 480, 'arm': 16777448}   # GenArm: one block for a list, 2^21 words


def tool(*names):
    got = [shutil.which(n) for n in names if shutil.which(n)]
    assert got, 'none of %s on PATH' % (names,)
    return got[0]


T = {'rv': ('riscv64-linux-gnu-gcc', [tool('qemu-riscv64', 'qemu-riscv64-static')]),
     'arm': ('aarch64-linux-gnu-gcc', [tool('qemu-aarch64', 'qemu-aarch64-static')]), 'x86': ('cc', [])}
for t, (cc, _) in T.items():
    subprocess.run([cc, '-O2', '-static', '-no-pie', '-Wall', '-Werror', os.path.join(HERE, 'stop_host.c'), '-o', os.path.join(W, 'stop_' + t)], check=True)
    if t != 'x86':
        subprocess.run([cc, '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_%s.c' % t), '-o', os.path.join(W, 'shim_' + t)], check=True)


def shim(t, code, inp, out):
    r = subprocess.run(T[t][1] + [os.path.join(W, 'shim_' + t), code], input=inp, capture_output=True)
    assert r.returncode == 0 and r.stdout, (t, code, r.stderr)
    open(out, 'wb').write(r.stdout)
    return out


def call(t, name, inp, work=BIG, out=4 << 20):
    r = subprocess.run(T[t][1] + [os.path.join(W, 'stop_' + t), os.path.join(W, name + '.' + t), str(work), str(out)],
                       input=inp, capture_output=True, text=False)
    assert r.returncode == 0, (t, name, inp, work, out, r.returncode, r.stderr)
    return tuple(int(a) for a in re.fullmatch(r'(-?\d+) (-?\d+) outside=(\d+) out=(\d+) kept=(\d+)\n', r.stdout.decode()).groups())


subprocess.run([sys.executable, os.path.join(V, 'native_x86', 'build_jx86.py')], check=True, stdout=subprocess.DEVNULL)
jx = shim('rv', os.path.join(V, 'B2.bin'), open(os.path.join(V, 'native_x86', 'jx86_input.txt'), 'rb').read(), os.path.join(W, 'jx86'))
for p in ('buf', 'out', 'grp'):
    src = open(os.path.join(HERE, p + '.lean'), 'rb').read()
    rv = shim('rv', os.path.join(V, 'B2.bin'), src, os.path.join(W, p + '.rv'))
    shim('arm', os.path.join(V, 'native_arm', 'GA_arm.bin'), src, os.path.join(W, p + '.arm'))
    shim('rv', jx, open(rv, 'rb').read(), os.path.join(W, p + '.x86'))


def le3(n):
    return n.to_bytes(3, 'little')


def target(t):
    log = []

    def want(what, got, status, length, out=None):
        log.append('%-4s %-44s status %3d len %8d outside %d out %d kept %d' % ((t, what) + got))
        assert got[:3] == (status, length, 0) and got[4] == 0 and (out is None or got[3] == out), log[-1]
    want('buf: 2^21 words', call(t, 'buf', le3(CAP)), 0, 3)
    full = t == 'arm'   # GenArm's lists do not grow
    want('buf: 2^21 + 1 words', call(t, 'buf', le3(CAP + 1)), *((-2, 0, 0) if full else (0, 3)))
    want('out: 2^21 bytes', call(t, 'out', le3(CAP)), 0, CAP)
    want('out: 2^21 + 1 bytes', call(t, 'out', le3(CAP + 1)), *((-2, 0, 0) if full else (0, CAP + 1)))

    def least(p, inp, last):                 # least work length (multiple of 8) at which the status is not -1
        lo, hi = 0, BIG
        while hi - lo > 8:
            mid = (lo + hi) // 16 * 8
            g = call(t, p, inp, mid)
            assert g[0] == -1 and g[1:] == (0, 0, 0, 0) or g[:3] == last + (0,) and g[4] == 0, (t, p, inp, mid, g)
            lo, hi = (mid, hi) if g[0] == -1 else (lo, mid)
        return hi
    hi = least('grp', b'ab', (0, 1))
    assert hi == GRP[t], ('least work memory of a group of leaf operands', t, hi, GRP[t])
    want('grp: work %d' % hi, call(t, 'grp', b'ab', hi), 0, 1)
    want('grp: work %d (no room for the group)' % (hi - 8), call(t, 'grp', b'ab', hi - 8), -1, 0, 0)
    for p, n, last in (('buf', 5, (0, 3)), ('out', 5, (0, 5)), ('buf', CAP + 1, (-2, 0) if full else (0, 3)), ('out', CAP + 1, (-2, 0) if full else (0, CAP + 1))):
        hi = least(p, le3(n), last)
        want('%s, n = %d: work %d' % (p, n, hi), call(t, p, le3(n), hi), *last)
        for w in (hi - 8, hi - 1, hi // 2, 15, 0):
            want('%s, n = %d: work %d (no room)' % (p, n, w), call(t, p, le3(n), w), -1, 0, 0)
    g = call(t, 'out', le3(1000), out=100)
    log.append('%-4s REPORT: 1000 bytes into a 100-byte output block: status %d len %d, %d bytes changed outside the blocks' % ((t,) + g[:3]))
    return log


with cf.ThreadPoolExecutor(3) as ex:
    for log in ex.map(target, T):
        print('\n'.join(log))
print('cleanstop: every stop is clean on %s' % ', '.join(T))
