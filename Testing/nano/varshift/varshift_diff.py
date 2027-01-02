#!/usr/bin/env python3
"""varshift_diff.py [SEED] [N] [WORKDIR]: differential test of variable shift amounts `a <<< b`, `a >>> b`
(Testing/notes/VAR_SHIFT.md; UNPROVEN glue, modelled on Testing/nano/lib/math_diff.py).

The driver shift.lean (op byte + three 64-bit arguments -> 8-byte result) is
  1. compiled by B2 (RISC-V, qemu-riscv64 + shim_rv) and by GA_arm (native AArch64, qemu-aarch64 + shim_arm), and run;
  2. on an x86-64 Linux host: B2's RISC-V code translated by the J -> x86-64 translator (native_x86, as test_jx86.sh
     builds it) and run natively through shim_x86 (NOX86=1 skips);
  3. run under the proved semantics `Sem` (fuzz/semrun_batch.lean; NOSEM=1 skips, it needs `lake build Nano.Main.Sem`);
  4. run by Lean itself: `#eval m input` on Prelude.lean + shift.lean (the same text);
  5. compared with a Python model of Lean's `UInt64.shiftLeft` / `shiftRight` (the amount is taken mod 64).
Cases: every op with amounts 0, 1, 63, 64, 65, 127, 128, 2^63, 2^64 - 1 and edge values, plus N seeded random cases per
op.  Exit 1 on any difference or rejection."""
import os, platform, random, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
V = os.path.join(ROOT, 'Testing', 'nano', 'v2self')
SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 20261226
N = int(sys.argv[2]) if len(sys.argv) > 2 else 12
W = sys.argv[3] if len(sys.argv) > 3 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
M64 = 2 ** 64
PRE = open(os.path.join(ROOT, 'Nano', 'Main', 'Prelude.lean')).read()
PROG = open(os.path.join(HERE, 'shift.lean')).read()
LEAN = os.path.expanduser('~/.elan/bin/lean') if os.path.exists(os.path.expanduser('~/.elan/bin/lean')) else 'lean'


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def tool(*names):
    for n in names:
        p = shutil.which(n)
        if p:
            return p
    sys.exit('varshift_diff: none of %s on PATH' % (names,))


QRV, QARM = tool('qemu-riscv64', 'qemu-riscv64-static'), tool('qemu-aarch64', 'qemu-aarch64-static')
SHIM = {'rv': os.path.join(W, 'shim_rv'), 'arm': os.path.join(W, 'shim_arm')}
sh(['riscv64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_rv.c'), '-o', SHIM['rv']])
sh(['aarch64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_arm.c'), '-o', SHIM['arm']])
Q = {'rv': QRV, 'arm': QARM}
COMPILER = {'rv': os.path.join(V, 'B2.bin'), 'arm': os.path.join(V, 'native_arm', 'GA_arm.bin')}


def run(t, code, inp):
    r = subprocess.run([Q[t], SHIM[t], code], input=inp, capture_output=True, check=False)
    return r.returncode, r.stdout, r.stderr.decode().strip()


def le(x):
    return (x % M64).to_bytes(8, 'little')


def shl(a, b):
    return (a << (b % 64)) % M64


def shr(a, b):
    return a >> (b % 64)


K = {7: 0, 8: 63, 9: 64, 10: 65, 11: M64 - 1}


def model(k, a, b, c):  # Python model of Lean's UInt64 shifts, independent of nano and Lean
    if k == 1: return shl(a, b)
    if k == 2: return shr(a, b)
    if k == 3: return shl(a, (b + c) % M64)
    if k == 4: return shr(a, b & c)
    if k == 5: return shr(shl(a, b), c)
    if k == 6: return shr(a, b) * c % M64
    if 7 <= k <= 11: return shl(a, K[k])
    if 12 <= k <= 16: return shr(a, K[k - 5])
    if k == 17: return shl(a, b if b < c else c)
    if k == 18: return shr(a, (b - c) % M64)
    if k == 19: return shl(a, 65)
    if k == 20: return shr(a, shr(b, c))
    return 0


rnd = random.Random(SEED)
AM = [0, 1, 2, 31, 32, 62, 63, 64, 65, 66, 127, 128, 129, 255, 256, 2**32, 2**63, M64 - 64, M64 - 2, M64 - 1]
EA = [0, 1, 3, 255, 2**32 - 1, 2**63, 2**63 + 1, M64 - 1, 0x0123456789ABCDEF]


def r64():
    return rnd.getrandbits(rnd.randint(1, 64))


cases = []
for k in (1, 2):
    cases += [(k, a, b, 0) for a in EA for b in AM]
for k in (3, 4, 5, 6, 17, 18, 20):
    cases += [(k, a, b, c) for a in EA[1::2] for b in AM[::3] for c in AM[1::4]]
for k in range(7, 17):
    cases += [(k, a, 0, 0) for a in EA]
cases += [(19, a, 0, 0) for a in EA]
for k in range(1, 21):
    cases += [(k, r64(), rnd.choice([r64(), rnd.randrange(130)]), rnd.choice([r64(), rnd.randrange(130)])) for _ in range(N)]
cases += [(0, 1, 2, 3), (21, 1, 2, 3)]


def inp(k, a, b, c):
    return bytes([k]) + le(a) + le(b) + le(c)


# ---- 1. QEMU, RISC-V and native ARM
src = os.path.join(W, 'shift.src')
open(src, 'w').write(''.join(l for l in PROG.splitlines(True) if not l.startswith('--')))   # the compiler takes no comments
code = {}
for t in ('rv', 'arm'):
    rc, cb, log = run(t, COMPILER[t], open(src, 'rb').read())
    assert rc == 0 and cb, 'varshift_diff: shift.lean REJECTED by the %s compiler (%s)' % (t, log)
    code[t] = os.path.join(W, 'shift.%s.bin' % t)
    open(code[t], 'wb').write(cb)
got = {'rv': [], 'arm': []}
for t in ('rv', 'arm'):
    for cs in cases:
        rc, out, log = run(t, code[t], inp(*cs))
        assert rc == 0, 'varshift_diff: %s run failed on %s: %s' % (t, cs, log)
        got[t].append(out)

# ---- 2. x86-64: B2's RISC-V code through the J -> x86-64 translator, run natively
x86 = None
if platform.machine() == 'x86_64' and not os.environ.get('NOX86'):
    X = os.path.join(V, 'native_x86')
    sh(['cc', '-O2', os.path.join(V, 'run', 'nanorun.c'), '-o', os.path.join(W, 'nanorun')])
    sh(['cc', '-O2', os.path.join(V, 'run', 'shim', 'shim_x86.c'), '-o', os.path.join(W, 'shim_x86')])
    sh([sys.executable, os.path.join(X, 'build_jx86.py')], stdout=subprocess.DEVNULL)

    def nr(c, i, o):  # RISC-V run on nanorun (the output file is written on success)
        if os.path.exists(o):
            os.remove(o)
        subprocess.run([os.path.join(W, 'nanorun'), c, i, o], capture_output=True, check=False)
        assert os.path.exists(o) and os.path.getsize(o) > 0, 'varshift_diff: nanorun %s < %s gave no output' % (c, i)
    nr(COMPILER['rv'], os.path.join(X, 'jx86_input.txt'), os.path.join(W, 'jx86_rv.bin'))
    nr(os.path.join(W, 'jx86_rv.bin'), code['rv'], os.path.join(W, 'shift.x86.bin'))
    x86 = []
    for cs in cases:
        r = subprocess.run([os.path.join(W, 'shim_x86'), os.path.join(W, 'shift.x86.bin')], input=inp(*cs), capture_output=True, check=False)
        assert r.returncode == 0, 'varshift_diff: x86-64 run failed on %s: %s' % (cs, r.stderr.decode().strip())
        x86.append(r.stdout)

# ---- 3. Sem (semrun_batch)
sem = None
if not os.environ.get('NOSEM'):
    man, res = os.path.join(W, 'manifest.txt'), os.path.join(W, 'results.txt')
    lines = []
    for i, cs in enumerate(cases):
        open(os.path.join(W, 'c%d.in' % i), 'wb').write(inp(*cs))
        lines.append('%s %s %s' % (src, os.path.join(W, 'c%d.in' % i), os.path.join(W, 'c%d.sem' % i)))
    open(man, 'w').write('\n'.join(lines) + '\n')
    sh(['lake', 'env', LEAN, os.path.join(V, 'fuzz', 'semrun_batch.lean')], cwd=os.environ.get('REFPKG', ROOT),
       env=dict(os.environ, MANIFEST=man, RESULTS=res), stdout=subprocess.DEVNULL)
    rl = open(res).read().split('\n')
    sem = []
    for i in range(len(lines)):
        assert rl[i] == 'OK', 'varshift_diff: Sem says %s on manifest line %d' % (rl[i], i)
        sem.append(open(lines[i].split()[2], 'rb').read())

# ---- 4. Lean: the same text by #eval
TAIL = '''
def hex (l : List UInt8) : String := String.join (l.map fun b => String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1))
def le8 (x : UInt64) : List UInt8 := (List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8
def cases : List (UInt64 × UInt64 × UInt64 × UInt64) := [CASES]
#eval do
  for t in cases do
    let (k, a, b, c) : UInt64 × UInt64 × UInt64 × UInt64 := t
    IO.println s!"R {hex (m ([k.toUInt8] ++ le8 a ++ le8 b ++ le8 c))}"
'''
lf = os.path.join(W, 'ref.lean')
open(lf, 'w').write('set_option linter.unusedVariables false\n' + PRE + '\n' + PROG + TAIL.replace('CASES', ', '.join('(%d, %d, %d, %d)' % cs for cs in cases)))
lo = subprocess.run([LEAN, lf], capture_output=True, text=True, check=False)
assert lo.returncode == 0 and 'error' not in lo.stdout, 'varshift_diff: Lean failed on %s:\n%s%s' % (lf, lo.stdout[-3000:], lo.stderr[-2000:])
ll = [l[2:] for l in lo.stdout.split('\n') if l.startswith('R ')]
assert len(ll) == len(cases), 'varshift_diff: Lean printed %d results for %d cases' % (len(ll), len(cases))

bad = 0
for i, cs in enumerate(cases):
    vals = {'rv': got['rv'][i], 'arm': got['arm'][i], 'lean_m': bytes.fromhex(ll[i]), 'py': le(model(*cs))}
    if x86 is not None:
        vals['x86'] = x86[i]
    if sem is not None:
        vals['sem'] = sem[i]
    if len(set(vals.values())) != 1:
        bad += 1
        print('DIFF op=%d a=%d b=%d c=%d: %s' % (cs + ({k: x.hex() for k, x in vals.items()},)))
print('varshift_diff seed %d: %d cases; RISC-V = ARM = %s%sLean #eval = Python model: %s'
      % (SEED, len(cases), '' if x86 is None else 'x86-64 = ', '' if sem is None else 'Sem = ', 'OK' if bad == 0 else '%d DIFF' % bad))
sys.exit(1 if bad else 0)
