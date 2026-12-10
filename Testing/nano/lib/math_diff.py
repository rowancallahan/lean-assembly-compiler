#!/usr/bin/env python3
"""math_diff.py [SEED] [NL] [WORKDIR]: differential test of the nano math library Nano/Lib/Math.lean (UNPROVEN glue).

The driver calc.lean (op byte + three 64-bit arguments -> 8-byte result) is prepended with the library and
  1. compiled by B2 (RISC-V, qemu-riscv64 + shim_rv) and by GA_arm (native AArch64, qemu-aarch64 + shim_arm), and run;
  2. run under the proved semantics `Sem` (fuzz/semrun_batch.lean; NOSEM=1 skips, it needs `lake build Nano.Main.Sem`);
  3. run by Lean itself: `#eval m input` on Prelude.lean + Math.lean + calc.lean (the same definitions);
  4. compared with Lean's OWN definitions (`min`, `max`, `UInt64.pow`, `Nat.gcd`, `Nat.sqrt`, `UInt64.log2`,
     `BitVec.cpop`, `BitVec.clz`, Nat `*`/`^`/`%`), by `#eval` in the same Lean run, and with a Python model.
Lean's `UInt64.pow` (and Nat `^` for powmod) is evaluated only for exponents < 4096 (it recurses on the exponent);
larger exponents are checked against 1-3 and the Python model (and covered by Nano/Lib/MathProof.lean).
Cases: edge values for every op, plus NL seeded random cases per op (the light fuzz). Then examples/*.lean: compiled
for both targets, run on their `-- input` line, compared with `-- expect`, `Sem` and Lean's `#eval`.
Exit 1 on any difference or rejection. Needs riscv64/aarch64 gcc, qemu-riscv64/qemu-aarch64, Lean (elan)."""
import os, random, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
V = os.path.join(ROOT, 'Testing', 'nano', 'v2self')
SEED = int(sys.argv[1]) if len(sys.argv) > 1 else 20261205
NL = int(sys.argv[2]) if len(sys.argv) > 2 else 12
W = sys.argv[3] if len(sys.argv) > 3 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
M64 = 2 ** 64
LIB = open(os.path.join(ROOT, 'Nano', 'Lib', 'Math.lean')).read()
PRE = open(os.path.join(ROOT, 'Nano', 'Main', 'Prelude.lean')).read()
LEAN = os.path.expanduser('~/.elan/bin/lean') if os.path.exists(os.path.expanduser('~/.elan/bin/lean')) else 'lean'


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def tool(*names):
    for n in names:
        p = shutil.which(n)
        if p:
            return p
    sys.exit('math_diff: none of %s on PATH' % (names,))


QRV, QARM = tool('qemu-riscv64', 'qemu-riscv64-static'), tool('qemu-aarch64', 'qemu-aarch64-static')
SHIM = {'rv': os.path.join(W, 'shim_rv'), 'arm': os.path.join(W, 'shim_arm')}
sh(['riscv64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_rv.c'), '-o', SHIM['rv']])
sh(['aarch64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_arm.c'), '-o', SHIM['arm']])
Q = {'rv': QRV, 'arm': QARM}
COMPILER = {'rv': os.path.join(V, 'B2.bin'), 'arm': os.path.join(V, 'native_arm', 'GA_arm.bin')}


def nano_src(prog):  # the compiler takes no comments
    return ''.join(l for l in (LIB + prog).splitlines(True) if not l.startswith('--'))


def run(t, code, inp):
    r = subprocess.run([Q[t], SHIM[t], code], input=inp, capture_output=True, check=False)
    return r.returncode, r.stdout, r.stderr.decode().strip()


def compile_both(name, prog):
    src = os.path.join(W, name + '.src')
    open(src, 'w').write(nano_src(prog))
    out = {}
    for t in ('rv', 'arm'):
        rc, code, log = run(t, COMPILER[t], open(src, 'rb').read())
        assert rc == 0 and code, 'math_diff: %s REJECTED by the %s compiler (%s)' % (name, t, log)
        out[t] = os.path.join(W, '%s.%s.bin' % (name, t))
        open(out[t], 'wb').write(code)
    return src, out


def le(v):
    return (v % M64).to_bytes(8, 'little')


def isqrt(n):
    import math
    return math.isqrt(n)


def model(k, a, b, c):  # Python model, independent of nano and Lean
    import math
    if k == 1: return min(a, b)
    if k == 2: return max(a, b)
    if k == 3: return max(a, b) - min(a, b)
    if k == 4: return pow(a, b, M64)
    if k == 5: return math.gcd(a, b)
    if k == 6: return isqrt(a)
    if k == 7: return a * b % c % M64 if c else a * b % M64
    if k == 8: return pow(a, b, c) if c else pow(a, b, M64)
    if k == 9: return bin(a).count('1')
    if k == 10: return 64 - a.bit_length()
    if k == 11: return max(a.bit_length() - 1, 0)
    return 0


# ---- cases
rnd = random.Random(SEED)
E = [0, 1, 2, 3, 7, 8, 255, 256, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**32 + 1, 2**63 - 1, 2**63, M64 - 2, M64 - 1]
ES = [0, 1, 2, 255, 2**32 - 1, 2**32, 2**63, M64 - 1]
PRIMES = [3, 65537, 2**31 - 1, 2**61 - 1, M64 - 59]


def r64():
    return rnd.getrandbits(rnd.randint(1, 64))


cases = []
for k in (1, 2, 3, 5):
    cases += [(k, a, b, 0) for a in ES for b in ES] + [(k, r64(), r64(), 0) for _ in range(NL)]
cases += [(5, a * g, b * g, 0) for a, b, g in [(21, 15, 2**35), (89, 55, 1), (2**61 - 1, 3, 1)]]
cases += [(5, 12200160415121876738, 7540113804746346429, 0)]   # consecutive Fibonacci numbers: Euclid's worst case
for k in (6, 9, 10, 11):
    cases += [(k, a, 0, 0) for a in E] + [(k, r64(), 0, 0) for _ in range(NL)]
    cases += [(k, 1 << i, 0, 0) for i in range(0, 64, 9)]
for _ in range(NL):
    s = rnd.getrandbits(32)
    cases += [(6, max(s * s + d, 0), 0, 0) for d in (-1, 0, 1)]
for a in [0, 1, 2, 3, 255, 2**32 + 1, M64 - 1]:
    for e in [0, 1, 2, 3, 31, 32, 63, 64, 65, 100, 4095, 2**32, 2**63, M64 - 1]:
        cases.append((4, a, e, 0))
cases += [(4, r64(), rnd.choice([rnd.randrange(4096), r64()]), 0) for _ in range(NL)]
for m in [0, 1, 2, M64 - 1, 2**63] + PRIMES:
    cases += [(7, a, b, m) for a, b in [(0, 5), (M64 - 1, M64 - 1), (2**63, 2), (r64(), r64())]]
    cases += [(8, a, e, m) for a, e in [(0, 0), (2, 10), (M64 - 1, 2), (r64(), 4095), (2, M64 - 2), (r64(), r64())]]
cases += [(7, r64(), r64(), r64()) for _ in range(NL)]
cases += [(8, r64(), rnd.choice([rnd.randrange(4096), r64()]), r64()) for _ in range(NL)]
cases += [(0, 1, 2, 3), (12, 1, 2, 3)]
for k, a, b, c in cases:
    assert 0 <= a < M64 and 0 <= b < M64 and 0 <= c < M64


def inp(k, a, b, c):
    return bytes([k]) + le(a) + le(b) + le(c)


# ---- 1. QEMU, both targets
calc = open(os.path.join(HERE, 'calc.lean')).read()
src, code = compile_both('calc', calc)
got = {'rv': [], 'arm': []}
for t in ('rv', 'arm'):
    for cs in cases:
        rc, out, log = run(t, code[t], inp(*cs))
        assert rc == 0, 'math_diff: %s run failed on %s: %s' % (t, cs, log)
        got[t].append(out)

# ---- 2. Sem (semrun_batch)
examples = sorted(f for f in os.listdir(os.path.join(HERE, 'examples')) if f.endswith('.lean'))


def field(name, text):
    m = re.search(r'^-- %s *\(hex\): *(.*)$' % name, text, re.M)
    return bytes.fromhex(m.group(1).replace(' ', '')) if m else b''


ex = []
for f in examples:
    text = open(os.path.join(HERE, 'examples', f)).read()
    n = f[:-5]
    s, c = compile_both(n, text)
    ex.append((n, text, s, c, field('input', text), field('expect', text)))
sem = None
if not os.environ.get('NOSEM'):
    man, res = os.path.join(W, 'manifest.txt'), os.path.join(W, 'results.txt')
    lines = []
    for i, cs in enumerate(cases):
        open(os.path.join(W, 'c%d.in' % i), 'wb').write(inp(*cs))
        lines.append('%s %s %s' % (src, os.path.join(W, 'c%d.in' % i), os.path.join(W, 'c%d.sem' % i)))
    for n, text, s, c, i_, e_ in ex:
        open(os.path.join(W, n + '.in'), 'wb').write(i_)
        lines.append('%s %s %s' % (s, os.path.join(W, n + '.in'), os.path.join(W, n + '.sem')))
    open(man, 'w').write('\n'.join(lines) + '\n')
    sh(['lake', 'env', LEAN, os.path.join(V, 'fuzz', 'semrun_batch.lean')], cwd=ROOT,
       env=dict(os.environ, MANIFEST=man, RESULTS=res), stdout=subprocess.DEVNULL)
    rl = open(res).read().split('\n')
    sem = []
    for i in range(len(lines)):
        assert rl[i] == 'OK', 'math_diff: Sem says %s on manifest line %d' % (rl[i], i)
        p = lines[i].split()[2]
        sem.append(open(p, 'rb').read())

# ---- 3 + 4. Lean: the same program by #eval, and Lean's own definitions
OWN = '''
def own (k a b c : UInt64) : Option UInt64 :=
  if k == 1 then some (min a b) else if k == 2 then some (max a b) else if k == 3 then some (max a b - min a b) else
  if k == 4 then (if b.toNat < 4096 then some (a ^ b.toNat) else none) else
  if k == 5 then some (UInt64.ofNat (Nat.gcd a.toNat b.toNat)) else
  if k == 6 then some (UInt64.ofNat (Nat.sqrt a.toNat)) else
  if k == 7 then some (UInt64.ofNat (a.toNat * b.toNat % c.toNat)) else
  if k == 8 then (if b.toNat < 4096 then some (UInt64.ofNat (a.toNat ^ b.toNat % c.toNat)) else none) else
  if k == 9 then some (UInt64.ofBitVec a.toBitVec.cpop) else if k == 10 then some (UInt64.ofBitVec a.toBitVec.clz) else
  if k == 11 then some (UInt64.log2 a) else some 0
def hex (l : List UInt8) : String := String.join (l.map fun b => String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1))
def le8 (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8
def cases : List (UInt64 × UInt64 × UInt64 × UInt64) := [CASES]
#eval do
  for t in cases do
    let (k, a, b, c) : UInt64 × UInt64 × UInt64 × UInt64 := t
    let i := [k.toUInt8] ++ le8 a ++ le8 b ++ le8 c
    IO.println s!"R {hex (m i)} {match own k a b c with | some v => hex (le8 v) | none => "-"}"
'''
lf = os.path.join(W, 'ref.lean')
open(lf, 'w').write('set_option linter.unusedVariables false\n' + PRE + '\n' + LIB + '\n' + calc + OWN.replace('CASES', ', '.join('(%d, %d, %d, %d)' % cs for cs in cases)))
lo = subprocess.run([LEAN, lf], capture_output=True, text=True, check=False)
assert lo.returncode == 0, 'math_diff: Lean failed on %s:\n%s%s' % (lf, lo.stdout[-3000:], lo.stderr[-2000:])
ll = [l[2:] for l in lo.stdout.split('\n') if l.startswith('R ')]
assert len(ll) == len(cases), 'math_diff: Lean printed %d results for %d cases' % (len(ll), len(cases))

bad, own_n = 0, 0
for i, cs in enumerate(cases):
    want = le(model(*cs))
    lm, lown = ll[i].split()
    vals = {'rv': got['rv'][i], 'arm': got['arm'][i], 'lean_m': bytes.fromhex(lm), 'py': want}
    if sem is not None:
        vals['sem'] = sem[i]
    if lown != '-':
        vals['lean_own'] = bytes.fromhex(lown); own_n += 1
    if len(set(vals.values())) != 1:
        bad += 1
        print('DIFF op=%d a=%d b=%d c=%d: %s' % (cs + ({k: v.hex() for k, v in vals.items()},)))

for j, (n, text, s, c, i_, e_) in enumerate(ex):
    vals = {'expect': e_}
    for t in ('rv', 'arm'):
        rc, out, log = run(t, c[t], i_)
        assert rc == 0, 'math_diff: example %s %s: %s' % (n, t, log)
        vals[t] = out
    if sem is not None:
        vals['sem'] = sem[len(cases) + j]
    ef = os.path.join(W, n + '_ref.lean')
    open(ef, 'w').write('set_option linter.unusedVariables false\n' + PRE + '\n' + LIB + '\n' + text + '\ndef hex (l : List UInt8) : String := String.join (l.map fun b => '
                        'String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1))\n#eval IO.println ("R " ++ hex (m %s))\n'
                        % ('[' + ', '.join(str(b) for b in i_) + ']'))
    r = subprocess.run([LEAN, ef], capture_output=True, text=True, check=False)
    assert r.returncode == 0, 'math_diff: Lean failed on %s: %s' % (ef, r.stdout[-2000:])
    vals['lean_m'] = bytes.fromhex([l for l in r.stdout.split('\n') if l.startswith('R ')][0][2:])
    ok = len(set(vals.values())) == 1
    bad += 0 if ok else 1
    print('example %s: in=%s out=%s %s' % (n, i_.hex(), vals['rv'].hex(), 'OK' if ok else 'DIFF %s' % {k: v.hex() for k, v in vals.items()}))

print('math_diff seed %d: %d cases (%d checked against Lean\'s own definitions), %d examples; RISC-V = ARM = %sLean #eval = '
      'Python model: %s' % (SEED, len(cases), own_n, len(ex), '' if sem is None else 'Sem = ', 'OK' if bad == 0 else '%d DIFF' % bad))
sys.exit(1 if bad else 0)
