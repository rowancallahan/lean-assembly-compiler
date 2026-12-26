#!/usr/bin/env python3
"""run_kernels.py [WORKDIR] [NAME ...]: the kernel probes of Testing/programs/kernels (UNPROVEN glue; KERNELS.md).

For every kernel ./NAME.lean (optionally only the NAMEs given) and every `-- case (hex): IN -> OUT` line:
  rv    compiled by B2 (qemu-riscv64 + shim_rv), run on qemu-riscv64
  arm   compiled by GA_arm (qemu-aarch64 + shim_arm), run on qemu-aarch64
  x86   B2's RISC-V code translated by the J -> x86-64 translator (JX86, itself compiled by B2), run natively
  lean  the same source under Lean: `#eval m IN` on Nano/Main/Prelude.lean (+ Nano/Lib/Math.lean) + the program
  OUT   the committed expectation (ref.py checks it against an independent Python model)
All must be equal; a run must end with status 0 (or 1 = empty output). A difference between a compiled run and Lean is
a MISCOMPILE. The compilers get the file as it is, comments included; `-- lib: math` prepends Nano/Lib/Math.lean.
Then natural/*.lean, the spellings one would write first (`-- of: NAME` takes NAME's cases): Lean must accept them and
give OUT; nano's verdict is recorded, and where B2 accepts one it is compiled and compared like a kernel.
Exit 1 on any difference or rejection of a kernel.
TARGETS=rv,arm,x86 (default: all three; x86 needs an x86-64 Linux host). Needs riscv64/aarch64 gcc, cc,
qemu-riscv64, qemu-aarch64 (or the -static names), Lean (~/.elan/bin/lean or PATH)."""
import os, platform, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
V = os.path.join(ROOT, 'Testing', 'nano', 'v2self')
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(W, exist_ok=True)
TARGETS = os.environ.get('TARGETS', 'rv,arm,x86').split(',')
assert TARGETS[0] == 'rv' and set(TARGETS) <= {'rv', 'arm', 'x86'}, 'TARGETS must start with rv: %s' % TARGETS
assert 'x86' not in TARGETS or platform.machine() == 'x86_64', 'TARGETS has x86 but this host is %s' % platform.machine()
LIB = open(os.path.join(ROOT, 'Nano', 'Lib', 'Math.lean')).read()
PRE = open(os.path.join(ROOT, 'Nano', 'Main', 'Prelude.lean')).read()
LEAN = os.path.expanduser('~/.elan/bin/lean') if os.path.exists(os.path.expanduser('~/.elan/bin/lean')) else 'lean'
CASE = re.compile(r'^-- case \(hex\): ([0-9a-f ]*)-> ([0-9a-f ]*)$', re.M)


def sh(cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def tool(*names):
    for n in names:
        if shutil.which(n):
            return shutil.which(n)
    sys.exit('run_kernels: none of %s on PATH' % (names,))


SHIM = {t: os.path.join(W, 'shim_' + t) for t in TARGETS}
Q = {'rv': [tool('qemu-riscv64', 'qemu-riscv64-static')]}
sh(['riscv64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_rv.c'), '-o', SHIM['rv']])
if 'arm' in TARGETS:
    Q['arm'] = [tool('qemu-aarch64', 'qemu-aarch64-static')]
    sh(['aarch64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_arm.c'), '-o', SHIM['arm']])
if 'x86' in TARGETS:
    Q['x86'] = []
    sh(['cc', '-O2', os.path.join(V, 'run', 'shim', 'shim_x86.c'), '-o', SHIM['x86']])


def run(t, code, inp):  # -> (status of the shim's status line, output)
    r = subprocess.run(Q[t] + [SHIM[t], code], input=inp, capture_output=True, check=False)
    st = re.search(r'status (-?\d+)', r.stderr.decode())
    assert st, 'run_kernels: %s run of %s: no status line (exit %d): %s' % (t, code, r.returncode, r.stderr.decode()[-300:])
    return int(st.group(1)), r.stdout


def build(t, compiler, src, out):  # compiler binary for target t: source/code bytes in, code out; '' if rejected
    st, code = run(t, compiler, src)
    open(out, 'wb').write(code)
    return len(code) > 0


JX86 = os.path.join(W, 'jx86_rv.bin')
if 'x86' in TARGETS:  # the translator, as native_x86/test_jx86.sh builds it
    sh([sys.executable, os.path.join(V, 'native_x86', 'build_jx86.py')])
    assert build('rv', os.path.join(V, 'B2.bin'), open(os.path.join(V, 'native_x86', 'jx86_input.txt'), 'rb').read(), JX86), \
        'run_kernels: B2 rejects the J -> x86-64 translator'


def parse(path):
    text = open(path).read()
    lib = re.search(r'^-- lib: math$', text, re.M) is not None
    wanted = re.search(r'^-- wanted: (.*)$', text, re.M)
    of = re.search(r'^-- of: (\S+)$', text, re.M)
    cases = [(bytes.fromhex(a), bytes.fromhex(b)) for a, b in CASE.findall(text)]
    return dict(lib=lib, wanted=wanted.group(1) if wanted else '', of=of.group(1) if of else None, cases=cases, body=text)


def nano_src(k):
    return (LIB if k['lib'] else '') + k['body']


def compile_all(name, k):  # -> {target: code path} or None if B2 rejects
    src = nano_src(k).encode()
    open(os.path.join(W, name + '.src'), 'wb').write(src)
    out = {t: os.path.join(W, '%s.%s.bin' % (name, t)) for t in TARGETS}
    if not build('rv', os.path.join(V, 'B2.bin'), src, out['rv']):
        return None
    if 'arm' in TARGETS:
        assert build('arm', os.path.join(V, 'native_arm', 'GA_arm.bin'), src, out['arm']), \
            'run_kernels: %s: B2 accepts, GA_arm REJECTS' % name
    if 'x86' in TARGETS:
        assert build('rv', JX86, open(out['rv'], 'rb').read(), out['x86']), 'run_kernels: %s: JX86 rejects B2\'s code' % name
    return out


def lean(name, k, cases):  # -> list of outputs, or None if Lean rejects the program
    f = os.path.join(W, name + '_ref.lean')
    ev = ''.join('#eval IO.println ("R " ++ hex (m [%s]))\n' % ', '.join(str(b) for b in i) for i, _ in cases)
    open(f, 'w').write('set_option linter.unusedVariables false\nset_option maxRecDepth 100000\n' + PRE + '\n'
                       + (LIB + '\n' if k['lib'] else '') + k['body']
                       + '\ndef hex (l : List UInt8) : String := String.join (l.map fun b => '
                         'String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1))\n' + ev)
    r = subprocess.run([LEAN, f], capture_output=True, text=True, check=False)
    if r.returncode != 0:
        print(r.stdout[-1500:], r.stderr[-500:])
        return None
    out = [bytes.fromhex(l[2:]) for l in r.stdout.split('\n') if l.startswith('R ')]
    assert len(out) == len(cases), 'run_kernels: Lean printed %d results for %d cases of %s' % (len(out), len(cases), name)
    return out


def check(name, k, cases, codes, lo):  # -> number of differing cases
    bad = 0
    for j, (i, e) in enumerate(cases):
        vals = {'expect': e, 'lean': lo[j]}
        for t in TARGETS:
            st, o = run(t, codes[t], i)
            assert st in (0, 1), 'run_kernels: %s case %d on %s: status %d' % (name, j, t, st)
            vals[t] = o
        if len(set(vals.values())) != 1:
            bad += 1
            mis = any(vals[t] != vals['lean'] for t in TARGETS)
            print('%s %s case %d in=%s: %s' % ('MISCOMPILE' if mis else 'DIFF', name, j, i.hex(), {a: b.hex() for a, b in vals.items()}))
    return bad


only = sys.argv[2:]
sh([sys.executable, os.path.join(HERE, 'ref.py')])
names = sorted(f[:-5] for f in os.listdir(HERE) if f.endswith('.lean'))
assert set(only) <= set(names), 'run_kernels: unknown kernel in %s' % only
K = {n: parse(os.path.join(HERE, n + '.lean')) for n in names}
bad, ncase = 0, 0
print('| program | cases | compiles | %s = Lean = expect | wanted |' % ' = '.join(TARGETS))
print('|---|--:|---|---|---|')
for n in only or names:
    k = K[n]
    assert k['cases'] and k['wanted'], 'run_kernels: %s has no case or no `-- wanted:` line' % n
    codes = compile_all(n, k)
    lo = lean(n, k, k['cases'])
    assert lo is not None, 'run_kernels: Lean rejects %s' % n
    if codes is None:
        bad += 1
        print('| %s | %d | REJECTED by B2 | - | %s |' % (n, len(k['cases']), k['wanted']))
        continue
    b = check(n, k, k['cases'], codes, lo)
    bad += b
    ncase += len(k['cases'])
    print('| %s | %d | yes | %s | %s |' % (n, len(k['cases']), 'yes' if b == 0 else '**NO (%d)**' % b, k['wanted']), flush=True)

WD = os.path.join(HERE, 'natural')
nw = 0
print('\n| natural spelling (natural/) | of | Lean accepts, = expect | nano (B2) | feature |')
print('|---|---|---|---|---|')
for f in sorted(os.listdir(WD)):
    k = parse(os.path.join(WD, f))
    n = f[:-5]
    assert k['of'] in K and k['wanted'], 'run_kernels: natural/%s needs `-- of: KERNEL` and `-- wanted:`' % f
    if only and k['of'] not in only:
        continue
    k['lib'] = K[k['of']]['lib']
    cases = K[k['of']]['cases']
    lo = lean('natural_' + n, k, cases)
    assert lo is not None and lo == [e for _, e in cases], 'run_kernels: natural/%s: Lean rejects it or differs from expect' % f
    codes = compile_all('natural_' + n, k)
    verdict = 'rejected'
    if codes is not None:
        b = check('natural/' + n, k, cases, codes, lo)
        bad += b
        verdict = 'ACCEPTED, %s' % ('= Lean' if b == 0 else '**differs (%d)**' % b)
    nw += 1
    print('| %s | %s | yes | %s | %s |' % (n, k['of'], verdict, k['wanted']), flush=True)

print('\nrun_kernels: %d kernels, %d cases, %d natural spellings; %s = Lean #eval = expect: %s'
      % (len(only or names), ncase, nw, ' = '.join(TARGETS), 'OK' if bad == 0 else '%d BAD' % bad))
sys.exit(1 if bad else 0)
