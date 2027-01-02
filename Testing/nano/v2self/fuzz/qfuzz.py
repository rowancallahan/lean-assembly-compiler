#!/usr/bin/env python3
"""QEMU differential fuzz on both arches against the Lean reference (unproven glue).

usage: qfuzz.py SEED N WORKDIR [NIN=4]
Programs from nanogen.py.  For each program:
  1. B2 compiles it on RISC-V (qemu-riscv64 + shim_min_rv) and ARM-B2 on AArch64 (qemu-aarch64 + shim_min_arm):
     the two codes must be byte-identical (empty = rejected).
  2. Accepted: arm/rv2arm.sh translates the RISC-V code (qemu-aarch64 + shim_arm + rv2arm_arm.bin).
  3. Each input: the RISC-V code under qemu-riscv64 + shim_rv and the ARM code under qemu-aarch64 + shim_arm.
  4. Reference: semrun_batch.lean (lexAll → refParse → C.o41 → Sem κC), run with `lake env lean` from a package that
     builds Nano.Main.Sem (default Arm/apc, env REFPKG).
Verdicts: B2 rejects ⇒ reference must reject (else GAP: completeness, not soundness).  B2 accepts ⇒ reference must
accept (else ALARM); per input, RV and ARM must agree (status, exit); reference OK ⇒ exit 0 with the reference's
bytes, or status -12 (out of the 1 GiB work memory: RESOURCE, allowed by CompileRuns); reference STOP ⇒ no exit 0.  Anything else is an ALARM, saved under WORKDIR/alarm/.
Needs riscv64/aarch64 gcc, qemu-{riscv64,aarch64}-static, Lean (elan) with Nano.Main.Sem built in REFPKG."""
import os, sys, random, subprocess, shutil, collections

HERE = os.path.dirname(os.path.abspath(__file__)); V2 = os.path.dirname(HERE); ARM = os.path.join(V2, 'arm')
ROOT = os.path.abspath(os.path.join(V2, '../../..')); SHIM = os.path.join(V2, 'run/shim')
REFPKG = os.environ.get('REFPKG', os.path.join(ROOT, 'Arm/apc'))
SEED, N, WORK = int(sys.argv[1]), int(sys.argv[2]), os.path.abspath(sys.argv[3])
NIN = int(sys.argv[4]) if len(sys.argv) > 4 else 4
R = random.Random(SEED)
QR, QA = shutil.which('qemu-riscv64-static'), shutil.which('qemu-aarch64-static')
assert QR and QA, 'qemu-riscv64-static / qemu-aarch64-static missing'
FREE = ['-O2', '-static', '-nostdlib', '-ffreestanding', '-fno-builtin', '-fno-stack-protector']

def sh(cmd, **kw): return subprocess.run(cmd, capture_output=True, **kw)
def build():
    os.makedirs(WORK, exist_ok=True)
    for cc, src, out, extra in [('riscv64-linux-gnu-gcc', 'shim_min_rv.c', 'mrv', FREE), ('aarch64-linux-gnu-gcc', 'shim_min_arm.c', 'marm', FREE),
                                ('riscv64-linux-gnu-gcc', 'shim_rv.c', 'srv', ['-O2', '-static']), ('aarch64-linux-gnu-gcc', 'shim_arm.c', 'sarm', ['-O2', '-static'])]:
        r = sh([cc, *extra, os.path.join(SHIM, src), '-o', os.path.join(WORK, out)]); assert r.returncode == 0, r.stderr

def compile_both(p):
    src, crv, carm = p + '.src', p + '.rv', p + '.armb2'
    a = sh([QR, os.path.join(WORK, 'mrv'), os.path.join(V2, 'B2.bin'), src, crv]).returncode
    b = sh([QA, os.path.join(WORK, 'marm'), os.path.join(ARM, 'B2_arm.bin'), src, carm]).returncode
    assert a == 0 and b == 0, f'compiler run failed {a} {b} on {src}'
    x, y = open(crv, 'rb').read(), open(carm, 'rb').read()
    return x, x == y

def translate(p):
    env = dict(os.environ, RUN=f"{QA} {os.path.join(WORK, 'sarm')} {os.path.join(ARM, 'rv2arm_arm.bin')}")
    with open(p + '.arm', 'wb') as o:
        r = subprocess.run([os.path.join(ARM, 'rv2arm.sh'), p + '.rv'], stdout=o, stderr=subprocess.DEVNULL, env=env)
    assert r.returncode == 0, 'rv2arm failed on ' + p

def run(q, shim, code, inp):
    with open(inp, 'rb') as i:
        r = subprocess.run([q, os.path.join(WORK, shim), code], stdin=i, capture_output=True)
    st = r.stderr.decode(errors='replace').split('status ')[-1].split(',')[0]   # the code's a0 / x0
    return r.returncode, r.stdout, st

def inputs():
    out = []
    for j in range(NIN):
        k = R.choice([0, 1, 2, 3, 7, 8, 15, 16, 31, 64, R.randrange(200)])
        alph = R.choice([range(256), b'0123456789', b'ab \n', [0, 255, 128, 127]])
        out.append(bytes(R.choice(list(alph)) for _ in range(k)))
    return out

def main():
    build()
    gdir = os.path.join(WORK, 'gen'); os.makedirs(gdir, exist_ok=True)
    assert sh([sys.executable, os.path.join(HERE, 'nanogen.py'), str(SEED), str(N), gdir]).returncode == 0
    cnt = collections.Counter(); alarms = []; items = []; man = []
    for i in range(N):
        p = os.path.join(gdir, f'g{i}')
        code, same = compile_both(p)
        if not same: alarms.append((p, 'ARM-B2 code != B2 code')); cnt['ALARM'] += 1
        ins = inputs()
        for j, b in enumerate(ins):
            open(f'{p}.in{j}', 'wb').write(b); man.append(f'{p}.src {p}.in{j} {p}.ref{j}')
        if code: translate(p)
        items.append((p, bool(code), len(ins)))
    manf, resf = os.path.join(WORK, 'manifest.txt'), os.path.join(WORK, 'results.txt')
    open(manf, 'w').write('\n'.join(man) + '\n')
    env = dict(os.environ, MANIFEST=manf, RESULTS=resf, PATH=os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ['PATH'])
    r = sh(['lake', 'env', 'lean', os.path.join(HERE, 'semrun_batch.lean')], cwd=REFPKG, env=env, text=True)
    assert r.returncode == 0, r.stdout[-2000:] + r.stderr[-2000:]
    res = open(resf).read().split('\n')
    assert len([l for l in res if l]) >= len(man), 'reference result count < manifest'
    k = 0
    for p, acc, nin in items:
        refs = res[k:k + nin]; k += nin
        rej = all(x.startswith('REJ') for x in refs)
        if not acc:
            cnt['REJ' if rej else 'GAP'] += 1
            continue
        if rej: alarms.append((p, 'B2 accepts, reference rejects')); cnt['ALARM'] += 1; continue
        for j, ref in enumerate(refs):
            inp = f'{p}.in{j}'
            ra, oa, sa = run(QR, 'srv', p + '.rv', inp); rb, ob, sb = run(QA, 'sarm', p + '.arm', inp)
            if sa != sb or ra != rb:
                cnt['ALARM'] += 1; alarms.append((inp, f'RV/ARM differ: status {sa}/{sb}, exit {ra}/{rb}')); continue
            if ref == 'OK' and sa == '-12':                  # out of work memory (1 GiB): a resource limit (CompileRuns)
                cnt['RESOURCE'] += 1; continue
            if ref == 'OK':
                want = open(f'{p}.ref{j}', 'rb').read()
                ok = ra == 0 and oa == want and ob == want
            else:
                ok = ra != 0
            cnt['OK' if ok else 'ALARM'] += 1
            if not ok: alarms.append((inp, f'ref {ref}: status {sa}, exit {ra}'))
    adir = os.path.join(WORK, 'alarm'); os.makedirs(adir, exist_ok=True)
    for a, why in alarms:
        base = a.split('.in')[0]
        for ext in ('.src',): shutil.copy(base + ext, adir)
        if '.in' in a: shutil.copy(a, adir)
    summary = f'qfuzz seed {SEED} n {N} nin {NIN}: ' + ' '.join(f'{c}={cnt[c]}' for c in sorted(cnt))
    print(summary); [print('ALARM', a, why) for a, why in alarms[:20]]
    open(os.path.join(WORK, 'summary.txt'), 'w').write(summary + '\n' + '\n'.join(f'ALARM {a} {w}' for a, w in alarms) + '\n')
    assert N < 10 or 2 * (cnt['REJ'] + cnt['GAP']) <= N, f"nano rejects {cnt['REJ'] + cnt['GAP']} of {N} programs, over half: the test covers little"
    return 1 if alarms else 0

if __name__ == '__main__':
    sys.exit(main())
