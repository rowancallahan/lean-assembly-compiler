#!/usr/bin/env python3
"""test.py WORKDIR: lists that grow (Testing/notes/GROWING_LISTS.md): the compiled programs of programs/ give Lean's own values on RISC-V, ARM and x86-64, for lists of
0 .. 40 numbers, around every power of two and beyond 2^21; and with EVERY amount of work memory from nothing to a bit more than enough they stop with status -1 or give
that value, once for all; nothing outside the work block and the output is written, the work block is full of rubbish at the start.  A status of -2 is an error everywhere: it
cannot happen in 4 GB.  long.lean: an output of 0 to 2^24 + 3 bytes through the shims, which must have room for it (the code is never told how much there is).  `test.py WORKDIR CODE quick`: another compiler, RISC-V only, the short lists (grow_planted.py).  ARM twice: `arm` = the RISC-V code
through rv2arm, `dm` = the compiler of `nano_theorem_dm` (`genNano`: Nano/Codegen/JArm, JArmTop), as a native program.  Run from the repo root; UNPROVEN test glue."""
import os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); H = os.path.dirname(os.path.abspath(__file__)); V = 'Testing/nano/v2self'; CODE = os.path.abspath(sys.argv[2] if len(sys.argv) > 2 else V + '/B2.bin')
random.seed(7); P = ('one', 'places', 'given', 'rounds'); QUICK = sys.argv[3:] == ['quick']; T = {'rv': ['qemu-riscv64']} if QUICK else {'rv': ['qemu-riscv64'], 'arm': ['qemu-aarch64'], 'dm': ['qemu-aarch64'], 'x86': []}; CC = {'rv': 'riscv64-linux-gnu-gcc', 'arm': 'aarch64-linux-gnu-gcc', 'dm': 'aarch64-linux-gnu-gcc', 'x86': 'cc'}
def sh(*c, **k): r = subprocess.run(c, capture_output=True, **k); assert r.returncode == 0, (c, r.stdout[-900:], r.stderr[-900:]); return r.stdout
def save(n, b): assert b, n; open(f'{W}/{n}', 'wb').write(b); return f'{W}/{n}'
for t in T: sh(CC[t], '-O2', '-static', '-no-pie', 'Testing/programs/cleanstop/stop_host.c', '-o', f'{W}/stop_{t}')
sh('riscv64-linux-gnu-gcc', '-O2', '-static', V + '/run/shim/shim_rv.c', '-o', W + '/shim_rv')
def rv(code, text): return sh('qemu-riscv64', W + '/shim_rv', code, input=text)
sh('python3', V + '/native_x86/build_jx86.py'); jx = QUICK or save('jx', rv(V + '/B2.bin', open(V + '/native_x86/jx86_input.txt', 'rb').read()))
A = {**os.environ, 'RUN': f'qemu-riscv64 {W}/shim_rv {V}/arm/rv2arm_rv.bin'}
def native(n, text): save(n + '.lean', text.encode()); sh('lean', '--root=' + W, f'{W}/{n}.lean', '-c', f'{W}/{n}.c'); sh('leanc', '-O2', f'{W}/{n}.c', '-o', f'{W}/{n}')
def armc():
    b = open(V + '/boot/B1.lean').read(); t = ''
    for f in ('JArm', 'JArmTop'): x = open(f'Nano/Codegen/{f}.lean').read(); t += x[x.index('namespace C'):].replace('List UInt8', 'Array UInt8').replace('[]', '#[]') + '\n'
    b, k = re.subn(r'\| \["own"\] => .*', '| ["dm"] => stdout.write (ByteArray.mk (if C.l10 x == 1 then C.e71 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else #[]))', b); assert k == 1
    i = b.index('def readAll'); native('armc', b[:i] + t + b[i:])
QUICK or armc()
SHIM = {'rv': ['qemu-riscv64', W + '/shim_rv'], 'arm': ['qemu-aarch64', W + '/shim_arm'], 'dm': ['qemu-aarch64', W + '/shim_arm'], 'x86': [W + '/shim_x86']}
if not QUICK: sh(CC['arm'], '-O2', '-static', V + '/run/shim/shim_arm.c', '-o', W + '/shim_arm'); sh('cc', '-O2', V + '/run/shim/shim_x86.c', '-o', W + '/shim_x86')
def build(p):
    s = open(f'{H}/programs/{p}.lean').read(); c = save(p + '.rv', rv(CODE, s.encode())); QUICK or save(p + '.x86', rv(jx, open(c, 'rb').read())); QUICK or save(p + '.arm', sh(V + '/arm/rv2arm.sh', c, env=A)); QUICK or save(p + '.dm', sh(W + '/armc', 'dm', input=s.encode()))
    # the same text for Lean, a list of numbers or bytes as an array (BootPrelude); one input per line, as hex
    q = open(V + '/boot/BootPrelude.lean').read() + s.replace('List UInt8', 'Array UInt8').replace('Bytes', 'Array UInt8').replace('[]', '#[]')
    q += '\ndef hx (c : Char) : UInt8 := (if c.toNat < 58 then c.toNat - 48 else c.toNat - 87).toUInt8\ndef un : List Char → Array UInt8 → Array UInt8 | a :: b :: r, o => un r (o.push (hx a * 16 + hx b)) | _, o => o\n'
    q += 'def main (a : List String) : IO Unit := do\n  for l in ← IO.FS.lines a.head! do IO.println (String.join ((m (un (l.drop 1).toString.toList #[])).toList.map fun b => (Nat.toDigits 16 (b.toNat + 256)).tail.asString))\n'
    native(p + '_l', q)
with ThreadPoolExecutor(3) as ex: list(ex.map(build, P if QUICK else (*P, 'long')))
def lean(p, X): save(p + '.in', ''.join('x' + x.hex() + '\n' for x in X).encode()); r = sh(f'{W}/{p}_l', f'{W}/{p}.in').decode().split('\n')[:-1]; assert len(r) == len(X); return [bytes.fromhex(l) for l in r]
def call(t, p, x, work, k):
    o = f'{W}/o_{t}_{k}'; r = subprocess.run(T[t] + [f'{W}/stop_{t}', f'{W}/{p}.{t}', str(work), str(1 << 20), o], input=x, capture_output=True, timeout=60); assert r.returncode == 0, (t, p, x[:20], work, r.stderr)
    s, n, outside, changed, kept = map(int, re.fullmatch(r'(-?\d+) (-?\d+) outside=(\d+) out=(\d+) kept=(\d+)\n', r.stdout.decode()).groups()); assert outside == kept == 0 and s in (0, -1) and (s == 0 or changed == n == 0), (t, p, x[:20], work, r.stdout)
    return open(o, 'rb').read() if s == 0 else None
def par(f, L):
    with ThreadPoolExecutor(4) as ex: return list(ex.map(f, L))
n4 = lambda n: bytes([n // 4 & 255, n // 4 >> 8 & 255, n // 4 >> 16, n % 4])
near = sorted({2 ** k + d for k in range(2, 17) for d in (-1, 0, 1)} | set(range(41))); huge = [] if QUICK else [2 ** 21 - 1, 2 ** 21, 2 ** 21 + 1, 2 ** 21 + 77777, 2 ** 24, 2 ** 24 + 1]
byte = lambda n, top=255: bytes(random.randint(0, top) for _ in range(n))
X = {'one': [n4(n) for n in near + huge], 'places': [bytes([k]) + byte(n) for n in list(range(20)) + [31, 32, 33, 64, 65, 129, 400] for k in (0, 1, 2, 255)], 'given': [byte(n, t) for n in list(range(12)) + [40, 200, 700] for t in (255, 127, 200)], 'rounds': [byte(n) for n in range(36)]}
if __name__ == '__main__':
    for p in P:
        want = lean(p, X[p]); assert len(set(want)) > len(want) // 4, p
        for t in T:
            def f(kx): k, x = kx; g = call(t, p, x, (600 if p == 'one' and k >= len(near) else 8) << 20, f'{p}{k}'); assert g == want[k], ('WRONG VALUE', t, p, x[:40], g and g[:40], want[k][:40])
            par(f, enumerate(X[p]))
        print(f'grow: {p}: {len(want)} inputs, the values of Lean on {", ".join(T)}', flush=True)
    for n in [] if QUICK else (0, 1, 4, 5, 70001, 2 ** 21 + 1, 2 ** 24 + 3):
        x = n.to_bytes(4, 'little'); want = bytes((i * 11400714819323198485 & 2 ** 64 - 1) >> 56 for i in range(n)); assert n > 70001 or lean('long', [x]) == [want]
        for t in T: g = sh(*SHIM[t], f'{W}/long.{t}', input=x); assert g == want, ('WRONG OUTPUT', t, n, len(g))
    QUICK or print(f'grow: long: outputs of 0 to {n} bytes through the shims, right on {", ".join(T)}', flush=True)
    # every amount of memory
    LEAST = (('one', n4(0), 504), ('one', n4(5), 536), ('one', n4(33), 1456), ('places', b'\2abcdefghi', 5624), ('given', b'\1\2\xc8\3\xff\4\5\x90\6', 2800), ('rounds', bytes(20), 1552))   # a block that is lost or too large shows here
    for p, x, least in LEAST:
        want, = lean(p, [x])
        for t in T:
            ok = 8
            while call(t, p, x, ok, 'a') is None: ok *= 2
            ws = list(range(0, ok + 1, 8)) if ok <= 4096 and p != 'rounds' else sorted({0, 8, 16, 232, 240, 248, *range(ok // 2, ok + 1, max(8, (ok // 2) // 512 * 8))})
            r = par(lambda w: call(t, p, x, w, f'm{w}'), ws); k = r.index(want); assert all(g is None for g in r[:k]) and all(g == want for g in r[k:]), ('NOT ONE CHANGE', t, p, x)
            lo, hi = ws[k - 1], ws[k]; F = par(lambda w: call(t, p, x, w, f'm{w}'), range(lo, hi + 9)); j = F.index(want); assert all(g is None for g in F[:j]) and all(g == want for g in F[j:]), ('NOT ONE CHANGE', t, p, x)
            assert lo + j == least, ('LEAST MEMORY', t, p, x, lo + j, least)
            print(f'grow: {p}, {len(x)} bytes, {t}: status -1 below {lo + j} bytes of work memory, from there on the value ({len(ws) + len(F)} sizes)', flush=True)
