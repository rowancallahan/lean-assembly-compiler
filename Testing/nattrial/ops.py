#!/usr/bin/env python3
"""NAT-TRIAL: ops.py [JOBS]: each operation alone on all pairs of edge values: the exact result, or a stop exactly when the exact result does not fit.
The exact result is Python's (Lean's `/` `%` on `Int`: remainder never negative); Lean's own `m` is compared on the fly by natfuzz/intfuzz."""
import subprocess, sys, os, tempfile
from concurrent.futures import ThreadPoolExecutor
from run import run
from intfuzz import ediv, emod
H = os.path.dirname(os.path.abspath(__file__)); B = 2 ** 64; T = 2 ** 63
N = [0, 1, 2, 3, 255, 2**32 - 1, 2**32, 2**32 + 1, T - 1, T, T + 1, B - 2, B - 1]
I = [0, 1, -1, 2, -2, 7, -7, 3037000499, 3037000500, -3037000500, 2**32, T - 1, 1 - T, -T]
W8 = 'def w8 (x : List UInt8) (i : UInt64) : UInt64 := ' + ' + '.join(f'(rd x (i + {k})) * {256**k}' for k in range(8)) + '\n'
OUT = ''.join(f'put (' for _ in range(8)) + '[]' + ''.join(f') (r >>> {8*k})' for k in range(8))
NOP = {'+': lambda a, b: a + b, '*': lambda a, b: a * b, '-': lambda a, b: max(a - b, 0), '/': lambda a, b: a // b if b else 0, '%': lambda a, b: a % b if b else a}
IOP = {'+': lambda a, b: a + b, '*': lambda a, b: a * b, '-': lambda a, b: a - b, '/': ediv, '%': emod}
CMP = {'<': lambda a, b: a < b, '≤': lambda a, b: a <= b, '=': lambda a, b: a == b, '≠': lambda a, b: a != b}
def cases():
    n = 'let a : Nat := (w8 x 0).toNat; let b : Nat := (w8 x 8).toNat; '
    for o, f in NOP.items(): yield f'Nat {o}', n + f'let r : UInt64 := (a {o} b).toUInt64; ', N, f, B, 0
    yield 'Nat succ', n + 'let r : UInt64 := (Nat.succ a + 0 * b).toUInt64; ', N, lambda a, b: a + 1, B, 0
    for o, f in CMP.items(): yield f'Nat {o}', n + f'let r : UInt64 := if a {o} b then 1 else 0; ', N, f, B, 0
    # an Int is made from its word without an operation that can stop: the low 63 bits, and -2^63 if the top bit is set
    i = 'let a : Int := toI (w8 x 0); let b : Int := toI (w8 x 8); '
    r = 'let q : Int := {}; let r : UInt64 := if q < 0 then 0 - q.natAbs.toUInt64 else q.natAbs.toUInt64; '
    for o, f in IOP.items(): yield f'Int {o}', i + r.format(f'a {o} b'), I, f, T, -T
    yield 'Int neg', i + r.format('-a + 0 * b'), I, lambda a, b: -a, T, -T
    yield 'Int toNat', i + r.format('((a.toNat : Int) + 0 * b)'), I, lambda a, b: max(a, 0), T, -T
    for o, f in CMP.items(): yield f'Int {o}', i + f'let r : UInt64 := if a {o} b then 1 else 0; ', I, f, T, -T
TOI = 'def toI (w : UInt64) : Int := if w < 9223372036854775808 then Int.ofNat w.toNat else Int.ofNat (w - 9223372036854775808).toNat + (-9223372036854775808)\n'
def one(c):
    name, body, vals, f, hi, lo = c
    with tempfile.TemporaryDirectory() as d:
        open(d + '/t.lean', 'w').write(f'import ProofGen\nnamespace NanoUser\n{W8}{TOI if name[0] == "I" else ""}def m (x : List UInt8) : List UInt8 := {body}{OUT}\nend NanoUser\nnamespace NanoUser\nnano_prove gen "{d}/t"\n')
        r = subprocess.run(['lean', '--tstack=400000', '-DElab.async=false', '-DmaxRecDepth=100000', d + '/t.lean'], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=os.environ.get('PGLIB', H + '/../trialexport/.lake/build/lib/lean'), NANO_TEXT='skip'))
        assert 'nano_prove ok' in r.stdout, (name, r.stdout[:1500])
        subprocess.run([H + '/nr.sh', d + '/t.nano'], check=True, capture_output=True)
        ok = st = 0; ins = []; big = 0
        for a in vals:
            for b in vals:
                e = int(f(a, b)); s, n, out = run(d + '/t.bin', (a % B).to_bytes(8, 'little') + (b % B).to_bytes(8, 'little'))
                if lo <= e < hi: assert s == 0 and out == (e % B).to_bytes(8, 'little'), ('WRONG', name, a, b, e, s, out); ok += 1; ins.append(n)
                else: assert s == -12 and out is None, ('NO STOP', name, a, b, e, s, out); st += 1; big = n
        return f'{name:10} {ok:4} exact {st:4} stops   instructions {min(ins)}-{max(ins)}; a stop {big}'
if __name__ == '__main__':
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 2) as p:
        for l in p.map(one, cases()): print(l, flush=True)
