#!/usr/bin/env python3
"""build.py WORKDIR: the compiler as native programs for the tests in this folder; run from the repo root.  Each reads a source on stdin; with the argument `own` it
gives the AST that goes to the generator.  new = the compiler; strict = without its way back to a program without frees (it refuses where the check says no); plain =
it never writes a free; nanorun.  The check must accept the compiler's own source.  UNPROVEN test glue."""
import os, re, subprocess, sys
W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); V = 'Testing/nano/v2self'
def run(*c, **k): r = subprocess.run(c, capture_output=True, **k); assert r.returncode == 0, (c, r.stdout[-1500:], r.stderr[-1500:]); return r.stdout
def sub(s, o, n): assert s.count(o) == 1, (s.count(o), o); return s.replace(o, n)
def native(name, text):
    open(f'{W}/{name}.lean', 'w').write(text); run('lean', '--root=' + W, f'{W}/{name}.lean', '-c', f'{W}/{name}.c'); run('leanc', '-O2', f'{W}/{name}.c', '-o', f'{W}/{name}')
if __name__ == '__main__':
    run('cc', '-O2', V + '/run/nanorun.c', '-o', W + '/nanorun')
    run('python3', V + '/boot/build_B1.py')   # B1.lean is not in the repository: an old one tested another compiler than B2.bin
    s = open(V + '/boot/B1.lean').read(); src = open(V + '/self_S_input.txt', 'rb').read()
    new, n = re.subn(r'\| \["own"\] => .*', '| ["own"] => stdout.write (ByteArray.mk (wordsToBytes (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))))))', s); assert n == 1
    native('new', new); native('strict', sub(new, '(let (y, q) := w31 1000 x bnew 0; if q == 1 then y else bnew)', 'bnew')); native('plain', sub(new, 'w31 1000 x bnew 1', 'w31 1000 x bnew 0'))
    b = open(V + '/B2.bin', 'rb').read(); p = run(W + '/plain', input=src); assert p and run(W + '/strict', input=src) == b, 'the check says no on the compiler itself'
    print(f'build: the check accepts the compiler; {len(b)} bytes, {len(p)} without frees')
