#!/usr/bin/env python3
"""nofallback.py WORKDIR FOLDER: every accepted program in FOLDER (run/accepted.h writes them there), after build.py WORKDIR: does the check of the ownership stage accept
it with its frees?  If it says no, the compiler makes the program without frees, which gives the right value but no memory back, and nothing else shows it: so the number
of these programs must be 0."""
import glob, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H = os.path.dirname(os.path.abspath(__file__)); W, D = map(os.path.abspath, sys.argv[1:]); FS = sorted(glob.glob(D + '/*.nano')); assert FS, 'no accepted program'
def words(which, x):
    r = subprocess.run([f'{W}/{which}', 'own'], input=x, capture_output=True); assert r.returncode in (0, 1), (which, r.returncode, r.stderr[-300:]); return r.stdout
def one(f):
    x = open(f, 'rb').read()
    if b'\0' in x: return 'code'   # a translator's input
    if words('strict', x): return 'yes'
    return 'no' if words('new', x) else 'refused'
def ask(FS):
    with ThreadPoolExecutor(os.cpu_count()) as e: return list(e.map(one, FS))
R = ask(FS); n = {k: R.count(k) for k in ('yes', 'no', 'refused', 'code')}
for f, r in zip(FS, R):
    if r in ('no', 'refused'): print(r, f)
assert n['refused'] == 0, 'accepted by the compiler in a step, refused here'
assert n['no'] == 0, f"{n['no']} programs are compiled without frees"
# and it would notice: with a mistake in the stage (planted.py's thirteenth) the check says no on some of programs/
from build import native, sub
t = open(W + '/strict.lean').read(); o = '(bget z (o + 1) ^^^ 1) == 0 then bpush (bpush q 6) 1 else q'; os.chdir(W); native.__globals__['W'] = W
native('strict1', sub(t, o, '(bget z (o + 1) ^^^ 1) == 0 then q else q')); os.replace(W + '/strict', W + '/strict0'); os.replace(W + '/strict1', W + '/strict')
m = ask(sorted(glob.glob(H + '/programs/*.lean'))).count('no'); os.replace(W + '/strict0', W + '/strict'); assert m > 0, 'a planted mistake is not noticed'
print(f"nofallback: {n['yes']} accepted programs, the check says yes to all of them with their frees; with a planted mistake it says no to {m} of programs/")
