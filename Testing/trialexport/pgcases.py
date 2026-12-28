#!/usr/bin/env python3
"""TRIAL: the must-pass set of the proof tool. usage: pgcases.py gen|check WORKDIR [JOBS] [FILTER]
gen: the two trial programs, narrow/, and the accept cases of the two prototypes (cases.py), through `prove.sh gen` (table, proof, B2, 50 inputs).
check: today's language: the examples, kernels (+ natural) and probes that nano's front end accepts, through `prove.sh check` (nano's own table
of the user's text is proved to compute Lean's `m`). Prints every failure with its reason; exit 1 if there is one, or if nano refuses a program that is not in notaccepted.txt.
The check that nano reads the text as the table is in the kernel for every text (TextCheck.lean), unless NANO_TEXT=skip."""
import os, re, resource, subprocess, sys, time, glob
from multiprocessing import Pool
T = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.abspath(T + '/../..')
MODE, W = sys.argv[1], os.path.abspath(sys.argv[2]); J = int(sys.argv[3]) if len(sys.argv) > 3 else 2; F = sys.argv[4] if len(sys.argv) > 4 else ''
P = []
if MODE == 'gen':
    for f in ['PtUser', 'SumUser', 'narrow/U32', 'narrow/U8', 'narrow/I64', 'narrow/RootNames', 'narrow/HashClash', 'narrow/LoopCount']: P.append(('trial ' + f, open(f'{T}/{f}.lean').read()))
    sys.argv = ['cases']; sys.path.insert(0, T); import cases; P += cases.CASES
else:
    lib = open(f'{TOP}/Nano/Lib/Math.lean').read()
    for g, p in (('example', 'Testing/nano/v2self/examples/*.lean'), ('kernel', 'Testing/programs/kernels/*.lean'), ('natural', 'Testing/programs/kernels/natural/*.lean'), ('probe', 'Testing/nano/probeset/*/*.lean')):
        for f in sorted(glob.glob(f'{TOP}/{p}')):
            t = open(f).read(); P.append((g + ' ' + os.path.relpath(f, TOP)[:-5], (lib if re.search(r'^-- lib: math$', t, re.M) else '') + t))
P = [p for p in P if F in p[0]][::int(os.environ.get('EVERY', '1'))]          # EVERY=n: each n-th program (gate.sh fast)
assert P, 'no program matches'
def go(k):
    d = f'{W}/{MODE}{k}'; os.makedirs(d, exist_ok=True); open(f'{d}/K{k}.lean', 'w').write(P[k][1])
    t = time.time(); r = subprocess.run([T + '/prove.sh', MODE, f'{d}/K{k}.lean', d], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr, time.time() - t, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1e6
if __name__ == '__main__':
    NOTACC = set(open(T + '/notaccepted.txt').read().splitlines()); new = []; known = []; n = {}; ts = []; mem = 0; small = 0
    with Pool(J, maxtasksperchild=1) as p:
        for (name, _), (rc, out, t, m) in zip(P, p.imap(go, range(len(P)), chunksize=1)):
            assert '; MODE nat' not in out, name                       # these programs must keep the stronger theorem
            g = name.split()[0]; x = n.setdefault(g, [0, 0, 0])
            assert 'AssertionError' not in out, name + '\n' + out     # a wrong output
            if 'front end rejects the text' in out: x[2] += 1; new += [name] if name not in NOTACC else []; continue
            if name.endswith('buf field through projections') and MODE == 'gen':        # known: nano's ownership check refuses `p.b` and `p.a` together
                assert 'B2 rejects the text' in out, 'now accepted: take it off the list of known failures'; known.append(name); continue
            x[rc != 0] += 1; mem = max(mem, m); ts.append((t, name)); small += 'correct;' in out
            if rc: print('FAILED:', name, '|', re.sub(r'\s+', ' ', out[max(0, out.find('error:')):])[:420], flush=True)
    for g, x in n.items(): print(f'{g}: {x[0]} proved, {x[1]} failed, {x[2]} not accepted by nano')
    ts.sort(); print(f'{small} with the front-end check in the kernel; median {ts[len(ts)//2][0]:.1f} s, slowest {ts[-1][0]:.1f} s ({ts[-1][1]}), peak memory {mem:.1f} GB')
    if known: print('known, proved but refused by B2:', known)
    for x in new: print('NANO NO LONGER ACCEPTS (not in notaccepted.txt):', x)
    sys.exit(bool(new) or any(x[1] for x in n.values()))
