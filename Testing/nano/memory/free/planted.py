#!/usr/bin/env python3
"""planted.py WORKDIR [NAME..]: thirteen mistakes in the stage, one at a time (after build.py WORKDIR): each must be noticed by programs/, by the check in the compiler, by a
block left over or by a lack of memory; none may give a wrong value.  Run from the repo root."""
import glob, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); s = open(W + '/new.lean').read(); FS = sorted(glob.glob(H + '/programs/*.lean')); assert len(FS) == 29
M = {'free before although named':("w49 e g h q (w8 16777216 x q i j)","w49 e g h q 0"),
 'result freed':("w9 16777216 v (4 * q + 5) a (bget s 7) ^^^ 1","1"),
 'parameters forgotten':("(if k == 0 then 0 else if p == 1 then 1 else","(if k == 0 then 0 else if p == 1 then 0 else"),
 'borrowed freed':("      if (if bget f q == 1 then (if bget f y == 0","      if (if bget f q != 0 then (if bget f y == 0"),
 'temporary not freed':("then w0 (bset e 4 (bget e 4 + 1)) (19 + 5 * r) i else e)","then e else e)"),
 'freed twice':("(bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush z 5) r) 1) 9) 10) 2) q) 1,","(bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush z 5) r) 1) 9) 10) 2) q) 1) 5) r) 1) 9) 10) 2) q) 1,"),
 'argument order changed, eraser':("(bset (bset (bset z1 m 2) (m + 1) r) (m + 2) w,","(bset (bset (bset z1 m 2) (m + 1) (r - 1)) (m + 2) w,"),
 'read before it is used up, no name':("(if d < 3 then 0 else w45 ","(if d < 99 then 0 else w45 "),
 'arm of a value, not freed':("w51 x s f1 v z1 e0 j k (bget s (13 + 8 * k)) else (z1, (e0, k0))","(z1, (e0, 0)) else (z1, (e0, k0))"),
 'arm of a value, the wrong arm':("w49 e g h q (d ^^^ 1)","w49 e g h q d"),
 'arm of a value, its result freed':("(if w9 16777216 v (4 * q + 5) a (bget s 7) == 1 then 1 else bget f (bget s 6 + q))","bget f (bget s 6 + q)"),
 'arm of a value, used up by both':("d ^^^ bget f (u + q) else","d ||| bget f (u + q) else"),
 'a value that is a pair of one, not in another':("(bget z (o + 1) ^^^ 1) == 0 then bpush (bpush q 6) 1 else q","(bget z (o + 1) ^^^ 1) == 0 then q else q")}
def one(kv):
    k, (o, n) = kv; P = f'planted{list(M).index(k)}'
    assert s.count(o) == 1, (k, s.count(o)); open(f'{W}/{P}.lean', 'w').write(s.replace(o, n))
    subprocess.run(['lean', '--root=' + W, f'{W}/{P}.lean', '-c', f'{W}/{P}.c'], check=True, capture_output=True); subprocess.run(['leanc', '-O1', f'{W}/{P}.c', '-o', f'{W}/{P}'], check=True)
    r = subprocess.run(['python3', H + '/compare.py', W, P, *FS], capture_output=True, text=True); assert r.stdout, r.stderr[-500:]
    assert 'WRONG VALUE' not in r.stdout, (k, r.stdout); m = int(re.search(r'leave blocks: (\d+)', r.stdout)[1]) + r.stdout.count('OUT OF MEMORY '); assert m > 0, (k, 'not noticed')
    print(f'{k}: noticed by {m}', flush=True)
only = sys.argv[2:] or list(M); assert set(only) <= set(M)
with ThreadPoolExecutor(2) as e: list(e.map(one, [(k, M[k]) for k in only]))
print('planted: OK')
