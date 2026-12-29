#!/usr/bin/env python3
"""planted.py WORKDIR: seven mistakes in the stage, one at a time (after build.py WORKDIR): each must be noticed by programs/, by the check in the compiler, by a
block left over or by a lack of memory; none may give a wrong value.  Run from the repo root."""
import glob, os, re, subprocess, sys
W = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); s = open(W + '/new.lean').read(); FS = sorted(glob.glob(H + '/programs/*.lean')); assert len(FS) == 22
M = {'free before although named':("if w8 16777216 x q i j == 0 then (let (g1","if w8 16777216 x q i j != 7 then (let (g1"),
 'result freed':("w9 16777216 v (4 * q + 5) a (bget s 7) ^^^ 1","1"),
 'parameters forgotten':("else if k == 1 then w12 m x s f v i j a 0 (bget s 2) 0 e g h c0","else if k == 1 then (f, (e, (g, (h, c0))))"),
 'borrowed freed':("      if (if bget f q == 1 then (if bget f y == 0","      if (if bget f q != 0 then (if bget f y == 0"),
 'temporary not freed':("then w0 (bset e 4 (bget e 4 + 1)) (19 + 5 * r) i else e)","then e else e)"),
 'freed twice':("(bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush z 5) r) 1) 9) 10) 2) q) 1,","(bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush z 5) r) 1) 9) 10) 2) q) 1) 5) r) 1) 9) 10) 2) q) 1,"),
 'argument order changed, eraser':("(bset (bset (bset z1 (b + 3) 2) (b + 4) r) (b + 5) w,","(bset (bset (bset z1 (b + 3) 2) (b + 4) (r - 1)) (b + 5) w,")}
for k, (o, n) in M.items():
    assert s.count(o) == 1, (k, s.count(o)); open(W + '/planted.lean', 'w').write(s.replace(o, n))
    subprocess.run(['lean', '--root=' + W, W + '/planted.lean', '-c', W + '/planted.c'], check=True, capture_output=True); subprocess.run(['leanc', '-O1', W + '/planted.c', '-o', W + '/planted'], check=True)
    r = subprocess.run(['python3', H + '/compare.py', W, 'planted', *FS], capture_output=True, text=True); assert r.stdout, r.stderr[-500:]
    assert 'WRONG VALUE' not in r.stdout, (k, r.stdout); m = int(re.search(r'leave blocks: (\d+)', r.stdout)[1]) + r.stdout.count('OUT OF MEMORY '); assert m > 0, (k, 'not noticed')
    print(f'{k}: noticed by {m}', flush=True)
print('planted: OK')
