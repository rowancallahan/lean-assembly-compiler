#!/usr/bin/env python3
"""TRIAL: ordinary Lean forms (forms.txt: `## name`, then a program) through `prove.sh gen`. usage: pgforms.py WORKDIR [JOBS] [FILTER] [FILE]
Prints one line per form: ok (proved, B2 accepts, equal to Lean on 50 inputs) or the reason."""
import os, re, subprocess, sys
from multiprocessing import Pool
T = os.path.dirname(os.path.abspath(__file__)); W = os.path.abspath(sys.argv[1]); J = int(sys.argv[2]) if len(sys.argv) > 2 else 3; F = sys.argv[3] if len(sys.argv) > 3 else ''
P = [p.split('\n', 1) for p in re.split(r'(?m)^## ', open(sys.argv[4] if len(sys.argv) > 4 else T + '/forms.txt').read())[1:]]; P = [p for p in P if F in p[0]]
def go(k):
    d = f'{W}/{k}'; os.makedirs(d, exist_ok=True); open(f'{d}/F{k}.lean', 'w').write(P[k][1])
    r = subprocess.run([T + '/prove.sh', 'gen', f'{d}/F{k}.lean', d], capture_output=True, text=True, env=dict(os.environ, NANO_TEXT='skip', SECS='60')); o = r.stdout + r.stderr
    assert 'AssertionError' not in o, P[k][0] + '\n' + o      # a wrong output
    m = re.search(r'error: (.*?)(?:\nP_|\Z)', o, re.S)
    return 'ok' if r.returncode == 0 else 'B2 rejects the text' if 'B2 rejects' in o else re.sub(r'\s+', ' ', m[1] if m else o[-300:])[:260]
if __name__ == '__main__':
    n = 0
    with Pool(J) as p:
        for (name, _), r in zip(P, p.imap(go, range(len(P)))): n += r == 'ok'; print(f'{name}: {r}', flush=True)
    print(f'{n} of {len(P)} ok')
