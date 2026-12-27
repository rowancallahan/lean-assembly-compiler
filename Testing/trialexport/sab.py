#!/usr/bin/env python3
"""TRIAL: self-test of the proof tool's checked mode. Lean gets a program with ONE token changed, nano the original text: the tool must give no
theorem. A pair that is proved all the same is printed with its change (it must then be a change without effect). Exit 1 if such a pair has other outputs in Lean (differ.py), if more than 1 in 20 are proved,
or fewer than half end with "not shown equal". usage: sab.py WORKDIR [N]"""
import glob, os, random, re, subprocess, sys
from multiprocessing import Pool
from differ import differ
T = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.abspath(T + '/../..'); W = os.path.abspath(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 40
TOK = re.compile(r"--[^\n]*|/-.*?-/|\s+|[A-Za-z_][A-Za-z0-9_'.]*|\d+|<<<|>>>|&&&|\|\|\||\^\^\^|:=|=>|==|.", re.S)
SW = {'+': '-', '-': '+', '*': '+', '&&&': '|||', '|||': '&&&', '^^^': '|||', '<<<': '>>>', '>>>': '<<<', '<': '==', '==': '<', '/': '%', '%': '/'}
r = random.Random(20261227); P = []
fs = sorted(glob.glob(f'{TOP}/Testing/nano/v2self/examples/*.lean') + glob.glob(f'{TOP}/Testing/programs/kernels/*.lean'))
while len(P) < N:
    f = r.choice(fs); t = open(f).read()
    if re.search(r'^-- lib: math$', t, re.M): continue
    k = TOK.findall(t); c = [i for i, x in enumerate(k) if x in SW or x.isdigit() and k[i-2:i-1] != ['|']]
    if not c: continue
    i = r.choice(c); x = k[i]
    P.append((f, t, ''.join(k[:i] + [SW.get(x) or str(int(x) + 1)] + k[i+1:]), f"{os.path.basename(f)}: {x} -> {SW.get(x) or int(x) + 1} after {''.join(k[max(0, i-6):i])!r}"))
def go(j):
    _, t, u, _ = P[j]; d = f'{W}/s{j}'; os.makedirs(d, exist_ok=True); open(f'{d}/N.lean', 'w').write(t); open(f'{d}/L.lean', 'w').write(u)
    x = subprocess.run([T + '/prove.sh', 'check', f'{d}/L.lean', d], capture_output=True, text=True, env=dict(os.environ, NANOTEXT=f'{d}/N.lean')); return x.returncode, x.stdout + x.stderr
if __name__ == '__main__':
    n = {}; S = []
    with Pool(2) as p:
        for (f, _, _, w), (rc, o) in zip(P, p.imap(go, range(N), chunksize=1)):
            k = 'PROVED' if rc == 0 else 'no theorem: not shown equal' if 'not shown equal' in o else 'no theorem: Lean rejects the changed text' if 'nano_prove:' not in o else 'no theorem: other'
            n[k] = n.get(k, 0) + 1
            if k == 'PROVED': S.append(w)
            if k in ('PROVED', 'no theorem: other'): print(k, w, '|', re.sub(r'\s+', ' ', o[o.find('nano_prove'):])[:200], flush=True)
    for w, x in differ([(p[3], p[1], p[2]) for p in P if p[3] in S], 2).items(): assert x is None, ('PROVED, BUT THE CHANGED PROGRAM GIVES ANOTHER OUTPUT', w, x)
    known = {l.split('\t')[0] for l in open(T + '/harmless.txt')}; new = [w for w in S if 'sab ' + w not in known]; assert not new, ('PROVED AND NOT IN harmless.txt: look at the change, then add it with the reason', new)
    print(n); assert sum(n.values()) == N and n.get('PROVED', 0) * 20 <= N and n.get('no theorem: not shown equal', 0) * 2 >= N, 'the damage is not noticed'
