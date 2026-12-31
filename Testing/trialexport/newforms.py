#!/usr/bin/env python3
"""TRIAL: newforms.py DIR SEED N [JOBS]: programs of the repo's own generators, for two forms: `match` on a def's own counter (numrule's ctr_fuzz.py) and buffers handed on by
defs, pairs, ifs and loops (own/pass.py: its fixed programs and random ones).
1. All 3 N + N through oracle.py with the program itself as text. Allowed: proved, nano_rejects, lean_rejects; proved must be: 1 in 20 of the loops, all fixed programs, 3 in 4 of the random buffer programs.
2. The first N/10 of each that were proved, through generate mode: proof, code from B2, 50 inputs against Lean's `m`. Two refusals are allowed and counted: programs that B2
   also refuses as written (a buffer used twice), and the clear errors of the tool.
Exit 1 on anything else."""
import collections, glob, os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
D, SEED, N = os.path.abspath(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); J = int(sys.argv[4]) if len(sys.argv) > 4 else 4
H = os.path.dirname(os.path.abspath(__file__)); V = H + '/../nano/v2self'; os.makedirs(D, exist_ok=True); sys.path.insert(0, H)
from oracle import check
def part(path, end, begin='import'):       # the generator's part of a test script: from the first line that starts with `begin` to the line that starts with `end`
    t = open(path).read(); a = t.index('\n' + begin) + 1; b = t.index('\n' + end); g = {'__file__': os.path.abspath(path)}; exec(compile(t[a:b], path, 'exec'), g); return g
ctr = part(glob.glob(V + '/**/ctr_fuzz.py', recursive=True)[0], 'INS=')
old = os.getcwd(); os.chdir(H + '/../..'); sys.argv = ['pass.py', D]
t = open(V + '/own/pass.py').read(); own = {'V': 'Testing/nano/v2self'}; a = t.index("\nM='def m"); exec(compile('import random\n' + t[a:t.index('\ndef fixed(')] + t[t.index("\nRT={'B'"):t.index('\ndef called(')], 'pass.py', 'exec'), own); os.chdir(old)
P = {f'c{i}': ctr['prog'](random.Random(f'{SEED}/{i}'))[0] for i in range(3 * N)}
P.update({'o_' + n: s for n, s in own['P'].items()}); P.update({f'b{i}': own['gen'](random.Random(SEED * 100000 + i)) for i in range(N)})
# lists written with their elements: nano reads `[a, b]` as `put (put [] a) b`
LIT = ['[65, 66, (rd x 0).toUInt8]', 'if len x < 3 then [10] else put (put [1, 2] 3) (len x)', 'match rd [1, 2] 0 with | 0 => [7] | _ => put [] (len x)']
P.update({f'l{i}': f'def m (x : List UInt8) : List UInt8 := {b}' for i, b in enumerate(LIT)})
L = []
for n, s in P.items(): open(f'{D}/{n}.lean', 'w').write(s if s.endswith('\n') else s + '\n'); L.append((n, f'{D}/{n}.lean', f'{D}/{n}.lean'))
WRONG = [(f'w{i}', f'{D}/l{i}.lean', f'{D}/w{i}.nano') for i in (0, 1)]      # another element in nano's text: must not be proved
for i in (0, 1): open(f'{D}/w{i}.nano', 'w').write(P[f'l{i}'].replace('[65, 66', '[65, 67').replace('[1, 2]', '[1, 3]') + '\n')
w = check(WRONG, jobs=J); assert [x['verdict'] for x in w] == ['different'] * 2, w
R = check(L, jobs=J); bad = 0; ok = []
for k in 'cobl':
    q = [x for x in R if x['id'][0] == k]; c = collections.Counter(x['verdict'] for x in q); print({'c': 'counter loops', 'o': 'buffers, fixed', 'b': 'buffers, random', 'l': 'lists with elements'}[k], dict(c)); assert c['proved'] >= len(q) * {'c': 1 / 20, 'o': 1, 'b': 3 / 4, 'l': 1}[k], c
    ok.append([x['id'] for x in q if x['verdict'] == 'proved'])
for x in R:
    if x['verdict'] not in ('proved', 'nano_rejects', 'lean_rejects'): bad += 1; print('ORACLE', x['verdict'], x['id'], x['detail'][:300], '\n' + P[x['id']])
def gen(n):
    o = subprocess.run([H + '/prove.sh', 'gen', f'{D}/{n}.lean', f'{D}/g_{n}'], capture_output=True, text=True, env=dict(os.environ, NANO_TEXT='skip')); s = o.stdout + o.stderr
    if o.returncode == 0: return n, 'proved, code = Lean', ''
    e = next((l for l in s.splitlines() if 'nano_prove: ' in l and 'error' in l), '')
    if 'B2 rejects the text' in s:       # only where nano's compiler also refuses the program as written
        z = f'{D}/g_{n}/direct.bin'; subprocess.run([f'{D}/g_{n}/nanorun', V + '/B2.bin', f'{D}/{n}.lean', z, '1024'], capture_output=True)
        return (n, 'BAD', 'B2 accepts the program as written, not the generated text') if os.path.exists(z) and os.path.getsize(z) else (n, 'B2 rejects, also as written', '')
    if e and 'the generated text' not in e and 'kernel refuses' not in e: return n, 'refused: ' + e.split('nano_prove: ', 1)[1][:70], ''
    return n, 'BAD', s[-600:]
G = ok[0][:N // 10] + ok[1] + ok[2][:N // 10] + ok[3]
with ThreadPoolExecutor(J) as p: res = list(p.map(gen, G))
print('generate mode:', dict(collections.Counter(k for _, k, _ in res)))
assert sum(k.startswith('proved') for _, k, _ in res) * 2 >= len(G)
for n, k, s in res:
    if k == 'BAD': bad += 1; print('GENERATE', n, s, '\n' + P[n])
print(f'{len(P)} programs, {len(G)} also generated, {bad} bad'); sys.exit(bad > 0)
