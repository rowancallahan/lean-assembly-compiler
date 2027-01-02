#!/usr/bin/env python3
"""TRIAL: gate_faults.py WORKDIR [FILTER]: does each step of gate.sh fail when it should? In a copy of the repo, one fault at a time is planted, and the one step
that must notice it is run (ONLY=..). Every step without a fault first (the control) must pass. Exit 1 if a step passes with a fault, or fails at another
place than expected (the text in the last column must be in its output). About an hour; not part of gate.sh. The table is also the documentation."""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); TOP = os.path.abspath(H + '/../..'); C = os.path.abspath(sys.argv[1]) + '/copy'; F = sys.argv[2] if len(sys.argv) > 2 else ''
assert not os.path.exists(C), C; os.makedirs(C); T = C + '/Testing/trialexport'; V = C + '/Testing/nano/v2self'; N = C + '/Testing/nattrial'
subprocess.run(f'cd {TOP} && git ls-files -co --exclude-standard -z | tar c --null -T - | tar x -C {C} && cp -r Testing/trialexport/.lake {T}/', shell=True, check=True)
def sub(path, a, b):                       # one place, exactly
    def do(): t = open(path).read(); assert t.count(a) == 1, (path, a, t.count(a)); open(path, 'w').write(t.replace(a, b))
    return do, [path]
def add(path, text): return (lambda: open(path, 'a').write(text)), [path]
def new(path, text): return (lambda: open(path, 'w').write(text)), [path]
def wrong_compiler():                      # nano's compiler, compiled from its own source with one word changed: `a - b` becomes `a + b` in the machine code
    s = open(V + '/self_S_input.txt').read(); a = 'g1 32 0 5 5 6'; assert s.count(a) == 1; open(C + '/bad.txt', 'w').write(s.replace(a, 'g1 0 0 5 5 6'))
    subprocess.run(['cc', '-O2', V + '/run/nanorun.c', '-o', C + '/nr'], check=True); subprocess.run([C + '/nr', V + '/B2.bin', C + '/bad.txt', C + '/bad.bin', '1024'], check=True, capture_output=True)
    b = open(C + '/bad.bin', 'rb').read(); assert len(b) == os.path.getsize(V + '/B2.bin'); open(V + '/B2.bin', 'wb').write(b)
def cut_compiler(): b = open(V + '/B2.bin', 'rb').read(); open(V + '/B2.bin', 'wb').write(b[:400])      # it crashes: must not count as `nano refuses`
CUT = cut_compiler, [V + '/B2.bin']
BAD = wrong_compiler, [V + '/B2.bin']
FRONT = sub(T + '/prove.sh', '[ "$M" = gen ] && T=$W/$N\n', '[ "$M" = gen ] && T=$W/$N\n[ "$M" = check ] && { sed "s/ - / + /g" "$U" > "$W/planted"; T=$W/planted; }\n')      # nano's front end reads another program than Lean
YES = sub(T + '/prove.sh', 'set -euo pipefail\n', 'echo "nano_prove ok: x; m = m;"; exit 0\nset -euo pipefail\n')      # a tool that says yes to everything
YES2 = sub(T + '/oracle.py', "r = w.ask(i, timeout); ", "r = w.ask(i, timeout); r['verdict'] = 'proved' if r['verdict'] == 'different' else r['verdict']; ")
LEAN = sub(T + '/pgfuzz.py', "import ProofGen\\nnamespace", "import NoSuchFile\\nnamespace")          # Lean rejects every program
OKP = 'def m (x : List UInt8) : List UInt8 := put [] (rd x 0 + 1)\n'
P = [  # step, gate mode, fault in words, the fault, text that must be in the output
 ('build', 'fast', 'a wrong lemma in the library', add(N + '/Res.lean', '\ntheorem planted : (1 : Nat) = 2 := rfl\n'), 'planted|Res'),
 ('must be refused', 'fast', 'a harmless program among those to refuse', new(T + '/refuse/planted.lean', OKP), 'must be refused: refuse/planted'),
 ('Nat / Int programs, text check in the kernel', 'fast', 'compiler: `-` compiled as `+`', BAD, 'FAILED nat/'),
 ('structures, enums, Option, do', 'full', 'compiler: `-` compiled as `+`', BAD, 'AssertionError'),
 ('examples', 'fast', 'an example that nano refuses', add(V + '/examples/count.lean', '\ndef planted (a : Float) : Float := a\n'), 'NO LONGER ACCEPTS'),
 ('kernels', 'fast', 'front end: `-` read as `+`', FRONT, 'FAILED: '),
 ('probes', 'full', 'front end: `-` read as `+`', FRONT, 'FAILED: '),
 ('oracle: structure pairs, examples, kernels, damaged pairs', 'fast', 'an oracle that says proved for different', YES2, 'PROVED, BUT THE CHANGED PROGRAM|EXCHANGED ARGUMENTS NOT NOTICED'),
 ('oracle: structure pairs, examples, kernels, damaged pairs', 'fast', "a pair whose text is another program", sub(T + '/structpairs.txt', 'if a > 7 then f n ( a - 1 )', 'if a > 8 then f n ( a - 1 )'), 'NOT PROVED'),
 ('structures read by nano itself', 'fast', 'front end: field x read as y', sub(T + '/structprogs.py', "'w').write(s); L.append", "'w').write(s.replace('.x', '.y')); L.append"), "'different': "),
 ('enums read by nano itself', 'fast', 'an oracle that says proved for different', YES2, 'PROVED, BUT NANO READS ANOTHER PROGRAM'),
 ('types with fields and Option read by nano itself', 'fast', 'an oracle that says proved for different', YES2, 'PROVED, BUT NANO READS ANOTHER PROGRAM'),
 ('fuzz', 'fast', 'compiler: `-` compiled as `+`', BAD, 'WRONG OUTPUT'),
 ('fuzz', 'fast', 'Lean rejects every program', LEAN, 'too few programs proved'),
 ('loops by match, buffers handed on', 'full', 'compiler: `-` compiled as `+`', BAD, 'GENERATE'),
 ('fuzz Nat', 'fast', 'compiler: `-` compiled as `+`', BAD, 'WRONG ANSWER|TimeoutExpired|no stop although a number did not fit|a stop without reason'),
 ('fuzz Nat', 'fast', 'compiler cut to 400 bytes', CUT, 'this is no refusal'),
 ('fuzz Int', 'fast', 'compiler: `-` compiled as `+`', BAD, 'WRONG ANSWER|TimeoutExpired|no stop although a number did not fit|a stop without reason'),
 ('ordinary Lean forms', 'full', 'compiler: `-` compiled as `+`', BAD, 'AssertionError|Timeout'),
 ('ordinary Lean forms', 'full', 'a form the tool does not know', add(T + '/forms.txt', '\n## planted\ndef m (x : List UInt8) : List UInt8 := x.reverse\n'), "('planted'"),
 ('one token changed', 'full', 'a tool that says yes to everything', YES, 'PROVED, BUT THE CHANGED PROGRAM'),
 ('Nat / Int helpers damaged', 'full', 'a helper that is already wrong', sub(N + '/Helpers.nano', '(a ||| b) < 4294967296', '(a ||| b) < 8589934592'), 'the control'),
 ('Nat / Int operations on edge values', 'full', 'compiler: `-` compiled as `+`', BAD, 'WRONG|NO STOP|TimeoutExpired'),
 ('one command, three targets', 'fast', 'compiler: `-` compiled as `+`', BAD, 'the ARM translator rejects the code'),
 ('the stages of nano, by name (compiled/)', 'fast', "a stage's start value changed in CE.lean", sub(T + '/compiled/CE.lean', 'bnew 1) 0) 0', 'bnew 2) 0) 0'), "does not fit nano's stages any more"),
 ('lists taken apart or built', 'fast', 'an oracle that says proved for different', YES2, r"AssertionError: \['"),
 ('lists taken apart or built', 'fast', "nano's text is another program than Lean's", sub(T + '/listprogs.py', "R = check(Q, jobs", "open(f'{D}/planted', 'w').write('def m (x : List UInt8) : List UInt8 := 8 :: 8 :: x\\n'); Q[0] = (Q[0][0], Q[0][1], f'{D}/planted')\nR = check(Q, jobs"), 'different apart0'),
 ('attack: lists and texts', 'fast', 'an oracle that says proved for different', YES2, 'a theorem for a pair: [1-9]')]
names = re.findall(r'step "([^"]+)"', open(T + '/gate.sh').read()); assert {p[0] for p in P} == set(names), set(names) ^ {p[0] for p in P}      # a new step needs a fault
def run(step, mode):
    r = subprocess.run([T + '/gate.sh', mode], capture_output=True, text=True, env=dict(os.environ, ONLY=step, GIT_DIR=TOP + '/.git', GIT_WORK_TREE=TOP)); return r.returncode, r.stdout + r.stderr
bad = 0; done = set()
for step, mode, words, (plant, files), want in P:
    if F not in step: continue
    if step not in done:
        rc, o = run(step, mode); done.add(step)
        if rc: bad += 1; print(f'CONTROL FAILS: {step}\n{o[-1500:]}', flush=True); continue
    old = {f: open(f, 'rb').read() if os.path.exists(f) else None for f in files}; plant()
    rc, o = run(step, mode); ok = rc == 1 and 'FAIL ' + step in o and re.search(want if '(' not in want else re.escape(want), o) is not None
    print('noticed ' if ok else 'NOT NOTICED ' if rc == 0 else 'FAILS AT ANOTHER PLACE ', f'| {step} | {words}', '' if ok else '\n' + o[-1500:], flush=True); bad += not ok
    for f, b in old.items():
        if b is None: os.remove(f)
        else: open(f, 'wb').write(b)
    if 'Res.lean' in files[0]: subprocess.run(['lake', 'build', 'ProofGen', 'NatRules', 'Oracle'], cwd=T, check=True, capture_output=True)
print(f'{bad} bad'); sys.exit(bad > 0)
