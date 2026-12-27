#!/usr/bin/env python3
"""TRIAL: densefuzz.py FEAT_FUZZ.py DIR SEED N [JOBS]: the dense programs of Testing/nano/v2self/fuzz/feat_fuzz.py (many small literals: each may be a Nat or
a UInt64 in Lean) through oracle.py: PROVED equal to Lean's `m`, not compared on some inputs. Results: DIR/SEED.jsonl, programs: DIR/SEED/.
Every text also goes to the real compiler (B2.bin on the C interpreter nanorun). If it makes code for a text the reference front end (ExprSpec.emitXs) rejects, or the other way round,
the field `compiler` says so: a finding of its own class. No theorem speaks of a program that only the compiler accepts. Stages:
  p  the N programs as generated
  t  telltales, for the case we fear: Lean and nano both accept and mean different values. For up to 2 lets of every program that nano accepts, the rest of `f` after the let is
     replaced by an expression that gives 1 if the let's variable is a Nat in Lean and 2 if it is a UInt64 (Nat: `k - 1 - k` is 0). If nano takes a Nat for a UInt64 and
     accepts, the verdict is `different`.
  n  the neighbours of every wrong accept, 150 each: a let at any depth, some variables of its value replaced by numbers (Lean gave an error because it wanted a Nat
     there: with numbers there Lean may accept), then a telltale in place of the rest of its scope
Exit 1 on `different`, `tool_bug` or a disagreement of the two front ends; `wrong_accept` is counted."""
import collections, importlib.util, json, os, random, re, subprocess, sys
from multiprocessing.pool import ThreadPool
FF, D, SEED, N = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); JOBS = int(sys.argv[5]) if len(sys.argv) > 5 else 4
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oracle import check
os.makedirs(f'{D}/{SEED}', exist_ok=True); open(f'{D}/B2.bin', 'a').close()
sys.argv = [FF, D, str(SEED), str(N), 'dense']; os.environ['NANORUN'] = 'unused'; os.environ.setdefault('PRELUDE', os.path.dirname(os.path.abspath(__file__)) + '/../../Nano/Main/Prelude.lean')                 # its import reads these; its compiler and runner are not used
sp = importlib.util.spec_from_file_location('feat_fuzz', FF); ff = importlib.util.module_from_spec(sp); sp.loader.exec_module(ff)
TELL = ['if {0} - 1 - {0} < 1 then 1 else 2', 'match {0} - 1 - {0} with | 0 => 1 | _ => 2', 'if 0 - 1 < {0} - {0} + 1 then 1 else 2', 'if ({0} - {0}) - 1 == 0 then 1 else 2',
        'let z := {0}; let y := z - 1 - z; if y == 0 then 1 else 2']
LET = re.compile(r'(?<!\w)(?:let|have) (k\d+|a|b|\((k\d+(?:, k\d+)+)\))(?: : [^:]*?)? := ')
def end(b, e, stop):   # from e, the first character of `stop` or closing bracket outside brackets
    k = 0
    while e < len(b) and not (k == 0 and b[e] in stop + ')'): k += (b[e] == '(') - (b[e] == ')'); e += 1
    return e
def lets(src):         # every let of f's body: its variables, start and end of its value, end of its scope, depth
    i = src.index('def f '); i = src.index(':=', i) + 2; j = src.index('\ndef w ', i); b = src[:j]
    return [((m[2].split(', ') if m[2] else [m[1]]), m.end(), end(b, m.end(), ';\n'), end(b, m.end(), ''), b.count('(', i, m.start()) - b.count(')', i, m.start())) for m in LET.finditer(b, i)]
def tell(rng, src, l, lits=False):
    vs, a, e, z, _ = l; v = rng.choice(vs); val = src[a:e]
    if len(vs) == 1 and val.startswith('(') and rng.random() < .5: v += '.1'
    if lits: val = re.sub(r'(?<![\w.])(?:a|b|k\d+|q\d+)(?![\w.])(?! :=)(?! =>)', lambda m: rng.choice(['0', '1', '3', '64']) if rng.random() < .6 else m[0], val)
    return src[:a] + val + ';\n  ' + rng.choice(TELL).format(v) + src[z:]
def tells(rng, src): ls = [l for l in lets(src) if l[4] == 0]; return [tell(rng, src, l) for l in rng.sample(ls, min(2, len(ls)))]
def near(rng, src): ls = lets(src); return list(dict.fromkeys(tell(rng, src, rng.choice(ls), rng.random() < .8) for _ in range(150))) if ls else []
V = os.path.dirname(os.path.abspath(__file__)) + '/../nano/v2self'
subprocess.run(['cc', '-O2', V + '/run/nanorun.c', '-o', D + '/nanorun'], check=True)
def compiles(f):
    if os.path.exists(f + '.bin'): os.remove(f + '.bin')
    r = subprocess.run([D + '/nanorun', V + '/B2.bin', f + '.nano', f + '.bin', '1024'], capture_output=True, text=True); st = re.search(r'a0 = (-?\d+)', r.stderr); assert st and int(st[1]) >= 0, (f, r.stderr)
    ok = os.path.exists(f + '.bin') and os.path.getsize(f + '.bin') > 0
    if ok: os.remove(f + '.bin')
    return ok
ACC = {'proved': True, 'different': True, 'refused': True, 'wrong_accept': True, 'no_term': False, 'lean_rejects': False, 'nano_rejects': False}    # does the reference accept? (not known for the others)
def stage(name, srcs, log):
    items = []
    for k, s in enumerate(srcs):
        f = f'{D}/{SEED}/{name}{k}'; open(f + '.nano', 'w').write(s); open(f + '.lean', 'w').write('import Nano.Main.Prelude\n' + s); items.append((f'{name}{k}', f + '.lean', f + '.nano'))
    r = check(items, JOBS, 30)
    with ThreadPool(JOBS) as p: cs = p.map(compiles, [f'{D}/{SEED}/{x["id"]}' for x in r])
    for x, c in zip(r, cs):
        if x['verdict'] in ACC and c != (ACC[x['verdict']] and '(only the compiler accepts)' not in x['detail']): x['compiler'] = 'only the compiler accepts' if c else 'the compiler makes no code'
    [log.write(json.dumps(x) + '\n') for x in r]; log.flush()
    print(SEED, name, dict(collections.Counter(x['verdict'] for x in r)), 'FRONT ENDS DISAGREE:', dict(collections.Counter(x['compiler'] for x in r if 'compiler' in x)), flush=True); return r
rng = random.Random(f'{SEED}/dense'); ps = [ff.program(rng, 'dense')[0] for _ in range(N)]
with open(f'{D}/{SEED}.jsonl', 'w') as log:
    a = stage('p', ps, log); ts = [t for p, x in zip(ps, a) if x['verdict'] not in ('nano_rejects', 'lean_rejects') for t in tells(rng, p)]
    b = stage('t', ts, log); b += stage('n', [t for p, x in zip(ps + ts, a + b) if x['verdict'] == 'wrong_accept' for t in near(rng, p)], log)
bad = [x for x in a + b if x['verdict'] in ('different', 'tool_bug') or 'compiler' in x]
for x in bad[:20]: print(x)
sys.exit(1 if bad else 0)
