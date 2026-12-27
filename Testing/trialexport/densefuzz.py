#!/usr/bin/env python3
"""TRIAL: densefuzz.py FEAT_FUZZ.py DIR SEED N [JOBS]: the dense programs of Testing/nano/v2self/fuzz/feat_fuzz.py (many small literals: each may be a Nat or
a UInt64 in Lean) through oracle.py: PROVED equal to Lean's `m`, not compared on some inputs. Results: DIR/SEED.jsonl, programs: DIR/SEED/. Two stages:
  p  the N programs as generated
  t  telltales, for the case we fear: Lean and nano both accept and mean different values. For up to 2 lets of every program that nano accepts, the rest of `f` after the let is
     replaced by an expression that gives 1 if the let's variable is a Nat in Lean and 2 if it is a UInt64 (Nat: `k - 1 - k` is 0). If nano takes a Nat for a UInt64 and
     accepts, the verdict is `different`.
Exit 1 on `different` or `tool_bug`; `wrong_accept` is counted."""
import collections, importlib.util, json, os, random, re, sys
FF, D, SEED, N = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); JOBS = int(sys.argv[5]) if len(sys.argv) > 5 else 4
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oracle import check
os.makedirs(f'{D}/{SEED}', exist_ok=True); open(f'{D}/B2.bin', 'a').close()
sys.argv = [FF, D, str(SEED), str(N), 'dense']; os.environ['NANORUN'] = 'unused'                 # its import reads these; its compiler and runner are not used
sp = importlib.util.spec_from_file_location('feat_fuzz', FF); ff = importlib.util.module_from_spec(sp); sp.loader.exec_module(ff)
TELL = ['if {0} - 1 - {0} < 1 then 1 else 2', 'match {0} - 1 - {0} with | 0 => 1 | _ => 2', 'if 0 - 1 < {0} - {0} + 1 then 1 else 2', 'if ({0} - {0}) - 1 == 0 then 1 else 2',
        'if (let z := {0}; z - 1 - z) < 1 then 1 else 2']
def tells(rng, src):
    i = src.index('def f '); i = src.index(':=', i) + 2; j = src.index('\ndef w ', i); body = src[i:j]; d = 0; out = []   # the lets at the start of f's body, outside ( )
    for m in re.finditer(r'[()]|(?<!\w)(?:let|have) (k\d+|a|b|\((k\d+(?:, k\d+)+)\))(?: : [^:]*?)? := ', body):
        if m[0] == '(': d += 1
        elif m[0] == ')': d -= 1
        elif d == 0:
            e, k = m.end(), 0
            while e < len(body) and not (k == 0 and (body[e] == ';' or body.startswith('\n', e))): k += (body[e] == '(') - (body[e] == ')'); e += 1
            vs = m[2].split(', ') if m[2] else [m[1]]; v = rng.choice(vs); v = v if m[2] or not body[m.end():e].startswith('(') or rng.random() < .5 else v + '.1'
            out.append(src[:i] + body[:e] + ';\n  ' + rng.choice(TELL).format(v) + src[j:])
    return rng.sample(out, min(2, len(out)))
def stage(name, srcs, log):
    items = []
    for k, s in enumerate(srcs):
        f = f'{D}/{SEED}/{name}{k}'; open(f + '.nano', 'w').write(s); open(f + '.lean', 'w').write('import Nano.Main.Prelude\n' + s); items.append((f'{name}{k}', f + '.lean', f + '.nano'))
    r = check(items, JOBS, 30); [log.write(json.dumps(x) + '\n') for x in r]; log.flush()
    print(SEED, name, dict(collections.Counter(x['verdict'] for x in r)), flush=True); return r
rng = random.Random(f'{SEED}/dense'); ps = [ff.program(rng, 'dense')[0] for _ in range(N)]
with open(f'{D}/{SEED}.jsonl', 'w') as log:
    a = stage('p', ps, log); ts = [t for p, x in zip(ps, a) if x['verdict'] not in ('nano_rejects', 'lean_rejects') for t in tells(rng, p)]
    b = stage('t', ts, log)
bad = [x for x in a + b if x['verdict'] in ('different', 'tool_bug')]
for x in bad[:20]: print(x)
sys.exit(1 if bad else 0)
