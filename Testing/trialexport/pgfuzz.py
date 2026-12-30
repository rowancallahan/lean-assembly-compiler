#!/usr/bin/env python3
"""TRIAL: fuzz of the proof tool (generate mode). usage: pgfuzz.py WORKDIR SEED N [JOBS]
Random programs with structures, enums, sums with fields, Option, products, do in Option / Id, Bool, UInt8/16/32/64, Int64, a fuel loop, literal-only
operands. Per program: Lean must accept it (else it is not counted); then either the tool gives the theorem, B2 accepts the text and the RISC-V code on
nanorun equals Lean's `m` on 12 inputs, or there is a clear error (`nano_prove: ..`, or B2 rejecting the text). Anything else, and above all a
theorem with another output, a crash of Lean or a missing answer, is a BUG: printed, exit 1. So is a run with less than 3/4 proved and equal, or more than 1 in 100 timeouts. The front-end check is not run in the kernel here (NANO_TEXT=skip)."""
import collections, os, random, re, subprocess, sys, time
from multiprocessing import Pool
import why as nocode
T = os.path.dirname(os.path.abspath(__file__)); V = T + '/../nano/v2self'
WORDS = ['UInt64', 'UInt32', 'UInt16', 'UInt8', 'Int64']; BITS = dict(UInt64=64, UInt32=32, UInt16=16, UInt8=8, Int64=64)
class G:
    def __init__(s, r): s.r = r; s.decl = []; s.kinds = {}; s.enums = []; s.structs = []; s.sums = []; s.fns = []; s.n = 0; s.defs = []; s.feat = set()
    def fresh(s, p='v'): s.n += 1; return f'{p}{s.n}'
    def ty(s, d=2):
        r = s.r; c = ['w'] * 5 + ['b']
        if s.enums: c += ['e'] * 2
        if s.structs: c += ['s'] * 3
        if s.sums: c += ['u'] * 2
        if d > 0: c += ['o'] * 2 + ['p']
        k = r.choice(c)
        if k == 'w': return r.choice(WORDS)
        if k == 'b': return 'Bool'
        if k == 'e': return r.choice(s.enums)[0]
        if k == 's': return r.choice(s.structs)[0]
        if k == 'u': return r.choice(s.sums)[0]
        if k == 'o': return ('O', s.ty(d - 1))
        return ('P', s.ty(d - 1), s.ty(d - 1))
    def sh(s, t): return t if isinstance(t, str) else f'Option {s.at(t[1])}' if t[0] == 'O' else f'{s.at(t[1])} × {s.at(t[2])}'
    def at(s, t): return t if isinstance(t, str) else f'({s.sh(t)})'
    def lit(s, t):
        r = s.r; b = BITS[t]; k = r.choice([0, 1, 2, 3, 5, 7, 10, 100, 2**(b-1) - 1, 2**(b-1), 2**b - 1, r.randrange(2**b)])
        if t == 'Int64': k = min(k, 2**63 - 1)
        return f'({k} : {t})' if r.random() < .5 else str(k)
    def cond(s, env, d):
        r = s.r; k = r.randrange(9)
        if k == 0 and d > 0: return f'({s.cond(env, d-1)}) {r.choice(["&&", "||", "∧", "∨"])} ({s.cond(env, d-1)})'
        if k == 1 and d > 0: return f'{r.choice(["!", "¬ "])}({s.cond(env, d-1)})'
        if k == 2: return s.ex('Bool', env, 0)
        if k == 3 and s.enums:
            t = r.choice(s.enums)[0]; s.feat.add('enumEq'); return f'({s.ex(t, env, d-1)} : {t}) {r.choice(["==", "!=", "=", "≠"])} {s.par(s.ex(t, env, d-1))}'
        t = r.choice(WORDS); return f'({s.ex(t, env, d-1)} : {t}) {r.choice(["==", "!=", "<", "≤", ">", ">=", "=", "≠"])} {s.ex(t, env, d-1)}'
    def pat_match(s, t, env, d, body):  # match on a variable or expression of data type t
        r = s.r; e = s.ex(t, env, min(d, 1)); s.feat.add('match')
        if isinstance(t, str) and t in s.kinds:
            k, cs = s.kinds[t]; arms = []
            cs = list(cs); wild = len(cs) > 1 and r.random() < .35
            keep = r.sample(cs, r.randrange(1, len(cs))) if wild else cs
            for c, fs in keep:
                vs = [s.fresh() if r.random() < .8 else '_' for _ in fs]
                p = (f'⟨{", ".join(vs)}⟩' if k == 's' else f'.{c}' + ''.join(' ' + v for v in vs))
                arms.append(f'| {p} => {body(env + [(v, f) for v, f in zip(vs, fs) if v != "_"])}')
            if wild: arms.append(f'| _ => {body(env)}')
            return f'(match ({e} : {t}) with ' + ' '.join(arms) + ')'
        if t == 'Bool': return f'(match ({e} : Bool) with | true => {body(env)} | false => {body(env)})'
        if t[0] == 'O':
            v = s.fresh()
            if r.random() < .3: s.feat.add('ifLet'); return f'(if let some {v} := ({e} : {s.sh(t)}) then {body(env + [(v, t[1])])} else {body(env)})'
            return f'(match ({e} : {s.sh(t)}) with | none => {body(env)} | some {v} => {body(env + [(v, t[1])])})'
        a, b = s.fresh(), s.fresh(); e2 = env + [(a, t[1]), (b, t[2])]
        return r.choice([lambda: f'(let ({a}, {b}) := ({e} : {s.sh(t)}); {body(e2)})', lambda: f'(match ({e} : {s.sh(t)}) with | ({a}, {b}) => {body(e2)})'])()
    def data(s, d=1):
        while True:
            t = s.ty(d)
            if t not in WORDS: return t
    def ex(s, t, env, d):
        r = s.r; vs = [v for v, u in env if u == t]
        fl = [(f'{v}.{f}', u2) for v, u in env if isinstance(u, str) and s.kinds.get(u, ('',))[0] == 's' for f, u2 in s.fields[u] if u2 == t] if s.structs else []
        fl += [(f'{v}.{i}', u[i]) for v, u in env if not isinstance(u, str) and u[0] == 'P' for i in (1, 2) if u[i] == t]
        at = vs * 3 + [f for f, _ in fl] * 2
        if at and (d <= 0 or r.random() < .3): return r.choice(at)
        if d > 0:
            k = r.randrange(11)
            if k == 0: return f'(if {s.cond(env, d-1)} then {s.ex(t, env, d-1)} else {s.ex(t, env, d-1)})'
            if k == 1: u = s.ty(1); v = s.fresh(); return f'(let {v} : {s.sh(u)} := {s.ex(u, env, d-1)}; {s.ex(t, env + [(v, u)], d-1)})'
            if k in (2, 3): return s.pat_match(s.data(), env, d, lambda e: s.ex(t, e, d - 1))
            if k == 4:
                fs = [f for f in s.fns if f[2] == t]
                if fs: f = r.choice(fs); return f'({f[0]} ' + ' '.join(f'({s.ex(u, env, d-1)})' for u in f[1]) + ')'
            if k == 5 and t in WORDS and t != 'Int64':
                w = r.choice(['0'] + [str(r.randrange(1, 9))]); return f'(match ({s.ex(t, env, d-1)} : {t}) with | {w} => {s.ex(t, env, d-1)} | _ => {s.ex(t, env, d-1)})'
            if k == 6: s.feat.add('getD'); return f'(({s.ex(("O", t), env, d-1)} : Option {s.at(t)}).getD {s.par(s.ex(t, env, d-1))})'
            if k == 7: s.feat.add('Id'); return s.idrun(t, env, d)
        if t in WORDS: return s.word(t, env, d)
        if t == 'Bool':
            return r.choice(['true', 'false']) if d <= 0 else f'(decide ({s.cond(env, d-1)}))'
        if isinstance(t, str):
            k, cs = s.kinds[t]; c, fs = r.choice(cs); as_ = [s.ex(f, env, d-1) for f in fs]
            if k == 's':
                sv = [v for v, u in env if u == t]
                if sv and r.random() < .5:
                    s.feat.add('update'); i = r.randrange(len(fs)); return f'{{ {r.choice(sv)} with {s.fields[t][i][0]} := {as_[i]} }}'
                return r.choice([f'({t}.mk ' + ' '.join(map(s.par, as_)) + ')', '{ ' + ', '.join(f'{f} := {a}' for (f, _), a in zip(s.fields[t], as_)) + f' : {t} }}'])
            return f'({t}.{c}' + ''.join(' ' + s.par(a) for a in as_) + ')'
        if t[0] == 'O':
            if d > 0 and r.random() < .5: s.feat.add('doOpt'); return s.doopt(t, env, d)
            return r.choice(['none', f'(some {s.par(s.ex(t[1], env, d-1))})', f'(some {s.par(s.ex(t[1], env, d-1))})'])
        return f'({s.ex(t[1], env, d-1)}, {s.ex(t[2], env, d-1)})'
    def par(s, e): return e if re.fullmatch(r'[\w.]+', e) else f'({e})'
    # a `do` block is a def of its own (several lines), applied to the variables in scope
    def block(s, env, sh, head, ls):
        n = s.fresh('d'); vs = dict(env); vs = list(vs.items())
        s.defs.append(f'def {n} ' + ' '.join(f'({v} : {s.sh(u)})' for v, u in vs) + f' : {sh} := {head}do\n' + '\n'.join('  ' + l for l in ls)); return f'({n} ' + ' '.join(v for v, _ in vs) + ')'
    def doopt(s, t, env, d):
        r = s.r; ls = []; env0 = list(env); env = list(env)
        for _ in range(r.randrange(1, 4)):
            u = s.ty(0); v = s.fresh(); k = r.randrange(4)
            if k == 0: ls.append(f'if {s.cond(env, 0)} then none')
            elif k == 1: ls.append(f'let {v} : {s.sh(u)} := {s.ex(u, env, d-1)}'); env.append((v, u))
            else: ls.append(f'let {v} ← ({s.ex(("O", u), env, d-1)} : Option {s.at(u)})'); env.append((v, u))
        return s.block(env0, s.sh(t), '', ls + [f'return {s.ex(t[1], env, d-1)}'])
    def idrun(s, t, env, d):
        r = s.r; v = s.fresh('x'); u = r.choice(WORDS); e2 = env + [(v, u)]; ls = [f'let mut {v} : {u} := {s.ex(u, env, d-1)}']
        for _ in range(r.randrange(1, 4)):
            if r.random() < .3:   # a loop: the index as a word, sometimes `break` or an early return
                s.feat.add('for'); i = s.fresh('i'); w = s.fresh('w'); e3 = e2 + [(w, 'UInt64')]
                ls += [f'for {i} in [{r.choice(["0", "0", "1"])}:{r.randrange(1, 7)}] do', f'  let {w} : UInt64 := {i}.toUInt64']
                k = r.randrange(4)
                if k == 0: ls.append(f'  if {s.cond(e3, 0)} then break')
                if k == 1: ls.append(f'  if {s.cond(e3, 0)} then return {s.ex(t, e3, 0)}')
                if k == 2: ls.append(f'  if {s.cond(e3, 0)} then continue')
                ls.append(f'  {v} := {s.ex(u, e3, d-1)}'); continue
            a = f'{v} := {s.ex(u, e2, d-1)}'; ls += r.choice([[a], [f'if {s.cond(e2, 0)} then {a}'], [f'if {s.cond(e2, 0)} then', '  ' + a, 'else', f'  {v} := {s.ex(u, e2, 0)}'], [f'if {s.cond(e2, 0)} then return {s.ex(t, e2, 0)}']])
        return s.block(env, s.sh(t), 'Id.run ', ls + [f'return {s.ex(t, e2, d-1)}'])
    def word(s, t, env, d):
        r = s.r
        if d <= 0 or r.random() < .15: return s.lit(t)
        k = r.randrange(8); a = lambda: s.ex(t, env, d - 1)
        if k == 0: # conversion
            if t == 'Int64': return f'(({s.ex("UInt64", env, d-1)} : UInt64).toInt64)'
            u = r.choice([w for w in WORDS if w != t and (w != 'Int64' or t == 'UInt64')]); return f'(({s.ex(u, env, d-1)} : {u}).to{t})'
        ops = ['+', '-', '*', '&&&', '|||', '^^^'] + (['/', '%'] if t == 'Int64' else ['/', '%', '<<<', '>>>'])
        if k == 1:
            o = r.choice(ops); l = s.lit(t); return f'(({l} : {t}) {o} {s.lit(t)})' if o in ('<<<', '>>>') else f'({l} {o} {s.lit(t)})'
        if k == 2 and t == 'Int64': return r.choice([f'(-{s.par(a())})', f'(({a()} : Int64).abs)'])
        return f'({a()} {r.choice(ops)} {a()})'
    # a value folded to a word
    def fold(s, t):
        r = s.r
        if t in WORDS: return (lambda e: e) if t == 'UInt64' else (lambda e: f'({e} : {t}).toUInt64')
        if t == 'Bool': return lambda e: f'(if {e} then 1 else 2)'
        if isinstance(t, str): return lambda e: f'(h{t} {s.par(e)})'
        a = s.fresh(); b = s.fresh()
        if t[0] == 'O': return lambda e: f'(match ({e} : {s.sh(t)}) with | none => 77 | some {a} => {s.fold(t[1])(a)} * 3 + 1)'
        return lambda e: f'(match ({e} : {s.sh(t)}) with | ({a}, {b}) => {s.fold(t[1])(a)} * 31 + {s.fold(t[2])(b)})'
    fields = None
    def types(s):
        r = s.r; s.fields = {}; o = []
        def hash_(t, cs, k):
            arms = []
            for i, (c, fs) in enumerate(cs):
                vs = [f'a{j}' for j in range(len(fs))]; e = str(i + 3)
                for v, f in zip(vs, fs): e = f'({e} * 131 + {s.fold(f)(v)})'
                arms.append(f'  | {"⟨" + ", ".join(vs) + "⟩" if k == "s" else "." + c + "".join(" " + v for v in vs)} => {e}')
            o.append(f'def h{t} (v : {t}) : UInt64 := match v with\n' + '\n'.join(arms))
        for i in range(r.randrange(1, 5)):
            k = r.choice('essu')
            if k == 'e':
                t = f'E{i}'; cs = [(f'c{j}', []) for j in range(r.randrange(1, 6))]; o.append(f'inductive {t} where ' + ' '.join('| ' + c for c, _ in cs) + '\n  deriving DecidableEq'); s.enums.append((t,))
            elif k == 's':
                t = f'S{i}'; fs = [(f'f{j}', s.ty(1)) for j in range(r.randrange(1, 5))]; cs = [('mk', [u for _, u in fs])]; s.fields[t] = fs
                o.append(f'structure {t} where\n' + '\n'.join(f'  {f} : {s.sh(u)}' for f, u in fs)); 
            else:
                t = f'U{i}'; cs = [(f'k{j}', [s.ty(1) for _ in range(r.randrange(0, 3))]) for j in range(r.randrange(2, 4))]
                o.append(f'inductive {t} where\n' + '\n'.join(f'  | {c}' + ''.join(f' (a{j} : {s.sh(u)})' for j, u in enumerate(fs)) for c, fs in cs))
            if k == 's': s.structs.append((t,))
            if k == 'u': s.sums.append((t,))
            s.kinds[t] = (k, cs); hash_(t, cs, k); s.feat.add({'e': 'enum', 's': 'struct', 'u': 'sum'}[k])
        return o
    def program(s):
        r = s.r; o = s.types()
        for i in range(r.randrange(1, 4)):
            ps = [s.ty() for _ in range(r.randrange(1, 4))]; t = s.ty(); vs = [f'p{j}' for j in range(len(ps))]
            b = s.ex(t, list(zip(vs, ps)), r.randrange(1, 4)); o += s.defs; s.defs = []
            o.append(f'def g{i} ' + ' '.join(f'({v} : {s.sh(u)})' for v, u in zip(vs, ps)) + f' : {s.sh(t)} := {b}'); s.fns.append((f'g{i}', ps, t))
        t = s.ty(); s.feat.add('loop'); env = [('i', 'UInt64'), ('st', t), ('b', 'UInt64')]
        b = s.ex(t, env, 2); o += s.defs; s.defs = []
        if len(b) % 3: o.append(f'def lp : Nat → List UInt8 → UInt64 → {s.at(t)} → {s.at(t)}\n  | 0, _, _, st => st\n  | n + 1, x, i, st => let b := rd x i; lp n x (i + 1) ({b})')
        else: s.feat.add('match n'); o.append(f'def lp (n : Nat) (x : List UInt8) (i : UInt64) (st : {s.sh(t)}) : {s.sh(t)} := match n with\n  | 0 => st\n  | n + 1 => let b := rd x i; lp n x (i + 1) ({b})')
        env = [('a', 'UInt64'), ('b', 'UInt64'), ('c', 'UInt64')]; outs = []
        ls = ['  let a := rd x 0', '  let b := rd x 1 * 72057594037927936 + rd x 2', '  let c := len x', f'  let z := lp (len\' x) x 0 ({s.ex(t, env, 1)})']; env.append(('z', t)); outs.append(('z', t))
        for i, (f, ps, u) in enumerate(s.fns): ls.append(f'  let r{i} := {f} ' + ' '.join(f'({s.ex(p, env, 1)})' for p in ps)); env.append((f'r{i}', u)); outs.append((f'r{i}', u))
        e = '[]'
        for v, u in outs: w = s.fresh('w'); ls.append(f'  let {w} : UInt64 := {s.fold(u)(v)}'); e = f'put (put (put ({e}) {w}) ({w} >>> 8)) ({w} >>> 40)'
        for k in range(6):      # arithmetic on the input that always reaches the output, so that one wrong operator is noticed in few programs
            a, b = r.sample(range(5), 2); op = r.choice(['+', '-', '*', '/', '%', '&&&', '|||', '^^^', '<<<', '>>>'])
            ls.append(f'  let q{k} : UInt64 := (rd x {a}) {op} ((rd x {b}) {r.choice(["+", "-", "*", "^^^"])} {r.randrange(1, 300)})'); e = f'put (put ({e}) q{k}) (q{k} >>> 9)'
        return '\n\n'.join(o + s.defs) + '\n\ndef m (x : List UInt8) : List UInt8 :=\n' + '\n'.join(ls) + '\n  ' + e + '\n'
def one(a):
    W, seed = a; r = random.Random(seed); g = G(r); t = g.program(); d = f'{W}/f{seed}'; os.makedirs(d, exist_ok=True)
    ins = [[], [0], [255] * 7] + [[r.randrange(256) for _ in range(r.randrange(1, 12))] for _ in range(9)]
    open(f'{d}/P.lean', 'w').write(f'import ProofGen\nnamespace NanoUser\n{t}\nend NanoUser\nnamespace NanoUser\n#print "LEAN-OK"\nnano_prove gen "{d}/N"\nend NanoUser\n' + ''.join(f'#eval IO.println s!"OUT {{NanoUser.m {i}}}"\n' for i in ins))
    try: p = subprocess.run(['lean', '--tstack=400000', '-DElab.async=false', '-DmaxRecDepth=100000', f'{d}/P.lean'], capture_output=True, text=True, timeout=120, env=dict(os.environ, NANO_TEXT='skip'))
    except subprocess.TimeoutExpired: return seed, 'timeout', '', g.feat
    o = p.stdout + p.stderr
    if 'PANIC' in o or 'out of bounds' in o: return seed, "BUG panic", "", g.feat
    first = o[:o.find('LEAN-OK')] if 'LEAN-OK' in o else o
    if p.returncode not in (0, 1): return seed, f'BUG lean crashed, exit code {p.returncode}', o[-300:], g.feat
    if 'LEAN-OK' not in o and not re.search(r'P\.lean:\d+:\d+: error', o): return seed, 'BUG no answer from Lean', o[-300:], g.feat
    if 'error' in first: return seed, 'lean rejects', re.sub(r'\s+', ' ', first[first.find('error'):])[:160], g.feat
    if 'nano_prove ok' not in o:
        m = re.search(r'error: nano_prove: (.*)', o, re.S)
        return (seed, 'refused' if m and 'kernel refuses' not in o else 'BUG tool', re.sub(r'\s+', ' ', m[1] if m else o)[:300], g.feat)
    if '; MODE nat' in o: return seed, 'BUG Nat mode without Nat', '', g.feat      # these programs must keep the stronger theorem
    if 'NOTE: the text has generated names' in o: g.feat.add('GENERATED NAMES')
    want = [eval(x) for x in re.findall(r'^OUT (\[[^\]]*\])', o, re.M)]
    if len(want) != len(ins): return seed, 'BUG eval', o[-500:], g.feat
    subprocess.run([W + '/nanorun', V + '/B2.bin', f'{d}/N.nano', f'{d}/N.bin', '1024'], capture_output=True)
    if not os.path.exists(f'{d}/N.bin') or os.path.getsize(f'{d}/N.bin') == 0: return seed, 'B2 rejects', nocode.why(f'{d}/N.nano', W + '/nanorun', W), g.feat
    for i, w in zip(ins, want):
        open(f'{d}/in', 'wb').write(bytes(i))
        if os.path.exists(f'{d}/out'): os.remove(f'{d}/out')
        q = subprocess.run([W + '/nanorun', f'{d}/N.bin', f'{d}/in', f'{d}/out', '16'], capture_output=True, text=True, timeout=60)
        got = list(open(f'{d}/out', 'rb').read()) if os.path.exists(f'{d}/out') else q.stderr[-200:]
        if got != w: return seed, 'BUG WRONG OUTPUT WITH A PROOF', f'{i} code {got} lean {w}', g.feat
    subprocess.run(['rm', '-rf', d]); return seed, 'proved and equal', '', g.feat
if __name__ == '__main__':
    W = os.path.abspath(sys.argv[1]); s0, n = int(sys.argv[2]), int(sys.argv[3]); J = int(sys.argv[4]) if len(sys.argv) > 4 else 3; os.makedirs(W, exist_ok=True)
    subprocess.run(['cc', '-O2', V + '/run/nanorun.c', '-o', W + '/nanorun'], check=True); t0 = time.time()
    root = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True, check=True).stdout.strip(); os.environ['LEAN_PATH'] = os.environ.get('PGLIB', f'{T}/.lake/build/lib/lean') + f':{root}/lib/lean'   # PGLIB: a frozen copy of the build
    c = collections.Counter(); why = collections.Counter(); fe = collections.Counter(); bug = 0
    with Pool(J) as p:
        for seed, k, w, f in p.imap_unordered(one, [(W, s0 * 1000000 + i) for i in range(n)]):
            c[k] += 1
            if k == 'proved and equal': fe.update(f)
            if k.startswith('BUG'): bug += 1; print(seed, k, w, flush=True)
            elif 'the generated text' in w: bug += 1; print(seed, 'THE TOOL WROTE A TEXT NANO REFUSES', w, flush=True)
            elif w: why[k + ': ' + re.sub(r'`[^`]*`|\d+|:.*', '', w)[:70]] += 1; 
            if k == 'timeout': print(seed, k, flush=True)
            open(W + '/log.txt', 'a').write(f'{seed}\t{k}\t{w}\n')
    print(dict(c), f'{time.time() - t0:.0f} s'); print('features in proved programs:', dict(fe))
    for x, y in why.most_common(25): print(y, x)
    assert sum(c.values()) == n and c['proved and equal'] * 4 >= 3 * n and c['timeout'] * 100 <= n, ('too few programs proved, or too many timeouts', dict(c))
    sys.exit(bug > 0)
