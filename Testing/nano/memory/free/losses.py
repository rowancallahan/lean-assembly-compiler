#!/usr/bin/env python3
"""losses.py WORKDIR OUTDIR [COMPILER]: ordinary programs with a word beside a list that is owned (after build.py WORKDIR).  The rule `wOk` of OwnSpec (a word is no
owned list) must not cost one of them: each is accepted with its frees (`strict`; COMPILER: another one to ask).  The programs go to OUTDIR, for compare.py."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W, D = map(os.path.abspath, sys.argv[1:3]); C = sys.argv[3] if len(sys.argv) > 3 else W + '/strict'; os.makedirs(D, exist_ok=True); assert not os.listdir(D), 'OUTDIR is not empty'
MK = 'def mk (a : UInt64) : Buf := bpush (bpush bnew a) (a + 1)\n'; M = 'def m (x : List UInt8) : List UInt8 :=\n  let a := rd x 0; let c := mk (a + 5);\n  '
# type of the word: its forms (a word, c a list that is only read), what a def does with it, the next one in a loop
T = {'UInt64': (['7', 'a', '(bsize c)', '(bget c 0)', '(a + bsize c)', '(if a < 3 then 1 else bsize c)'], 'w', 'w + 1'),
     'Bool': (['true', '(a < 3)', '(a == 1)', '(bsize c < a)'], '(if w then 1 else 0)', 'w')}
L = {'new': ('', 'mk 9'), 'named': ('let b := mk 9; ', 'b'), 'empty': ('', 'bnew'), 'written': ('let b := mk 9; ', 'bset b 0 4')}
P = {}
def add(n, s): assert n not in P, n; P[n] = MK + s + '\n'
for t, (ws, val, nxt) in T.items():
    for wi, w in enumerate(ws):
        for ln, (pre, l) in L.items():
            for o in 'wl', 'lw', 'wlw', 'lwl':
                k = f'{t}{wi}_{ln}_{o}'; ps = ' '.join(f'({"w" if ch == "w" else "l"}{"" if i == o.index(ch) else 2} : {t if ch == "w" else "Buf"})' for i, ch in enumerate(o))
                args = ' '.join((f'{w}' if ch == 'w' else f'({l})') if i == o.index(ch) else (w if ch == 'w' else '(mk 2)') for i, ch in enumerate(o)); st = [t if ch == 'w' else 'Buf' for ch in o]
                vs = [('w' if ch == 'w' else 'l') + ('' if i == o.index(ch) else '2') for i, ch in enumerate(o)]; ns = [('(' + nxt.replace('w', x) + ')') if x[0] == 'w' else x for x in vs]
                add('read_' + k, f'def f {ps} : UInt64 := {val} + bsize l\n{M}{pre}put [] (f {args} + bsize c)')
                add('kept_' + k, f'def f {ps} : Buf := bpush l {val}\n{M}{pre}let d := f {args}; put [] (bget d 0 + bsize d + bsize c)')
                sig = ' → '.join(['Nat', *st]); pat = ', '.join(vs)
                add('loop_' + k, f'def f : Nat → {" → ".join(st)} → UInt64\n  | 0, {pat} => bsize l + {val}\n  | n + 1, {pat} => f n {" ".join("(bpush l " + val + ")" if x == "l" else y for x, y in zip(vs, ns))}\n{M}{pre}put [] (f 5 {args} + bsize c)')
                add('fresh_' + k, f'def f : Nat → {" → ".join(st)} → UInt64\n  | 0, {pat} => bsize l + {val}\n  | n + 1, {pat} => f n {" ".join("(mk (bsize l))" if x == "l" else y for x, y in zip(vs, ns))}\n{M}{pre}put [] (f 5 {args} + bsize c)')
        for o, (ty, tup) in {'wl': (f'{t} × Buf', '(w, l)'), 'lw': (f'Buf × {t}', '(l, w)')}.items():
            k = f'{t}{wi}_{o}'; tv = tup.replace('w', w).replace('l)', 'mk 9)').replace('(l,', '(mk 9,')
            S = f'structure S where\n  {"w : " + t if o == "wl" else "l : Buf"}\n  {"l : Buf" if o == "wl" else "w : " + t}\n'; sv = f'{{ w := {w}, l := mk 9 }}' if o == 'wl' else f'{{ l := mk 9, w := {w} }}'
            if t != 'Bool':   # no Bool in a pair in this language
              add('pair_arg_' + k, f'def f (s : {ty}) : UInt64 := let {tup} := s; {val} + bsize l\n{M}put [] (f {tv} + bsize c)')
              add('pair_res_' + k, f'def f (w : {t}) (l : Buf) : {ty} := {tup}\n{M}let {tup} := f {w} (mk 9); put [] ({val} + bsize l + bsize c)')
            add('struct_arg_' + k, f'{S}def f (s : S) : UInt64 := let w := s.w; {val} + bsize s.l\n{M}put [] (f {sv} + bsize c)')
            add('struct_res_' + k, f'{S}def f (w : {t}) (l : Buf) : S := {{ {'w := w, l := bpush l 1' if o == 'wl' else 'l := bpush l 1, w := w'} }}\n{M}let s := f {w} (mk 9); let w := s.w; put [] ({val} + bsize s.l + bsize c)')
            add('struct_loop_' + k, f'{S}def f : Nat → S → UInt64\n  | 0, s => let w := s.w; {val} + bsize s.l\n  | n + 1, s => f n {{ s with l := bpush s.l 1 }}\n{M}put [] (f 4 {sv} + bsize c)')
G = 'def f : Nat → Buf → UInt64\n  | 0, b => bsize b\n  | k + 1, b => bget b 0\n'; H = 'def e : Nat → Buf → Buf\n  | 0, b => b\n  | k + 1, b => bpush b 1\n'
# the predecessor of the pattern, a number, the input's length as a Nat argument
for n, s in {'read_new': 'g k (f k (mk a) + 1)', 'read_named': 'let b := mk a; g k (f k b + 1)', 'read_twice': 'let b := mk a; g k (f k b + f k (mk 3))', 'kept_new': 'g k (bsize (e k (mk a)))', 'kept_named': 'let b := mk a; g k (bsize (e k b) + a)', 'number': 'g k (f 3 (mk a) + bsize (e 2 (mk a)))'}.items():
    add('nat_' + n, f'{G}{H}def g : Nat → UInt64 → UInt64\n  | 0, a => a\n  | k + 1, a => {s}\n{M}put [] (g (len\' x) a + bsize c)')
add('nat_state', f'{H}def g : Nat → Buf → UInt64 → UInt64\n  | 0, b, a => a + bsize b\n  | k + 1, b, a => g k (e k b) (a + 1)\n{M}put [] (g (len\' x) (mk a) a + bsize c)')
def ask(k): open(f'{D}/{k}.lean', 'w').write(P[k]); return subprocess.run([C], input=P[k].encode(), capture_output=True).stdout
with ThreadPoolExecutor(4) as e: bad = [k for k, c in zip(P, e.map(ask, P)) if not c]
print(f'losses: {len(P)} programs, {len(bad)} refused', *bad[:40]); sys.exit(1 if bad else 0)
