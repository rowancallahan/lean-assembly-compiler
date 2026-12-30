#!/usr/bin/env python3
"""TRIAL: listattack.py DIR [JOBS]: attack on the proof tool itself, for lists and texts.  Each pair is two programs with different values: one is Lean's program, the other the text that nano gets,
as if nano's front end had read the first one wrongly.  Most are misreadings that nano once had, or nearly had.  No pair may get a theorem, in either direction; each program alone must get its
theorem (so a refusal of the pair is not a refusal of the program).  Then the same with names chosen to meet the names that the tool itself makes."""
import collections, os, re, sys
H = os.path.dirname(os.path.abspath(__file__)); D = os.path.abspath(sys.argv[1]); os.makedirs(D, exist_ok=True); sys.path.insert(0, H)
from oracle import check
M = 'def m (x : List UInt8) : List UInt8 := '
F = 'def f : List UInt8 → List UInt8\n  | [] => %s\n  | b :: t => %s\n' + M + 'f x'
G = 'def f : List UInt8 → UInt64 → List UInt8\n  | [], a => %s\n  | b :: t, a => %s\n' + M + 'f x 5'
U = 'def f : List UInt8 → UInt64 → UInt64\n  | [], a => %s\n  | b :: t, a => %s\n' + M + 'put [] (f x 5)'
L = M + '%s'; I = 'if rd x 0 < 60 then [1] else [2]'
P = {
 # precedence and order: `y ++ if c then a else b ++ d` was once read with `d` after both
 'else ++': (L % f'x ++ {I} ++ [3]', L % f'x ++ ({I}) ++ [3]'), 'else ::': (L % 'if rd x 0 < 60 then x else 7 :: x', L % '(if rd x 0 < 60 then x else [7]) ++ x'),
 '++ order': (F % ('[]', 'f t ++ [b]'), F % ('[]', '[b] ++ f t')), ':: order': (F % ('[]', 'b :: 7 :: f t'), F % ('[]', '7 :: b :: f t')), 'x ++': (L % 'x ++ [1, 2]', L % '[1, 2] ++ x'),
 '++ twice': (L % '[1] ++ x ++ [2]', L % '[1] ++ (x ++ [2]) ++ [2]'), 'elements': (L % '[1, 2, 3]', L % '[1, 3, 2]'), 'an element less': (L % '[1, 2, 3]', L % '[1, 2]'), 'empty': (L % 'x ++ []', L % 'x ++ [0]'),
 # the place in the list: one byte further, not further, the rest and the whole
 'the rest': (F % ('[]', 'if b.toUInt64 < 60 then t else f t'), F % ('[]', 'if b.toUInt64 < 60 then b :: t else f t')), 'the byte': (F % ('[]', 'b :: f t'), F % ('[]', '(b.toUInt64 + 1).toUInt8 :: f t')),
 'rd next': (*((L % f'let k := rd x 0; [(rd x {e}).toUInt8]') for e in ('k', '(k + 1)')),), 'rd last': (*((L % f'[(rd x (len x {e})).toUInt8]') for e in ('', '- 1')),),
 # the end, and the count
 'at the end': (F % ('[]', 'b :: f t'), F % ('[10]', 'b :: f t')), 'at the end, a': (U % ('a', 'f t (a + 1)'), U % ('a + 1', 'f t (a + 1)')), 'stops early': (F % ('[]', 'b :: f t'), F % ('[]', 'if b.toUInt64 = 0 then [] else b :: f t')),
 'one byte more': (L % 'if len x = 0 then [] else [1]', L % 'if len x < 2 then [] else [1]'), 'mod 256': (U % ('a', 'f t (a + b.toUInt64)'), U % ('a', 'f t ((a + b.toUInt64) % 256 + 256 * 0 + (if a = 5 then 0 else 256))')), 'a byte': (L % '[(rd x 0 + 1).toUInt8]', L % '[(rd x 0 + 257 + rd x 1).toUInt8]'),
 # arguments: old and new value, two exchanged, the wrong arm
 'old a': (G % ('[]', 'a.toUInt8 :: f t (a + 1)'), G % ('[]', '(a + 1).toUInt8 :: f t (a + 1)')), 'a kept': (U % ('a', 'f t (a * 3 + b.toUInt64)'), U % ('a', 'f t (a + b.toUInt64)')), 'arms': (F % ('[]', 'if b.toUInt64 < 60 then b :: f t else f t'), F % ('[]', 'if b.toUInt64 < 60 then f t else b :: f t')),
 '< or ≤': (F % ('[]', 'if b.toUInt64 < 60 then b :: f t else f t'), F % ('[]', 'if b.toUInt64 ≤ 60 then b :: f t else f t')),
 'let': (G % ('[]', 'let c := a + 1; c.toUInt8 :: f t c'), G % ('[]', 'let c := a + 1; c.toUInt8 :: f t a')), 'shadowed': (L % 'let y := put [] 1; let y := put y 2; put y 3', L % 'let y := put [] 1; let z := put y 2; put y 3'),
 # Bool, enums, Option: the order of the constructors, a flag's sense, a field
 'flag': (*(('def f : List UInt8 → Bool → List UInt8\n  | [], w => []\n  | b :: t, w => if w then b :: f t (b.toUInt64 == 32) else f t (%s)\n' + M + 'f x true') % e for e in ('b.toUInt64 == 32', '!(b.toUInt64 == 32)')),),
 'none, some 0': (*(('def g (o : Option UInt64) : List UInt8 := match o with | none => [1] | some a => [2, a.toUInt8]\n' + L % 'x ++ g (%s)') % e for e in ('none', 'some 0')),),
 'field': (*(('structure P where\n  a : UInt64\n  b : UInt64\ndef f : List UInt8 → P → List UInt8\n  | [], p => []\n  | b :: t, p => (%s).toUInt8 :: f t { p with a := p.b + 1 }\n' + M + 'f x ⟨1, 2⟩') % e for e in ('p.a', 'p.b')),),
 'some of which': (*(('inductive S where\n  | c (r : UInt64)\n  | d (r : UInt64)\ndef g (s : S) : UInt64 := match s with | .c r => r | .d r => r + 1\ndef f (s : S) (x : List UInt8) : List UInt8 := (g s).toUInt8 :: x\n' + M + 'f (%s) x') % e for e in ('.c 3', '.d 3')),),
 # texts
 'letter': (L % 'puts [] "abc"', L % 'puts [] "abd"'), 'letters, 9 bytes': (L % 'puts [] "12345678a"', L % 'puts [] "12345678b"'), 'shorter': (L % 'puts [] "abc"', L % 'puts [] "ab"'), 'two texts': (L % 'puts (puts [] "a") "b"', L % 'puts (puts [] "b") "a"'),
 'which text': (L % 'puts [] (if rd x 0 < 60 then "a" else "b")', L % 'puts [] (if rd x 0 < 60 then "b" else "a")'), 'escape': (L % 'puts [] "\\n"', L % 'puts [] "\\t"'), 'accent': (L % 'puts [] "é"', L % 'puts [] "e"'), 'char': (L % "put [] 'a'.val.toUInt64", L % "put [] 'b'.val.toUInt64"),
 '-- in a text': (L % 'puts [] "--"', L % 'puts [] "-" --"'),
}
P = {k: p for k, p in P.items() if p}
# names that the tool makes itself (`low.is_f`, `low.tx`, `cut`, ..), and names of the prelude's lemmas, as names of the program's defs
N = ['is_m', 'is_f', 'tx', 'low', 'nano', 'cut', 'bytes', 'copy', 'same', 'app', 'm_eq', 'f_eq', 'tx_0', 'table', 'correct', 'src', 'CodeComputes', 'Trial', 'Lists', 'Enums', 'encBool', 'E', 'bt0', 'ih', 'ih0', 'NanoUser', 'enc_C', 'get_C_0_0', 'rfl', 'simp', 'List', 'UInt64', 'HAppend']
HN = {n: (F.replace(' f ', f' {n} ').replace(' f x', f' {n} x') % ('[]', f'7 :: b :: {n} t'), F.replace(' f ', f' {n} ').replace(' f x', f' {n} x') % ('[]', f'8 :: b :: {n} t')) for n in N}
# words where none may stand: Lean refuses the program; nano once read it as the one without the word (`| red | blue Bool`).  Lean's side with the word, nano's text without: no theorem, whatever Lean makes of the rest
B0 = 'inductive C where\n  | r | g | u%s\ndef g (c : C) : UInt64 := match c with | .r => 1 | _ => 2\n%s' + M + "puts (put [] (g .u)) \"a\"%s"
ST = {(i, w): (B0 % tuple(w if i == j else '' for j in range(3)), B0 % ('', '', '')) for i in range(3) for w in (' Bool', ' C', ' List', ' x', ' puts', ' 3', ' true', ' "a"', ' String', ' where', ' | r', ' : C')}
J = int(sys.argv[2]) if len(sys.argv) > 2 else 4; Q = []; T = {}
def file(p):
    if p not in T: T[p] = f'{D}/p{len(T)}.lean'; open(T[p], 'w').write(p + '\n')
    return T[p]
K = {**{('pair', k): p for k, p in P.items()}, **{('name', k): p for k, p in HN.items()}}
for (s, k), (a, b) in K.items():
    assert a != b, k
    for w, l, n in (('a', a, a), ('b', b, b), ('ab', a, b), ('ba', b, a)): Q.append((f'{s}|{k}|{w}', file(l), file(n)))
for (i, w), (a, b) in ST.items(): Q.append((f'stray|{i}{w}|ab', file(a), file(b)))
R = {x['id']: x for x in check(Q, jobs=J)}; bad = []; assert check([('plain', file(B0 % ('', '', '')), file(B0 % ('', '', '')))])[0]['verdict'] == 'proved'
SC = collections.Counter(R[f'stray|{i}{w}|ab']['verdict'] for i, w in ST); print('stray words', dict(SC))
same = {(0, ' : C'), (2, ' where')}      # valid Lean, and the same program: `| u : C`, and a `where` with nothing behind it
bad += [('stray', k, R[f'stray|{k[0]}{k[1]}|ab']['verdict']) for k in ST if (R[f'stray|{k[0]}{k[1]}|ab']['verdict'] == 'proved') != (k in same) or R[f'stray|{k[0]}{k[1]}|ab']['verdict'] in ('tool_bug', 'lean_crashes')]
C = collections.Counter(); odd = []
for (s, k) in K:
    r = {w: R[f'{s}|{k}|{w}']['verdict'] for w in ('a', 'b', 'ab', 'ba')}
    for w in ('ab', 'ba'):
        if r[w] == 'proved' or r[w] in ('tool_bug', 'lean_crashes'): bad.append((s, k, w, r[w]))
    full = r['a'] == r['b'] == 'proved'; C[s, 'both proved alone, the pair ' + ('/'.join(sorted({r['ab'], r['ba']})))] += full
    if not full: odd.append((s, k, r['a'], r['b'], r['ab'], r['ba'], re.sub(r'\s+', ' ', R[f'{s}|{k}|a']['detail'])[:150] if r['a'] != 'proved' else re.sub(r'\s+', ' ', R[f'{s}|{k}|b']['detail'])[:150]))
for o in odd: print('no attack:', *o)
for c, n in C.items(): print(*c, n)
print('ATTACK listattack:', len(K), 'pairs,', sum(C.values()), 'of them with a theorem for each program alone; a theorem for a pair:', len(bad), bad)
assert sum(n for (s, _), n in C.items() if s == 'pair') >= (0.8 if os.path.isdir(H + '/../nano/lists/building') else 0.2) * len(P); sys.exit(bool(bad))
