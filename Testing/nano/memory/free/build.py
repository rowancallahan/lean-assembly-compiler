#!/usr/bin/env python3
"""build.py WORKDIR: the prototype of freeing (README.md here) as programs; run from the repo root after `cd Main && lake build Nano.Main.SemDefs`.
WORKDIR/n.src the compiler's source with stage.nano instead of o38 .. o41 and with the generator's free list; old = today's compiler, new = that one, strict = that one
without its way back to a program without frees (it refuses where the check says no): each reads a source on stdin; with the argument `own` they give the AST that
goes to the generator.  N2.bin = the new compiler compiled by itself; nanorun.  UNPROVEN test glue."""
import os, re, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); W = os.path.abspath(sys.argv[1]); os.makedirs(W, exist_ok=True); V = 'Testing/nano/v2self'
def run(*c, **k): r = subprocess.run(c, capture_output=True, **k); assert r.returncode == 0, (c, r.stdout[-1500:], r.stderr[-1500:]); return r.stdout
def sub(o, n):
    global s; assert s.count(o) == 1, (s.count(o), o[:80]); s = s.replace(o, n)
strip = lambda t: '\n'.join(l for l in re.sub(r'/-.*?-/', '', t, flags=re.S).split('\n') if l.strip() and not l.startswith('--')) + '\n'
def native(name, text):
    open(f'{W}/{name}.lean', 'w').write(text); run('lean', '--root=' + W, f'{W}/{name}.lean', '-c', f'{W}/{name}.c'); run('leanc', '-O2', f'{W}/{name}.c', '-o', f'{W}/{name}')
def generator():
    global s
    if True:
        sub("else if p == 6 then 1\n  else if p == 8 then 3","else if p == 6 then 1 else if p == 10 then 1\n  else if p == 8 then 3")
        i=s.index("/-- 1 iff the PRIM at word i releases"); j=s.index("/-- the code before the defs: jump to start")
        s=s[:i]+s[j:]
        sub("    let e := g59 x i;\n    let o1 := (if e == 1 then g22 o 30 else o);\n    g78 x (g15 r 0 (i + 2)) o1 (g18 k n 8 p e)","    g78 x (g15 r 0 (i + 2)) o (g18 k n 8 p 0)")
        sub("(g60 (g32 o z u) y, (k, f))","(g32 o z u, (k, f))")
        i=s.index("  else if p == 5 then\n    let h := bsize o;"); j=s.index("  else if p == 6 then g83 (g83 o (g11 5 5 0))")
        s=s[:i]+"  else if p == 5 then g83 o (g13 1 (bsize o) 16)\n"+s[j:]
        i=s.index("def g34 (o : Buf) : Buf :="); j=s.index("/-- the start code: work under 16 bytes")
        old=s[i:j]; new=old.replace("def g34 (o : Buf) : Buf :=","def g34a (o : Buf) : Buf :=")
        s=s[:i]+new+'''
/-- free (word 11, block in t0) and bnew (word 16), called with `jal ra` -/
def g34 (o : Buf) (u : UInt64) : Buf :=
  let o0 := g34a o;
  let o1 := g83 (g83 (g83 (g83 (g83 o0 (g11 6 30 g_908)) (g12 6 5 0)) (g1 32 0 6 30 5)) (g12 6 30 g_908)) (g2 g_103 0 0 1 0);
  let o2 := g83 (g83 o1 (g11 6 30 g_908)) (g4 0 6 0 24);
  let o3 := g83 (g83 (g83 (g83 o2 (g1 32 0 5 30 6)) (g11 6 5 0)) (g12 6 30 g_908)) (g12 0 5 0);
  let l1 := bsize (g23 bnew 6 ((u + 2) <<< 3));
  let l2 := bsize (g23 bnew 7 u);
  let h := bsize o3;
  let o4 := g23 (g83 (g83 o3 (g13 0 h (h + l1 + l2 + 9))) (g10 5 30 g_908)) 6 ((u + 2) <<< 3);
  let h1 := bsize o4;
  let o5 := g83 (g83 (g83 o4 (g1 0 0 6 6 30)) (g4 7 31 6 8)) (g13 0 (h1 + 2) 1);
  g83 (g21 (g83 (g83 (g83 (g83 (g23 o5 7 u) (g12 0 5 0)) (g12 7 5 8)) (g10 30 6 0)) (g12 0 30 g_908))) (g2 g_103 0 0 1 0)

'''+s[j:]
        sub("(g34 bnew)","(g34 bnew u)")
        sub("  if a == 0 then (g16 r, (o, k)) else\n  if y == 1 then","""  if a == 0 then (g16 r, (o, k)) else
  let fr := (if c == 5 then (if bget x (i + 3) == 9 then (if bget x (i + 4) == 10 then (if bget x (i + 5) == 2 then g43 r (bget x (i + 6)) 1 else 2) else 2) else 2) else 2);
  if fr == 0 then
    let o1 := g83 o (g11 5 8 (g24 (bget r 1) (bget x (i + 6))));
    let (r1, o2) := g19 r o1 1 11;
    (g15 (g15 r1 0 (i + 8)) 6 (n + 1), (o2, g18 k n 1 y 0)) else
  if y == 1 then""")
        sub("g83 (g83 (g83 o (g10 30 12 16)) (g2 g_19 5 31 2 3)) (g2 g_19 1 31 31 3)","g83 (g83 (g83 o (g10 30 12 24)) (g2 g_19 5 31 2 3)) (g2 g_19 1 31 31 3)")
        sub("(g12 8 12 8)) (g10 28 10 0)) (g10 29 11 0);","(g12 8 12 8)) (g10 28 10 0)) (g10 29 11 0);\n  let o9 := g83 o9 (g12 0 12 16);")
    return s
run('cc', '-O2', V + '/run/nanorun.c', '-o', W + '/nanorun'); run('python3', V + '/boot/build_B1.py')
s = open('Nano/Codegen/Gen.lean').read(); G = strip(generator()); G = G[G.index('def g_0 '):G.index('end C\n')].replace('attribute [reducible] g83\n', '')
s = open(V + '/self_S_input.txt').read()
sub("  else if p == 9 then (if o == 0 then 1 else if o == 1 then 0 else 4)\n","  else if p == 9 then (if o == 0 then 1 else if o == 1 then 0 else 4)\n  else if p == 10 then (if o == 0 then 1 else 4)\n")
sub("else if p == 8 then 3 else if p == 9 then 2 else 0","else if p == 8 then 3 else if p == 9 then 2 else if p == 10 then 1 else 0")
sub("(if 0 < e then (if e < 10 then (o3 (bset (bset s 0 (i + 2)) 11 2) 9","(if 0 < e then (if e < 11 then (o3 (bset (bset s 0 (i + 2)) 11 2) 9")
g = open('Nano/Ownership/Erase.lean').read(); g = strip(g[g.index('def w1 '):g.index('end C')]).replace('o11F', 'o11'); st = strip(open(H + '/stage.nano').read())
for f in re.split(r'\n(?=def )', g.strip()): assert f.strip() + '\n' in st, ('Nano/Ownership/Erase.lean and stage.nano differ', f[:60])
a=s.index('def o38 '); b=s.index('def g_0 '); assert s[a:b].rstrip().endswith('else bnew'),s[b-200:b]
s=s[:a]+strip(open(H+'/stage.nano').read())+'\n'+s[b:]
c = s.index('def g_0 '); d = s.index('\n', s.index('g42 c x g_999', s.index('def g41 '))) + 1
s = (s[:c] + G + s[d:]).replace('attribute [reducible] g83\n', ''); open(W + '/n.src', 'w').write(s)
l = open(V + '/boot/B1.lean').read()
own = lambda t: re.sub(r'\| \["own"\] => .*', '| ["own"] => stdout.write (ByteArray.mk (wordsToBytes (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))))))', t)
new = l[:l.index('namespace C')] + 'namespace C\n' + s.replace('List UInt8', 'Array UInt8').replace('[]', '#[]') + '\nend C\n' + own(l[l.index('def readAll'):])
back = '(let (y, q) := w31 1000 x bnew 0; if q == 1 then y else bnew)'; assert new.count(back) == 1
native('old', own(l)); native('new', new); native('strict', new.replace(back, 'bnew'))
c = run(W + '/strict', input=s.encode()); assert c, 'the check says no on the compiler itself'
open(W + '/N2.bin', 'wb').write(c); run(W + '/nanorun', W + '/N2.bin', W + '/n.src', W + '/N3.bin', '1024'); assert open(W + '/N3.bin', 'rb').read() == c, 'no fixed point'
print('new compiler:', len(c), 'bytes, compiles itself to the same bytes')
