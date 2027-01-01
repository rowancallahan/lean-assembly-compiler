#!/usr/bin/env python3
"""grow_planted.py WORKDIR: mistakes in the push, in taking and giving back a block and in the routine that moves a full list, one at a time, planted in the compiler's source: each must be noticed by test.py (a wrong value, a write
outside, a stop where there was enough memory, an end without an answer).  Not a mistake: to look for the size with the length instead of the room (a list is always more
than half full, so both give the same size).  Run from the repo root after free/build.py WORKDIR."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
W = os.path.abspath(sys.argv[1]); H = os.path.dirname(os.path.abspath(__file__)); s = open('Testing/nano/v2self/self_S_input.txt').read(); a = s.index('def g32 '); b = s.index('def g34d ')
M = {'every second four numbers are not copied': ('(g10 7 7 (0 - 4))', '(g10 7 7 (0 - 8))'), 'one number of four is not copied': ('(g34f (g34f (g34f o4 16) 24) 32) 40', '(g34f (g34f (g34f o4 16) 24) 32) 32'), 'read one word too far': ('(g11 11 14 d)', '(g11 11 14 (d + 8))'), 'written one word too far': ('(g12 11 15 d)', '(g12 11 15 (d + 8))'),
 'the new block is given back, not the old one': ('(g11 5 31 16)) (g13 1 91 11)', '(g11 5 31 0)) (g13 1 91 11)'), 'the old block is not given back': ('(g13 1 91 11)', '(g10 0 0 0)'),
 'every block is given back as one of 4 numbers': ('(g83 o (g11 6 5 8))', '(g83 o (g10 6 0 4))'), 'given back to the next size': ('(g12 6 15 0)) (g2 g_103 0 0 1 0)\n\ndef g34c', '(g12 6 15 8)) (g2 g_103 0 0 1 0)\n\ndef g34c'),
 'the next room, but the list of free blocks of the old size': ('(g2 g_19 1 7 7 1)) (g10 15 15 8)) (g13 1 72 29)', '(g2 g_19 1 7 7 1)) (g10 15 15 0)) (g13 1 72 29)'),
 'the old room, but the list of free blocks of the next size': ('(g2 g_19 1 7 7 1)) (g10 15 15 8)) (g13 1 72 29)', '(g10 7 7 0)) (g10 15 15 8)) (g13 1 72 29)'),
 'the length is not written': ('(g11 7 14 0)) (g12 7 5 0)', '(g11 7 14 0)) (g10 0 0 0)'), 'the caller keeps the old block': ('(g10 31 31 16)) (g12 5 31 0)', '(g10 31 31 16)) (g10 0 0 0)'),
 'a list of 8 numbers counts as full (status -105)': ('(g2 g_19 1 7 7 28)', '(g2 g_19 1 7 7 3)'), 'a new block one word too short': ('(g2 g_19 1 6 7 3)) (g10 6 6 2016)', '(g2 g_19 1 6 7 3)) (g10 6 6 2008)'), 'the push writes one word too far': ('(g12 6 15 8)) (g12 7 5 0)', '(g12 6 15 16)) (g12 7 5 0)'), 'the push does not count the number': ('(g10 7 7 1)) (g4 7 14 7 8)', '(g10 7 7 0)) (g4 7 14 7 8)'),
 'the size is the first one that is larger, not one that is large enough': ('(g4 7 7 6 16)', '(g4 6 6 7 16)'), 'the number is lost': ('(g11 6 31 g_908)', '(g11 6 31 (g_908 - 8))')}
def one(kv):
    k, (name, (o, n)) = kv; d = f'{W}/grow_planted{k}'; os.makedirs(d, exist_ok=True); t = s[a:b]; e = s[a:b + 9]; assert e.count(o) == 1, (name, e.count(o))
    c = subprocess.run([W + '/new'], input=(s[:a] + e.replace(o, n) + s[b + 9:]).encode(), capture_output=True).stdout; assert c, name; open(d + '/c.bin', 'wb').write(c)
    r = subprocess.run([sys.executable, H + '/test.py', d, d + '/c.bin', 'quick'], capture_output=True, text=True, timeout=600)
    return f"{'noticed' if r.returncode else 'NOT NOTICED'}: {name}: {r.stderr.strip().splitlines()[-1][:110] if r.returncode else ''}"
with ThreadPoolExecutor(3) as ex: R = list(ex.map(one, enumerate(M.items())))
print('\n'.join(R)); assert all(l.startswith('noticed') for l in R)
