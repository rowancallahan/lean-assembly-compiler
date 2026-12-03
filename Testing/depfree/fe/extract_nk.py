#!/usr/bin/env python3
"""extract_nk.py OUT : nk's source, as nano compiles it: the `-- nk:begin` … `-- nk:end` regions of the Depfree files
(in the order of NK_FILES), followed by MAIN. The same text SubsetCheck.lean checks and the refinement lemmas are about."""
import sys, os
R = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../..'))
NK_FILES = ['bridge/Depfree/LevelArena.lean', 'bridge/Depfree/LevelSubst.lean', 'bridge/Depfree/LevelSimp.lean', 'bridge/Depfree/LevelLeq.lean', 'bridge/Depfree/LevelEq.lean', 'bridge/Depfree/LevelSS.lean', 'bridge/Depfree/LevelLeqFull.lean', 'bridge/Depfree/LevelEquiv.lean', 'bridge/Depfree/ExprArena.lean', 'bridge/Depfree/ExprILP.lean', 'bridge/Depfree/ExprPred.lean', 'bridge/Depfree/HTab.lean', 'bridge/Depfree/Intern.lean', 'bridge/Depfree/ExprIntern.lean', 'bridge/Depfree/ILPIntern.lean', 'bridge/Depfree/EnvTab.lean']
MAIN = "def m (x : List UInt8) : List UInt8 := let (o, d) := z3 (len' x) bnew bnew bnew bnew bnew 0 0; let (q, f) := z6 (len' x) bnew bnew bnew 0 0; put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put (put [] (bget (z1 (len' x) bnew bnew 0) 0)) (bget (z2 (len' x) bnew bnew bnew 0) 0)) (bget o 0)) (bget q 0)) (y8 (len' x) bnew bnew 0 0 0 0 9223372036854775808 10000 0)) (y9 (len' x) bnew bnew 0 0 0)) (let (b, q) := s11 bnew 0 0 0 0; let (u, y) := q; y)) (y12 (len' x) bnew 0 bnew 0 0 0 0 9223372036854775808 10000 0)) (q17 bnew 0 0 0)) (let (b, q) := x21 bnew bnew 0 0 0 0 0 0; let (u, y) := q; y)) (bget (x25 bnew bnew bnew 0 0) 0)) (bget (z26 (len' x) bnew bnew 0) 0)) (bget (z27 (len' x) bnew bnew 0) 0)) (bget (z28 (len' x) bnew bnew 0) 0)) (bget (z29 (len' x) bnew bnew bnew 0) 0)) (bget (z30 (len' x) bnew bnew bnew 0) 0)) (y31 (len' x) bnew 0 0 0 (h31 8 0 0 0))) (bget (w31 bnew 0 0 0 0 0) 0)) (let (a, q) := m32 bnew bnew 0 8 0 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := x37 bnew bnew bnew bnew 0 8 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := x34 bnew bnew bnew 0 8 0 0 0 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := c39 bnew bnew 0 bnew bnew 0 8 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := c40 bnew bnew 0 bnew bnew 0 8 0 0; let (b, y) := q; let (u, v) := y; v)) (let (a, q) := c41 bnew bnew 0 bnew bnew 0 8 0 0 0; let (b, y) := q; let (u, v) := y; v)) (n43 bnew bnew 0 0)) (p42 bnew bnew 0 0 0)) (t44 bnew bnew 0 0 0)) (bget (a45 (len' x) bnew 0 bnew) 0)) (i46 bnew bnew 0 bnew 0)) (k46 bnew bnew 0 bnew 0)) (u46 bnew bnew 0 bnew 0)) (e46 bnew bnew 0 bnew 0)\n"
out = []
for f in NK_FILES:
    on = False
    for ln in open(os.path.join(R, f)).read().split('\n'):
        if ln == '-- nk:end': on = False
        if on: out.append(ln)
        if ln == '-- nk:begin': on = True
open(sys.argv[1], 'w').write('\n'.join(out) + '\n' + MAIN)
