#!/usr/bin/env python3
"""extract_nk.py OUT : nk's source, as nano compiles it: the `-- nk:begin` … `-- nk:end` regions of the Depfree files
(in the order of NK_FILES), followed by MAIN. The same text SubsetCheck.lean checks and the refinement lemmas are about."""
import sys, os
R = os.path.abspath(os.path.join(os.path.dirname(__file__), '../../..'))
NK_FILES = ['bridge/Depfree/LevelArena.lean', 'bridge/Depfree/LevelSubst.lean', 'bridge/Depfree/LevelSimp.lean']
MAIN = ("def m (x : List UInt8) : List UInt8 := let (o, d) := z3 (len' x) bnew bnew bnew bnew bnew 0 0; "
        "let (q, f) := z6 (len' x) bnew bnew bnew 0 0; put (put (put (put [] (bget (z1 (len' x) bnew bnew 0) 0)) "
        "(bget (z2 (len' x) bnew bnew bnew 0) 0)) (bget o 0)) (bget q 0)\n")
out = []
for f in NK_FILES:
    on = False
    for ln in open(os.path.join(R, f)).read().split('\n'):
        if ln == '-- nk:end': on = False
        if on: out.append(ln)
        if ln == '-- nk:begin': on = True
open(sys.argv[1], 'w').write('\n'.join(out) + '\n' + MAIN)
