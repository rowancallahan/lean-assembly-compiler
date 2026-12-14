#!/usr/bin/env python3
"""gen_kprog.py : writes Testing/denotes_real/kdec/KProg5.lean, KERNEL proofs (decide +kernel) of the program-only
conjuncts of GenOkF (Bridge.Gen.progOnlyB) for the 5 genl programs, o computed from the source bytes by emitXs.
Check from bridge/: lake env lean ../Testing/denotes_real/kdec/KProg5.lean"""
srcs = [("frag1", "def g (a : UInt64) : UInt64 := a * a + 1\ndef m (x : List UInt8) : List UInt8 := let y := g 3; let z := y * 2 + g y; []\n"),
  ("rdite", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 < 5 then rd x 1 + 1 else len x - 3)\n"),
  ("loopl", "def lq : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => a\n  | n + 1, x, a => let b := a + rd x 0; lq n x (b * 2)\ndef m (x : List UInt8) : List UInt8 := put [] (lq 3 x (rd x 1))\n"),
  ("pair", "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)\n"),
  ("beq", "def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 == 7 then 1 else 2)\n")]
out = ['''import Bridge.Gen.KProg
/- the program-only conjuncts of GenOkF by the kernel, for the 5 genl programs (o from the source bytes) -/
open ExprSpec Bridge.Gen
set_option maxRecDepth 100000
''']
for tag, src in srcs:
    bs = ", ".join(str(b) for b in src.encode())
    out.append(f'''
def src_{tag} : List UInt8 := [{bs}]
def o_{tag} : List (String × X × X) := match emitXs src_{tag} with | .ok o => o | .error _ => []
theorem emit_{tag} : (emitXs src_{tag}).toOption = some o_{tag} := by decide +kernel
theorem prog_{tag} : progOnlyB 100000 1000 o_{tag} = true := by decide +kernel
#print axioms prog_{tag}
''')
open("Testing/denotes_real/kdec/KProg5.lean", "w").write("".join(out))
