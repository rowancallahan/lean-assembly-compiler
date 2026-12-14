#!/usr/bin/env python3
"""gen_kdec.py TAG 'SOURCE' : writes Testing/denotes_real/kdec/<Tag>.lean, a KERNEL proof of
GenOkF K kf o ds = true for the genl program TAG: o = emitXs of the source bytes (reduced by the kernel), ds = the
parsed export genl/TAG.ndjson (#load_ds). Check from bridge/: lake env lean ../Testing/denotes_real/kdec/<Tag>.lean"""
import sys
tag, src = sys.argv[1], sys.argv[2]
bs = ", ".join(str(b) for b in src.encode())
T = tag.capitalize()
open(f"Testing/denotes_real/kdec/{T}.lean", "w").write(f'''import Bridge.Gen.KDs
import Bridge.Gen.KDec
/- {tag}: GenOkF by the kernel (decide +kernel); o from the source bytes, ds from genl/{tag}.ndjson -/
open ExprSpec Bridge.Gen Bridge.Gen.KDec
set_option maxRecDepth 100000

def src_{tag} : List UInt8 := [{bs}]
def o_{tag} : List (String × X × X) := match emitXs src_{tag} with | .ok o => o | .error _ => []
#load_ds ds_{tag} "../Testing/denotes_real/genl/{tag}.ndjson"

theorem emit_{tag} : (emitXs src_{tag}).toOption = some o_{tag} := by decide +kernel
theorem genOk_{tag} : GenOkF 100000 1000 o_{tag} ds_{tag} = true := by
  rw [← GenOkFL_eq]; decide +kernel
#print axioms genOk_{tag}
''')
