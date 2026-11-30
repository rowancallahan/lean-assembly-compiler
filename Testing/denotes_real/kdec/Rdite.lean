import Bridge.Gen.KDs
import Bridge.Gen.KDec
/- rdite: GenOkF by the kernel (decide +kernel); o from the source bytes, ds from genl/rdite.ndjson -/
open ExprSpec Bridge.Gen Bridge.Gen.KDec
set_option maxRecDepth 100000

def src_rdite : List UInt8 := [100, 101, 102, 32, 109, 32, 40, 120, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 41, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 32, 58, 61, 32, 112, 117, 116, 32, 91, 93, 32, 40, 105, 102, 32, 114, 100, 32, 120, 32, 48, 32, 60, 32, 53, 32, 116, 104, 101, 110, 32, 114, 100, 32, 120, 32, 49, 32, 43, 32, 49, 32, 101, 108, 115, 101, 32, 108, 101, 110, 32, 120, 32, 45, 32, 51, 41]
def o_rdite : List (String × X × X) := match emitXs src_rdite with | .ok o => o | .error _ => []
#load_ds ds_rdite "../Testing/denotes_real/genl/rdite.ndjson"

theorem emit_rdite : (emitXs src_rdite).toOption = some o_rdite := by decide +kernel
theorem genOk_rdite : GenOkF 100000 1000 o_rdite ds_rdite = true := by
  rw [← GenOkFL_eq]; decide +kernel
#print axioms genOk_rdite
