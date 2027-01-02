import Bridge.Gen.KProg
/- the program-only conjuncts of GenOkF by the kernel, for the 5 genl programs (o from the source bytes) -/
open ExprSpec Bridge.Gen
set_option maxRecDepth 100000

def src_frag1 : List UInt8 := [100, 101, 102, 32, 103, 32, 40, 97, 32, 58, 32, 85, 73, 110, 116, 54, 52, 41, 32, 58, 32, 85, 73, 110, 116, 54, 52, 32, 58, 61, 32, 97, 32, 42, 32, 97, 32, 43, 32, 49, 10, 100, 101, 102, 32, 109, 32, 40, 120, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 41, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 32, 58, 61, 32, 108, 101, 116, 32, 121, 32, 58, 61, 32, 103, 32, 51, 59, 32, 108, 101, 116, 32, 122, 32, 58, 61, 32, 121, 32, 42, 32, 50, 32, 43, 32, 103, 32, 121, 59, 32, 91, 93, 10]
def o_frag1 : List (String × X × X) := match emitXs src_frag1 with | .ok o => o | .error _ => []
theorem emit_frag1 : (emitXs src_frag1).toOption = some o_frag1 := by decide +kernel
theorem prog_frag1 : progOnlyB 100000 1000 o_frag1 = true := by decide +kernel
#print axioms prog_frag1

def src_rdite : List UInt8 := [100, 101, 102, 32, 109, 32, 40, 120, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 41, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 32, 58, 61, 32, 112, 117, 116, 32, 91, 93, 32, 40, 105, 102, 32, 114, 100, 32, 120, 32, 48, 32, 60, 32, 53, 32, 116, 104, 101, 110, 32, 114, 100, 32, 120, 32, 49, 32, 43, 32, 49, 32, 101, 108, 115, 101, 32, 108, 101, 110, 32, 120, 32, 45, 32, 51, 41, 10]
def o_rdite : List (String × X × X) := match emitXs src_rdite with | .ok o => o | .error _ => []
theorem emit_rdite : (emitXs src_rdite).toOption = some o_rdite := by decide +kernel
theorem prog_rdite : progOnlyB 100000 1000 o_rdite = true := by decide +kernel
#print axioms prog_rdite

def src_loopl : List UInt8 := [100, 101, 102, 32, 108, 113, 32, 58, 32, 78, 97, 116, 32, 226, 134, 146, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 32, 226, 134, 146, 32, 85, 73, 110, 116, 54, 52, 32, 226, 134, 146, 32, 85, 73, 110, 116, 54, 52, 10, 32, 32, 124, 32, 48, 44, 32, 120, 44, 32, 97, 32, 61, 62, 32, 97, 10, 32, 32, 124, 32, 110, 32, 43, 32, 49, 44, 32, 120, 44, 32, 97, 32, 61, 62, 32, 108, 101, 116, 32, 98, 32, 58, 61, 32, 97, 32, 43, 32, 114, 100, 32, 120, 32, 48, 59, 32, 108, 113, 32, 110, 32, 120, 32, 40, 98, 32, 42, 32, 50, 41, 10, 100, 101, 102, 32, 109, 32, 40, 120, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 41, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 32, 58, 61, 32, 112, 117, 116, 32, 91, 93, 32, 40, 108, 113, 32, 51, 32, 120, 32, 40, 114, 100, 32, 120, 32, 49, 41, 41, 10]
def o_loopl : List (String × X × X) := match emitXs src_loopl with | .ok o => o | .error _ => []
theorem emit_loopl : (emitXs src_loopl).toOption = some o_loopl := by decide +kernel
theorem prog_loopl : progOnlyB 100000 1000 o_loopl = true := by decide +kernel
#print axioms prog_loopl

def src_pair : List UInt8 := [100, 101, 102, 32, 109, 32, 40, 120, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 41, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 32, 58, 61, 32, 108, 101, 116, 32, 40, 117, 44, 32, 118, 41, 32, 58, 61, 32, 40, 114, 100, 32, 120, 32, 48, 44, 32, 51, 41, 59, 32, 112, 117, 116, 32, 91, 93, 32, 40, 117, 32, 42, 32, 118, 32, 43, 32, 117, 41, 10]
def o_pair : List (String × X × X) := match emitXs src_pair with | .ok o => o | .error _ => []
theorem emit_pair : (emitXs src_pair).toOption = some o_pair := by decide +kernel
theorem prog_pair : progOnlyB 100000 1000 o_pair = true := by decide +kernel
#print axioms prog_pair

def src_beq : List UInt8 := [100, 101, 102, 32, 109, 32, 40, 120, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 41, 32, 58, 32, 76, 105, 115, 116, 32, 85, 73, 110, 116, 56, 32, 58, 61, 32, 112, 117, 116, 32, 91, 93, 32, 40, 105, 102, 32, 114, 100, 32, 120, 32, 48, 32, 61, 61, 32, 55, 32, 116, 104, 101, 110, 32, 49, 32, 101, 108, 115, 101, 32, 50, 41, 10]
def o_beq : List (String × X × X) := match emitXs src_beq with | .ok o => o | .error _ => []
theorem emit_beq : (emitXs src_beq).toOption = some o_beq := by decide +kernel
theorem prog_beq : progOnlyB 100000 1000 o_beq = true := by decide +kernel
#print axioms prog_beq
