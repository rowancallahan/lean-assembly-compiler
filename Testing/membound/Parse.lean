/- Testing/membound/Parse: the run of nano's parser on the four texts, PROVED (no `hy`): the kernel runs the sparse parser,
and SparseParser.lean says it is the parser. -/
import SparseParser
import Space
import Nano.Tests.MainWitness

set_option autoImplicit false
namespace MemBound
open NanoMain ParSpec

/-- what the parser writes, from a run of the sparse parser -/
theorem y16_of {ts out : List UInt64} (h : CS.abs (CS.v99 (CS.ofList ts) 1) = out) : C.y16 ts = out := by
  rw [show C.y16 ts = C.v99 (CS.abs (CS.ofList ts)) 1 by rw [CS.abs_ofList]; rfl, CS.v99_abs]
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem copy_parses : C.y16 (C.s10 copyText) = serialize (pushProg copyVal) := y16_of (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem upper_parses : C.y16 (C.s10 upperText) = serialize (pushProg upperVal) := y16_of (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum_parses : C.y16 (C.s10 sumText) = serialize sumProg := y16_of (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ex1_parses : C.y16 (C.s10 Witness.x2) = Witness.a2 := y16_of (by decide +kernel)

/-! MainWitness's other witnesses asked for the parser's run too -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem w1_parses : C.y16 Witness.t1 = Witness.a1 := y16_of (by decide +kernel)
theorem w1_accepted : mC Witness.x1 ≠ [] := Witness.w1.2.2 w1_parses
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem w3_parses : C.y16 (C.s10 Witness.x3) = Witness.a3 := y16_of (by decide +kernel)
theorem w3_accepted : mC Witness.x3 ≠ [] := Witness.w3.2.2 w3_parses
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem w4_parses : C.y16 (C.s10 Witness.x4) = Witness.a4 := y16_of (by decide +kernel)
theorem w4_accepted : mC Witness.x4 ≠ [] := Witness.w4.2.2 w4_parses
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem w5_parses : C.y16 (C.t10 (C.s10 Witness.x5)) = Witness.a5 := y16_of (by decide +kernel)
theorem w5_accepted : mC Witness.x5 ≠ [] := Witness.w5.2.2 w5_parses
theorem w2_accepted : mC Witness.x2 ≠ [] := Witness.w2.2.2 ex1_parses

#print axioms CS.v99_abs
#print axioms copy_parses
#print axioms upper_parses
#print axioms sum_parses
#print axioms ex1_parses
#print axioms w1_accepted
#print axioms w2_accepted
#print axioms w3_accepted
#print axioms w4_accepted
#print axioms w5_accepted
end MemBound
