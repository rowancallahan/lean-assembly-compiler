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

#print axioms CS.v99_abs
#print axioms copy_parses
#print axioms upper_parses
#print axioms sum_parses
#print axioms ex1_parses
end MemBound
