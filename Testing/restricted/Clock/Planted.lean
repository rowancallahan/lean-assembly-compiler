/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- PLANTED: wrong versions that the walker of box.S has to refuse. -/
import Clock.Stuck
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockSteps
open Restricted

/-- a store THROUGH t1, while t1 differs, is not `Ready` -/
theorem no_store_through_t1 {E u m E'} (t1 : Register.x6 ∈ E) (imm : BitVec 12) (r2 : BitVec 5) :
    ¬ Ready E u m (.Make_instruction_S (.STORE (imm, reg r2, reg 6#5, 8))) E' := by
  intro h
  have six : ¬ Rd E (6#5 : BitVec 5).toFin := fun h => by unfold Rd at h; exact absurd t1 (by simp_all [show (6#5 : BitVec 5).toFin = (6 : Fin 32) from rfl])
  cases h <;> exact six (by assumption)

/-- a store OF t1, while t1 differs, is not `Ready` (to memory) -/
theorem no_store_of_t1 {E u m E'} (t1 : Register.x6 ∈ E) (imm : BitVec 12) (r1 : BitVec 5)
    (not_timer : Proven.xval u.regs r1.toFin + imm.signExtend 64 ≠ 0x2004000#64) :
    ¬ Ready E u m (.Make_instruction_S (.STORE (imm, reg 6#5, reg r1, 8))) E' := by
  intro h
  cases h
  · have six : ¬ Rd E (6#5 : BitVec 5).toFin := fun h => by
      unfold Rd at h; exact absurd t1 (by simp_all [show (6#5 : BitVec 5).toFin = (6 : Fin 32) from rfl])
    exact six (by assumption)
  · exact not_timer (by assumption)

/-- word 51 (`ld t1, 48(a0)`) does NOT leave t1 apart anew: it is not the clock's load -/
theorem no_word51_apart {E u m} :
    ¬ Ready E u m (.Make_instruction_L (.LOAD (48#12, reg 10#5, reg 6#5, false, 8)))
      (.x6 :: E) := by
  intro h
  generalize e : Register.x6 :: E = F at h
  cases h
  · have := congrArg List.length e
    simp at this
  · exact absurd ‹(10#5 : BitVec 5) = 5#5› (by decide)

#print axioms no_store_through_t1
#print axioms no_store_of_t1
#print axioms no_word51_apart

end ClockSteps
