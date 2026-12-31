/- Planted mistakes for the way down: wrong things said about the state after `down`, each shown
false on the witness state. -/
import Restricted.WayWitness
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted
open Proven (xval)

/-- What the way down does to the witness state, the parts the mistakes speak of. -/
theorem down_start [SilentCancel] : ∃ t, Steps 78 startState t ∧ xval t.regs 10 = 0#64 ∧
    t.regs.get? .mtvec = some (BitVec.ofNat 64 (0x80000000 + 4 * 78)) ∧
    t.regs.get? .mtimecmp = some 1000#64 := by
  obtain ⟨t, sv, down, _, _, regs, tvec, _, _, _, _, _, cmp, _⟩ := down_ok start_witness
  refine ⟨t, down, regs 10, tvec, cmp.trans ?_⟩
  have : startA.mtime + startA.x 13 = 1000#64 := by rw [x_start]; rfl
  rw [this]

/-- WRONG: `a0` still holds `P` in the box (the last load forgotten). -/
theorem planted_a0_kept [SilentCancel] :
    ¬ (∀ t, Steps 78 startState t → xval t.regs 10 = 0x80001000#64) := by
  intro wrong
  obtain ⟨t, run, a0, _⟩ := down_start
  exact absurd (a0.symm.trans (wrong t run)) (by decide)

/-- WRONG: the trap vector is as before. -/
theorem planted_mtvec_kept [SilentCancel] :
    ¬ (∀ t, Steps 78 startState t → t.regs.get? .mtvec = some 0#64) := by
  intro wrong
  obtain ⟨t, run, _, tvec, _⟩ := down_start
  exact absurd (Option.some.inj (tvec.symm.trans (wrong t run))) (by decide)

/-- WRONG: the alarm is as before. -/
theorem planted_no_alarm [SilentCancel] :
    ¬ (∀ t, Steps 78 startState t → t.regs.get? .mtimecmp = some 0#64) := by
  intro wrong
  obtain ⟨t, run, _, _, cmp⟩ := down_start
  exact absurd (Option.some.inj (cmp.symm.trans (wrong t run))) (by decide)

end Restricted
