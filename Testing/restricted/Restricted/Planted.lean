/- Planted mistakes: wrong versions of the statements, each shown to be false. -/
import Restricted.Witness
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- WRONG: a step from User mode ends in User mode. (The trap is left out.) -/
theorem planted_no_trap : ¬ (∀ (s s' : St) (b : Bool), User s → try_step 0 false s = .ok b s' →
    s'.regs.get? .cur_privilege = some .User) := by
  intro wrong
  obtain ⟨t, run, priv, _⟩ := interrupted_runs
  have u : User interrupted := by simp [User, interrupted, Std.ExtDHashMap.get?_insert]
  cases priv.symm.trans (wrong _ _ _ u run)

/-- WRONG: after a step the program counter is the old one plus 4, or the machine stays in User
mode. (No trap goes elsewhere.) -/
theorem planted_no_jump : ¬ (∀ (s s' : St) (b : Bool), User s → try_step 0 false s = .ok b s' →
    s'.regs.get? .cur_privilege = some .User ∨
    s'.regs.get? .PC = (s.regs.get? .PC).map (· + 4#64)) := by
  intro wrong
  obtain ⟨t, run, priv, pc⟩ := interrupted_runs
  have u : User interrupted := by simp [User, interrupted, Std.ExtDHashMap.get?_insert]
  rcases wrong _ _ _ u run with h | h
  · cases priv.symm.trans h
  · rw [pc] at h
    simp [interrupted, Std.ExtDHashMap.get?_insert] at h

/-- The rule behind the proof refuses an instruction that writes `mtvec`. -/
theorem planted_write_mtvec (s0 : St) (v : BitVec 64) (other : s0.regs.get? .mtvec ≠ some v) :
    ¬ K s0 (writeReg .mtvec v : SailM PUnit) := by
  intro k
  have h := (k s0 (.rfl' s0)).1.regs .mtvec (by simp [fixedRegs])
  change (s0.regs.insert .mtvec v).get? .mtvec = s0.regs.get? .mtvec at h
  simp [Std.ExtDHashMap.get?_insert] at h
  exact other h.symm

end Restricted
