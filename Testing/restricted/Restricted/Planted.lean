/- Planted mistakes: wrong versions of the statements, each shown to be false. -/
import Restricted.Instr
import Restricted.Witness
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- WRONG, statement 1 without the trap cases: a step from User mode ends in User mode. -/
theorem planted_no_trap : ¬ (∀ (s s' : St) (b : Bool), User s → try_step 0 false s = .ok b s' →
    s'.regs.get? .cur_privilege = some .User) := by
  intro wrong
  have r := machine_ready 0x00000073#32 0#64 .User openCfg openAdr
  obtain ⟨t, run, priv, _⟩ := run_ecall _ r
  cases priv.symm.trans (wrong _ _ _ r.user run)

/-- WRONG, statement 1 without the User hypothesis: no step changes mtvec. -/
theorem planted_mtvec_changes : ¬ (∀ (s s' : St) (b : Bool), try_step 0 false s = .ok b s' →
    s'.regs.get? .mtvec = s.regs.get? .mtvec) := by
  intro wrong
  have r := machine_ready 0x30511073#32 0#64 .Machine openCfg openAdr
  obtain ⟨t, run, new⟩ := run_csrw_mtvec _ r
  have := (new.symm.trans (wrong _ _ _ run)).trans r.mtvec
  simp at this

/-- WRONG, statement 2 with mepc kept also when there is a trap. -/
theorem planted_mepc_kept : ¬ (∀ (s s' : St) (b : Bool), User s → try_step 0 false s = .ok b s' →
    s'.regs.get? .mepc = s.regs.get? .mepc) := by
  intro wrong
  have r := machine_ready 0x00000073#32 0#64 .User openCfg openAdr
  obtain ⟨t, run, saved⟩ := run_ecall_mepc _ r
  have := (saved.symm.trans (wrong _ _ _ r.user run)).trans r.mepc
  simp at this

/-- The rule behind the proof refuses an instruction that writes `mtvec`. -/
theorem planted_write_mtvec (s0 : St) (v : BitVec 64) (other : s0.regs.get? .mtvec ≠ some v) :
    ¬ K s0 (writeReg .mtvec v : SailM PUnit) := by
  intro k
  have h := (k s0 (.rfl' s0)).1.regs .mtvec (by simp [fixedRegs])
  change (s0.regs.insert .mtvec v).get? .mtvec = s0.regs.get? .mtvec at h
  simp [Std.ExtDHashMap.get?_insert] at h
  exact other h.symm

end Restricted
