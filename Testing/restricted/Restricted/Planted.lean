/- Planted mistakes: wrong versions of the statements, each shown to be false. -/
import Restricted.Box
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
theorem planted_write_mtvec [Scope] (s0 : St) (v : BitVec 64) (other : s0.regs.get? .mtvec ≠ some v) :
    ¬ K s0 (writeReg .mtvec v : SailM PUnit) := by
  intro k
  have h := (k.1 s0 (.rfl' s0)).1.regs .mtvec (by simp [fixedRegs])
  change (s0.regs.insert .mtvec v).get? .mtvec = s0.regs.get? .mtvec at h
  simp [Std.ExtDHashMap.get?_insert] at h
  exact other h.symm

/-- WRONG, statement 3 too strong: a step from User mode writes no byte at all. -/
theorem planted_no_write : ¬ (∀ (s s' : St) (b : Bool), User s → try_step 0 false s = .ok b s' →
    ∀ x : Nat, s'.mem[x]? = s.mem[x]?) := by
  intro wrong
  have r := machine_ready 0xFE113C23#32 0#64 .User closedCfg closedAdr
  obtain ⟨t, run, _, _, byte⟩ := run_store_open _ r
  have h := wrong _ _ _ r.cur_privilege run 0x80000FF8
  rw [byte] at h
  simp [machine, Std.ExtHashMap.getElem?_insert] at h

/-- WRONG, statement 3 without the region hypothesis: everything is open here, and the store lands
above the code page. -/
theorem planted_no_region : ¬ (∀ (s s' : St) (b : Bool), User s → try_step 0 false s = .ok b s' →
    ∀ x : Nat, x < 0x80000000 ∨ 0x80001000 ≤ x → s'.mem[x]? = s.mem[x]?) := by
  intro wrong
  have r := machine_ready 0x00113423#32 0#64 .User openCfg openAdr
  obtain ⟨t, run, byte⟩ := run_store_above _ r
  have h := wrong _ _ _ r.cur_privilege run 0x80001008 (by omega)
  rw [byte] at h
  simp [machine, Std.ExtHashMap.getElem?_insert] at h

/-- WRONG, statement 3 with one PMP entry wrong: entry 1 grants everything. -/
theorem planted_wrong_entry : ¬ (∀ (s s' : St) (b : Bool), User s →
    s.regs.get? .pmpcfg_n = some wrongCfg → s.regs.get? .pmpaddr_n = some closedAdr →
    try_step 0 false s = .ok b s' →
    ∀ x : Nat, x < 0x80000000 ∨ 0x80001000 ≤ x → s'.mem[x]? = s.mem[x]?) := by
  intro wrong
  have r := machine_ready 0x00113423#32 0#64 .User wrongCfg closedAdr
  obtain ⟨t, run, byte⟩ := run_store_wrong_entry _ r
  have h := wrong _ _ _ r.cur_privilege r.pmpcfg_n r.pmpaddr_n run 0x80001008 (by omega)
  rw [byte] at h
  simp [machine, Std.ExtHashMap.getElem?_insert] at h

/-- WRONG, the device statement without `DevicesOutside`: everything is open, and a User `sd`
sets the timer. -/
theorem planted_no_away : ¬ (∀ (s s' : St) (b : Bool), User s → try_step 0 false s = .ok b s' →
    DevKept s s') := by
  intro wrong
  have r := machine_ready 0x00113023#32 0#64 .User openCfg openAdr 0x2004000#64
  have now : (machine 0x00113023#32 0#64 .User openCfg openAdr 0x2004000#64).regs.get? .mtime
      = some 0#64 := by simp [machine, Std.ExtDHashMap.get?_insert]
  have old : (machine 0x00113023#32 0#64 .User openCfg openAdr 0x2004000#64).regs.get? .mtimecmp
      = some 5#64 := by simp [machine, Std.ExtDHashMap.get?_insert]
  obtain ⟨t, run, new⟩ := run_store_timer _ r now old
  have := (new.symm.trans (wrong _ _ _ r.cur_privilege run .mtimecmp (by simp [devRegs]))).trans old
  simp at this

end Restricted
