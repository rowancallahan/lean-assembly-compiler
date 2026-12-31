/- Concrete states that meet the hypotheses: one that traps, one that stays in User mode.
They are run by symbolic execution (the kernel cannot run a register lookup: its hash is opaque).
Neither fetches an instruction. -/
import Restricted.Theorem
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- User mode with a timer interrupt pending and enabled; `mtvec = 0x1000`. -/
def interrupted : St :=
  { (default : St) with
    regs := (∅ : Std.ExtDHashMap Register RegisterType)
      |>.insert .cur_privilege .User |>.insert .hart_state (.HART_ACTIVE ())
      |>.insert .misa 0x800000000014112F#64 |>.insert .mstatus 0x0000000A00000000#64
      |>.insert .mcountinhibit 0#32 |>.insert .minstretcfg 0#64 |>.insert .mideleg 0#64
      |>.insert .mie 0x80#64 |>.insert .mip 0x80#64 |>.insert .sig_meip 0#1
      |>.insert .sig_seip 0#1 |>.insert .medeleg 0#64 |>.insert .mtvec 0x1000#64
      |>.insert .mcause 0#64 |>.insert .mtval 0#64 |>.insert .mepc 0#64
      |>.insert .elp 0#1 |>.insert .PC 0x80000000#64 |>.insert .nextPC 0#64
      |>.insert .minstret 0#64 }

/-- User mode, the hart asleep in `wfi`, no interrupt pending. -/
def asleep : St :=
  { (default : St) with
    regs := (∅ : Std.ExtDHashMap Register RegisterType)
      |>.insert .cur_privilege .User |>.insert .hart_state (.HART_WAITING (.WAIT_WFI, 0#32))
      |>.insert .mstatus 0x0000000A00000000#64
      |>.insert .mcountinhibit 0#32 |>.insert .minstretcfg 0#64 |>.insert .misa 0#64
      |>.insert .mie 0#64 |>.insert .mip 0#64 |>.insert .sig_meip 0#1
      |>.insert .sig_seip 0#1 }

theorem user_machine : (Privilege.User == Privilege.Machine) = false := rfl
theorem user_supervisor : (Privilege.User == Privilege.Supervisor) = false := rfl

theorem cb_mstatus (v : BitVec 64) (s : St) :
    long_csr_write_callback "mstatus" "mstatush" v s = .ok () s := rfl
theorem cb_mcause (v : BitVec 64) (s : St) : csr_name_write_callback "mcause" v s = .ok () s := rfl
theorem cb_mtval (v : BitVec 64) (s : St) : csr_name_write_callback "mtval" v s = .ok () s := rfl
theorem cb_mepc (v : BitVec 64) (s : St) : csr_name_write_callback "mepc" v s = .ok () s := rfl

/-- The getters and primitives a run goes through. -/
macro "run" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := { decide := true }) [try_step, should_inc_minstret, currentlyEnabled,
    hartSupports, read_mip, external_interrupts_pending, andM, ToBool.toBool, bind, EStateM.bind,
    pure, EStateM.pure, LeanRV64D.readReg, LeanRV64D.writeReg, PreSail.readReg, PreSail.writeReg,
    get, getThe, MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, Std.ExtDHashMap.get?_insert, _get_Counterin_IR, counter_priv_filter_bit,
    _get_CountSmcntrpmf_UINH, _get_Misa_S, Sail.BitVec.extractLsb, sail_assert, PreSail.sail_assert,
    hart_is_waiting, LeanRV64D.sail_assert, LeanRV64D.SailME.run, PreSail.PreSailME.run, ExceptT.run,
    ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.pure, ExceptT.lift, liftM, monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, _get_Minterrupts_MEI, _get_Minterrupts_MSI,
    _get_Minterrupts_MTI, _get_Minterrupts_SEI, Mk_Minterrupts, _update_Minterrupts_SEI,
    _update_Minterrupts_MEI, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros,
    _get_Mstatus_MIE, _get_Mstatus_SIE, user_machine, user_supervisor, LeanRV64D.SailME.throw, PreSail.PreSailME.throw, throwThe,
    MonadExceptOf.throw, MonadExcept.throw, cb_mstatus, cb_mcause, cb_mtval, cb_mepc,
    privLevel_to_bits, _get_Mtvec_Mode, _get_Mtvec_Base, trapVectorMode_forwards,
    _get_Mcause_IsInterrupt, _get_Mcause_Cause, $ls,*])

theorem asleep_runs : ∃ t, try_step 0 false asleep = .ok true t := by
  refine ⟨?_, ?w⟩
  case w =>
    run [asleep, run_hart_waiting, shouldWakeForInterrupt]
    all_goals rfl

theorem interrupted_runs : ∃ t, try_step 0 false interrupted = .ok false t ∧
    t.regs.get? .cur_privilege = some .Machine ∧ t.regs.get? .PC = some 0x1000#64 := by
  refine ⟨?_, ?w, ?_, ?_⟩
  case w =>
    run [interrupted, run_hart_active, dispatchInterrupt, getPendingSet, findPendingInterrupt,
      handle_interrupt, trap_handler, zicfilp_preserve_elp_on_trap, reset_elp, set_next_pc,
      prepare_trap_vector, tvec_addr, track_trap, tick_pc]
    all_goals rfl
  all_goals simp (config := { decide := true }) [Std.ExtDHashMap.get?_insert]

end Restricted
