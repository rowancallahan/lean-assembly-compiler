/- Halting on the Sail ARM model: at a 4-aligned `VaOK` PC whose first byte is absent from Sail's memory map, the
instruction fetch's `readByte` throws `OutOfMemoryRange` (a Sail `Error`, not a `.User` exception). The model's
`sailTryCatch`es only catch `.User`, so `step_model` ends in `.error`. Mirrors `memread_ok`/`fetch_ok`/`ie_ok`/`step_ok`.
Checked by S5 (4.35.0-rc3, armv9-lean build): std axioms. -/
import Arm.Step
open Armv9 Armv9.Functions Sail Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.all false
set_option pp.deepTerms false
set_option pp.maxSteps 3000

namespace ArmProof

theorem readBytes4_none {s : St} {a : Nat} (h : s.mem.get? a = none) :
    (PreSail.readBytes 4 a : PreSailM RegisterType trivialChoiceSource exception _) s =
      .error (.OutOfMemoryRange a) s := by
  simp only [PreSail.readBytes, PreSail.readByte, bind, pure, EStateM.bind, EStateM.pure, get, getThe,
    MonadStateOf.get, EStateM.get, h]
  rfl

section
variable {s : St} (hc : Pins s.regs)
include hc

theorem memread_none (va : BitVec 64) (hva : VaOK va.toNat) (hal : va.toNat % 4 = 0) (hn : s.mem.get? va.toNat = none) :
    AArch64_MemSingle_read va 4 accIF true s =
      .error (.OutOfMemoryRange va.toNat) { s with regs := s.regs.insert .InGuardedPage false } := by
  obtain ⟨r, hr, h1, h2, h3⟩ := tr_ok hc va hva.1
  have := aligned4 va hal; have := dev_ne va hva; have := setw56 va hva; have := u_PhysMemRetStatus
  have := readBytes4_none (s := { s with regs := s.regs.insert .InGuardedPage false }) hn
  have : accIF.tagchecked = false := rfl; have : accIF.exclusive = false := rfl
  pins
  simp only [AArch64_MemSingle_read, AArch64_MemSingle_read__1, IsFault, IsFault__2, PhysMemRead]
  simp only [choice_unit] at *
  esimp
  simp only [ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read, read_request, CreatePhysMemRetStatus] at *
  esimp

theorem fetch_none (pc : BitVec 64) (hpc : s.regs.get? ._PC = some pc) (hlt : VaOK pc.toNat)
    (hal : pc.toNat % 4 = 0) (hn : s.mem.get? pc.toNat = none) (x : BitVec 64) :
    __FetchInstr x s = .error (.OutOfMemoryRange pc.toNat)
      { s with regs := ((s.regs.insert .BTypeCompatible false).insert .__InstructionStep false).insert .InGuardedPage false } := by
  have := ifetch_ok hc; have := u_InstrEnc; have := u_ExceptionRecord; have := u_int
  have : BitVec.setWidth 2 pc = 0#2 := by apply BitVec.eq_of_toNat_eq; simp; omega
  have hc1 : Pins (s.regs.insert .BTypeCompatible false) := (pins_insert _ rfl).2 hc
  have := sstep_ok (s := { s with regs := s.regs.insert .BTypeCompatible false }) hc1
  have hc2 : Pins ((s.regs.insert .BTypeCompatible false).insert .__InstructionStep false) := (pins_insert _ rfl).2 hc1
  have := memread_none (s := { s with regs := (s.regs.insert .BTypeCompatible false).insert .__InstructionStep false }) hc2 pc hlt hal hn
  pins
  simp only [__FetchInstr, SetBTypeCompatible, AArch64_CheckPCAlignment, ThisInstrAddr, PC_read, AArch64_CheckIllegalState, choice_unit] at *
  esimp

/-- the registers `__InstructionExecute` has written when its fetch fails -/
def failRegs (m : Regs) : Regs :=
  ((((m.insert .ShouldAdvanceIT false).insert .ShouldAdvanceSS true).insert .BTypeCompatible false).insert
    .__InstructionStep false).insert .InGuardedPage false

/-- `__InstructionExecute` at an absent PC: the fetch's `OutOfMemoryRange` passes through the `sailTryCatch`
(which only handles `.User` exceptions); the state is the one `ie_ok` reaches before decode -/
theorem ie_none (pc : BitVec 64) (hpc : s.regs.get? ._PC = some pc) (hlt : VaOK pc.toNat)
    (hal : pc.toNat % 4 = 0) (hn : s.mem.get? pc.toNat = none) :
    __InstructionExecute () s = .error (.OutOfMemoryRange pc.toNat) { s with regs := failRegs s.regs } := by
  have hc1 : Pins ((s.regs.insert .ShouldAdvanceIT false).insert .ShouldAdvanceSS true) :=
    (pins_insert _ rfl).2 ((pins_insert _ rfl).2 hc)
  have hf := fetch_none (s := { s with regs := (s.regs.insert .ShouldAdvanceIT false).insert .ShouldAdvanceSS true })
    hc1 pc (by simpa [Std.ExtDHashMap.get?_insert] using hpc) hlt hal hn pc
  simp only [choice_unit] at hf
  have := @halted_ok; have hi := @insert_self; have := u_InstrEnc; pins
  simp only [__InstructionExecute, EDSCR_write, EDSCR_read, _update_EDSCR_Type_PipeAdv, edscrV, ThisInstrAddr, failRegs]
  gsimp
  rfl

/-- **no step at an absent PC**: the whole `step_model` fails -/
theorem step_none (pc : BitVec 64) (hpc : s.regs.get? ._PC = some pc) (hlt : VaOK pc.toNat)
    (hal : pc.toNat % 4 = 0) (hn : s.mem.get? pc.toNat = none) {b : BranchType}
    (hb : s.regs.get? .Branchtypetaken = some b) (hbr : (b == .BranchType_RESET) = false) :
    stepModel s = .error (.OutOfMemoryRange pc.toNat) { s with regs := failRegs (s.regs.insert .SEE (-1 : Int)) } := by
  have hc0 : Pins (s.regs.insert .SEE (-1 : Int)) := (pins_insert _ rfl).2 hc
  have hie := ie_none (s := { s with regs := s.regs.insert .SEE (-1 : Int) }) hc0 pc
    (by simpa [Std.ExtDHashMap.get?_insert] using hpc) hlt hal hn
  have := halted_ok (s := { s with regs := s.regs.insert .SEE (-1 : Int) }) hc0
  have := take_ok (s := { s with regs := s.regs.insert .SEE (-1 : Int) }) hc0; have := u_InterruptReq
  simp only [choice_unit] at *
  simp only [stepModel, __TopLevel]
  esimp
  rfl

end
end ArmProof
