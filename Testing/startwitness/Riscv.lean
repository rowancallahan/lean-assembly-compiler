/- Testing/startwitness/Riscv: correct starts of the Sail RISC-V machine exist, for every layout that can be one. -/
import Spec.RiscvMachine
import Common

namespace StartWitness
open Proven Proven.Top Proven.Top.Alloc
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

def pma : PMA := { (default : PMA) with executable := true, readable := true, writable := true }

/-- the registers of a start: `Cfg`'s control state, `pc`, the integer registers `x`; the other registers it asks for: any -/
def rvRegs (pc : BitVec 64) (x : Nat → BitVec 64) : Std.ExtDHashMap Register RegisterType :=
  (∅ : Std.ExtDHashMap Register RegisterType)
  |>.insert .cur_privilege Privilege.Machine
  |>.insert .hart_state (HartState.HART_ACTIVE ())
  |>.insert .misa 0x800000000014112F#64
  |>.insert .mstatus 0x0000000A00000000#64
  |>.insert .mcountinhibit 0#32
  |>.insert .minstretcfg 0#64
  |>.insert .pmpcfg_n (Vector.replicate 64 0#8)
  |>.insert .htif_tohost_base none
  |>.insert .elp 0#1
  |>.insert .mseccfg 0#64
  |>.insert .pma_regions [⟨0x80000000#64, 0x80000000#64, pma, false⟩]
  |>.insert .mideleg 0#64
  |>.insert .mip 0#64
  |>.insert .mie 0#64
  |>.insert .sig_meip 0#1
  |>.insert .sig_seip 0#1
  |>.insert .pmpaddr_n (Vector.replicate 64 0#64)
  |>.insert .minstret 0#64
  |>.insert .PC pc
  |>.insert .x1 (x 1) |>.insert .x2 (x 2) |>.insert .x3 (x 3) |>.insert .x4 (x 4) |>.insert .x5 (x 5)
  |>.insert .x6 (x 6) |>.insert .x7 (x 7) |>.insert .x8 (x 8) |>.insert .x9 (x 9) |>.insert .x10 (x 10)
  |>.insert .x11 (x 11) |>.insert .x12 (x 12) |>.insert .x13 (x 13) |>.insert .x14 (x 14) |>.insert .x15 (x 15)
  |>.insert .x16 (x 16) |>.insert .x17 (x 17) |>.insert .x18 (x 18) |>.insert .x19 (x 19) |>.insert .x20 (x 20)
  |>.insert .x21 (x 21) |>.insert .x22 (x 22) |>.insert .x23 (x 23) |>.insert .x24 (x 24) |>.insert .x25 (x 25)
  |>.insert .x26 (x 26) |>.insert .x27 (x 27) |>.insert .x28 (x 28) |>.insert .x29 (x 29) |>.insert .x30 (x 30)
  |>.insert .x31 (x 31)

/-- the integer registers that the call asks for (`riscvMapping`) -/
def rvX (call : Call) (inputLength : Nat) (n : Nat) : BitVec 64 :=
  UInt64.toBitVec <|
    if n = 1 then call.returnAddress else if n = 10 then call.inputAddress else if n = 11 then inputLength.toUInt64
    else if n = 12 then call.workAddress else if n = 2 then call.workAddress + call.workLength.toUInt64
    else if n = 13 then call.outputAddress else if n = 14 then call.outputLength.toUInt64 else 0

def rvState (pc : UInt64) (call : Call) (code input : List UInt8) : St :=
  { (default : St) with regs := rvRegs pc.toBitVec (rvX call input.length), mem := startMem pc call code input }

theorem rv_cfg (pc : UInt64) (call : Call) (code input : List UInt8) : Cfg (rvState pc call code input) := by
  constructor
  case pma =>
    refine ⟨pma, false, ?_, rfl, rfl, rfl⟩
    simp [rvState, rvRegs, Std.ExtDHashMap.get?_insert]
  case present =>
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [Std.ExtDHashMap.contains_eq_isSome_get?]
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [rvState, rvRegs, Std.ExtDHashMap.get?_insert]
  all_goals simp [rvState, rvRegs, Std.ExtDHashMap.get?_insert]

theorem rv_startCorrect {pc : UInt64} {call : Call} {code input : List UInt8} (r : Room riscv pc call code input) :
    (riscv.observe (rvState pc call code input)).programCounter = pc ∧
      StartCorrect riscv (rvState pc call code input) call code input := by
  have hpc : (riscv.observe (rvState pc call code input)).programCounter = pc := by
    show (riscvObserve (rvState pc call code input)).programCounter = pc
    simp [riscvObserve, rvState, rvRegs, Std.ExtDHashMap.get?_insert]
  refine ⟨hpc, startCorrect_of r (rv_cfg ..) hpc (startMem_ok r (by show (0x100000000 : Nat) ≤ 2 ^ 63; omega) (fun _ => rfl))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    show (riscvObserve (rvState pc call code input)).register _ = _
    simp [riscvObserve, riscvRegister, riscv, riscvMapping, rvState, rvRegs, rvX, Std.ExtDHashMap.get?_insert]

/-- **a correct start of the Sail RISC-V machine exists exactly if the blocks are where they may be** -/
theorem riscv_start_iff (pc : UInt64) (call : Call) (code input : List UInt8) :
    (∃ s : riscv.State, (riscv.observe s).programCounter = pc ∧ StartCorrect riscv s call code input) ↔
      Room riscv pc call code input := by
  constructor
  · rintro ⟨s, hpc, h⟩
    exact hpc ▸ room_of (by show (0x100000000 : Nat) ≤ 2 ^ 63; omega) h
  · exact fun r => ⟨_, rv_startCorrect r⟩

/-- **every code, input, output length and work length that fit into the RAM (2 GiB) have a correct start** -/
theorem riscv_start_exists (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 31) code input outputLength workLength) :
    ∃ (s : riscv.State) (call : Call), StartCorrect riscv s call code input ∧
      call.outputLength = outputLength ∧ call.workLength = workLength := by
  have r : Room riscv _ _ code input := layout_room (machine := riscv) (code := code) (input := input)
    (outputLength := outputLength) (workLength := workLength) rfl (by show (0x100000000 : Nat) ≤ 2 ^ 63; omega) small
    (by show Fits (0x100000000 - 0x80000000) _ _ _ _; exact fit)
  exact ⟨_, _, (rv_startCorrect r).2, rfl, rfl⟩

#print axioms riscv_start_iff
#print axioms riscv_start_exists
end StartWitness
