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
    exact hpc ▸ room_of h
  · exact fun r => ⟨_, rv_startCorrect r⟩

/-- **every code, input, output length and work length that fit into the RAM (2 GiB) have a correct start** -/
theorem riscv_start_exists (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 31) code input outputLength workLength) :
    ∃ (s : riscv.State) (call : Call), StartCorrect riscv s call code input ∧
      call.outputLength = outputLength ∧ call.workLength = workLength := by
  have r : Room riscv _ _ code input := layout_room (machine := riscv) (code := code) (input := input)
    (outputLength := outputLength) (workLength := workLength) rfl (by show (0x100000000 : Nat) ≤ 2 ^ 63; omega) small (show riscv.returnAlignment ∣ 4 from ⟨2, rfl⟩)
    (by show Fits (0x100000000 - 0x80000000) _ _ _ _; exact fit)
  exact ⟨_, _, (rv_startCorrect r).2, rfl, rfl⟩

/-- `s` with the bytes `ins` at `a` -/
def rvPut (s : St) (a : Nat) (ins : List UInt8) : St := { s with mem := write s.mem a ins }

/-- **for every four bytes `ins` and every even `shift` up to 4: a start with `ins` at the return address, which is `0x80000000 + shift`** -/
theorem riscv_return_at (shift : Nat) (near : shift ≤ 4) (even : 2 ∣ shift) (code input ins : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 31) code input outputLength workLength) (len : ins.length = 4) :
    ∃ (s : riscv.State) (call : Call), StartCorrect riscv s call code input ∧ readMemory (riscv.observe s) call.returnAddress 4 = some ins ∧ call.returnAddress = UInt64.ofNat (0x80000000 + shift) ∧
      call.outputLength = outputLength ∧ call.workLength = workLength := by
  have hr : riscv.ramEnd ≤ 2 ^ 63 := by show (0x100000000 : Nat) ≤ 2 ^ 63; omega
  have fit' : Fits (riscv.ramEnd - riscv.ramStart) code input outputLength workLength := by show Fits (0x100000000 - 0x80000000) _ _ _ _; exact fit
  have r : Room riscv _ _ code input := layoutAt_room (machine := riscv) near rfl hr small (show 2 ∣ 0x80000000 + shift from Nat.dvd_add (by decide) even) fit'
  have sc := rv_startCorrect r
  have top := r.returnInRam.2
  have T : riscv.ramEnd = 0x100000000 := rfl
  have w := returns_of (M := riscv) (t := rvPut (rvState (layoutAt shift input code.length outputLength workLength).1 (layoutAt shift input code.length outputLength workLength).2 code input) (layoutAt shift input code.length outputLength workLength).2.returnAddress.toNat ins)
    hr sc.2 (by rw [sc.1]; exact layoutAt_free (machine := riscv) near rfl hr fit') len
    (by have c := sc.2.configured; exact { c with }) rfl rfl
    (fun i hi => by
      show ((write _ _ ins)[UInt64.toNat _]?).map UInt8.ofBitVec = _
      rw [add_toNat (by omega), write_in _ _ _ i hi]; simp)
    (fun a ha => by
      show ((write _ _ ins)[UInt64.toNat _]?).map UInt8.ofBitVec = _
      rw [write_out _ _ _ _ (by omega)]; rfl)
  exact ⟨_, _, w.1, w.2, rfl, rfl, rfl⟩

theorem riscv_return_exists (code input ins : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 31) code input outputLength workLength) (len : ins.length = 4) :
    ∃ (s : riscv.State) (call : Call), StartCorrect riscv s call code input ∧ readMemory (riscv.observe s) call.returnAddress 4 = some ins ∧
      call.outputLength = outputLength ∧ call.workLength = workLength :=
  let ⟨s, call, h, at_, _, sizes⟩ := riscv_return_at 0 (by decide) (by decide) code input ins outputLength workLength small fit len
  ⟨s, call, h, at_, sizes⟩

/-- **the caller may use compressed instructions: a start whose return address is 2 mod 4, with one of two bytes (`c.nop`) there, twice** -/
theorem riscv_return_two (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput) (fit : Fits (2 ^ 31) code input outputLength workLength) :
    ∃ (s : riscv.State) (call : Call), StartCorrect riscv s call code input ∧ readMemory (riscv.observe s) call.returnAddress 4 = some [1, 0, 1, 0] ∧ call.returnAddress.toNat % 4 = 2 ∧
      call.outputLength = outputLength ∧ call.workLength = workLength :=
  let ⟨s, call, h, at_, two, sizes⟩ := riscv_return_at 2 (by decide) (by decide) code input _ outputLength workLength small fit rfl
  ⟨s, call, h, at_, by rw [two]; decide, sizes⟩

/-- PLANTED: a start with an odd return address is not correct (`jalr` clears that bit: the run would arrive one byte before) -/
theorem riscv_odd_refused {s : riscv.State} {call : Call} {code input : List UInt8} (odd : call.returnAddress.toNat % 2 = 1) : ¬ StartCorrect riscv s call code input :=
  fun h => absurd (odd.symm.trans h.returnAligned) (by decide)

/-- one of them: an instruction that does nothing (`nop`) is the caller's next one -/
theorem riscv_return_nop (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput) (fit : Fits (2 ^ 31) code input outputLength workLength) :
    ∃ (s : riscv.State) (call : Call), StartCorrect riscv s call code input ∧ readMemory (riscv.observe s) call.returnAddress 4 = some [0x13, 0, 0, 0] ∧
      call.outputLength = outputLength ∧ call.workLength = workLength :=
  riscv_return_exists code input _ outputLength workLength small fit rfl

#print axioms riscv_start_iff
#print axioms riscv_start_exists
#print axioms riscv_return_exists
#print axioms riscv_return_nop
#print axioms riscv_return_two
#print axioms riscv_odd_refused
end StartWitness
