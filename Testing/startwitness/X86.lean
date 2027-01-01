/- Testing/startwitness/X86: correct and loaded starts of the x86-64 machine (Kraken, PROPOSED Spec file) exist, for every
layout that can be one. -/
import Spec.X86.Kraken
import Common

namespace StartWitness
open Proven.Top Proven.Top.Alloc
open Kraken.X64 hiding MachineState

/-! the data memory of Kraken is a map over 64-bit addresses -/

def write64 (m : DataMem) (a : Nat) : List UInt8 → DataMem
  | [] => m
  | b :: rest => (write64 m (a + 1) rest).insert (BitVec.ofNat 64 a) b

theorem key_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem write64_out (m : DataMem) : ∀ (l : List UInt8) (a x : Nat), a + l.length < 2 ^ 64 → x < 2 ^ 64 →
    (x < a ∨ a + l.length ≤ x) → (write64 m a l)[BitVec.ofNat 64 x]? = m[BitVec.ofNat 64 x]?
  | [], _, _, _, _, _ => rfl
  | b :: rest, a, x, ha, hx, h => by
    simp only [List.length_cons] at h ha
    have hne := key_ne (a := a) (b := x) (by omega) hx (by omega)
    rw [write64, Std.ExtHashMap.getElem?_insert]
    simp only [beq_iff_eq, hne, ite_false]
    exact write64_out m rest (a + 1) x (by omega) hx (by omega)

theorem write64_in (m : DataMem) : ∀ (l : List UInt8) (a i : Nat) (h : i < l.length), a + l.length < 2 ^ 64 →
    (write64 m a l)[BitVec.ofNat 64 (a + i)]? = some l[i]
  | [], _, _, h, _ => by simp at h
  | b :: rest, a, 0, _, _ => by simp [write64]
  | b :: rest, a, i + 1, h, ha => by
    simp only [List.length_cons] at h ha
    have hne := key_ne (a := a) (b := a + (i + 1)) (by omega) (by omega) (by omega)
    rw [write64, Std.ExtHashMap.getElem?_insert]
    simp only [beq_iff_eq, hne, ite_false]
    have e : a + (i + 1) = (a + 1) + i := by omega
    rw [e, write64_in m rest (a + 1) i (by omega) (by omega)]
    simp

def x86Dmem (call : Call) (input : List UInt8) : DataMem :=
  write64 (write64 (write64 ∅ call.inputAddress.toNat input) call.outputAddress.toNat (List.replicate call.outputLength 0))
    call.workAddress.toNat (List.replicate call.workLength 0)

def x86Code (pc : UInt64) (code : List UInt8) (a : UInt64) : Option UInt8 :=
  if pc.toNat ≤ a.toNat then code[a.toNat - pc.toNat]? else none

/-- the registers that the call asks for (`x86Mapping`: r15, rdi, rsi, rdx, rsp, r8, r9) -/
def x86Regs (call : Call) (inputLength : Nat) : Reg64s :=
  { r15 := call.returnAddress, rdi := call.inputAddress, rsi := inputLength.toUInt64, rdx := call.workAddress,
    rsp := call.workAddress + call.workLength.toUInt64, r8 := call.outputAddress, r9 := call.outputLength.toUInt64 }

def x86State (pc : UInt64) (call : Call) (code input : List UInt8) : X86KState :=
  { core := { data := { regs := x86Regs call input.length, dmem := x86Dmem call input }, pc := Int64.ofBitVec pc.toBitVec }
    code := x86Code pc code
    oracle := fun _ => 0
    tick := 0 }

theorem x86_start {pc : UInt64} {call : Call} {code input : List UInt8} (r : Room x86K pc call code input) :
    (x86K.observe (x86State pc call code input)).programCounter = pc ∧
      StartCorrect x86K (x86State pc call code input) call code input ∧
      LoaderMaps (machine := x86K) X86Executable X86Writable (x86State pc call code input) call code := by
  obtain ⟨⟨dio, diw, dic⟩, ⟨dow, doc⟩, dwc⟩ := apart_all r
  have top : x86K.ramEnd = 0xC0000000 := rfl
  have inc := r.inRam (pc, code.length) (by simp [Call.blocks])
  have ini := r.inRam (call.inputAddress, call.inputLength) (by simp [Call.blocks])
  have ino := r.inRam (call.outputAddress, call.outputLength) (by simp [Call.blocks])
  have inw := r.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  have il := r.inputLength
  simp only [Apart, top] at dio diw dic dow doc dwc inc ini ino inw
  have noCode : ∀ a : UInt64, (a.toNat < pc.toNat ∨ pc.toNat + code.length ≤ a.toNat) → x86Code pc code a = none := by
    intro a h
    unfold x86Code
    split
    · exact List.getElem?_eq_none (by omega)
    · rfl
  have inCode : ∀ i (h : i < code.length), x86Code pc code (pc + i.toUInt64) = some code[i] := by
    intro i h
    unfold x86Code
    rw [add_toNat (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem h]
  have din : ∀ i (h : i < input.length),
      (x86Dmem call input)[BitVec.ofNat 64 (call.inputAddress.toNat + i)]? = some input[i] := by
    intro i h
    unfold x86Dmem
    rw [write64_out _ _ _ _ (by simp; omega) (by omega) (by simp; omega),
      write64_out _ _ _ _ (by simp; omega) (by omega) (by simp; omega), write64_in _ _ _ _ h (by omega)]
  have dout : ∀ i, i < call.outputLength →
      ((x86Dmem call input)[BitVec.ofNat 64 (call.outputAddress.toNat + i)]?).isSome := by
    intro i h
    unfold x86Dmem
    rw [write64_out _ _ _ _ (by simp; omega) (by omega) (by simp; omega),
      write64_in _ _ _ _ (by simpa using h) (by simp; omega)]
    rfl
  have dwork : ∀ i, i < call.workLength →
      ((x86Dmem call input)[BitVec.ofNat 64 (call.workAddress.toNat + i)]?).isSome := by
    intro i h
    unfold x86Dmem
    rw [write64_in _ _ _ _ (by simpa using h) (by simp; omega)]
    rfl
  have key : ∀ (a : UInt64) (i : Nat), a.toNat + i < 2 ^ 64 → (a + i.toUInt64).toBitVec = BitVec.ofNat 64 (a.toNat + i) := by
    intro a i h
    apply BitVec.eq_of_toNat_eq
    rw [UInt64.toNat_toBitVec, add_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have mem : ∀ a, (x86K.observe (x86State pc call code input)).memory a =
      match x86Code pc code a with | some b => some b | none => (x86Dmem call input)[a.toBitVec]? := fun _ => rfl
  have ok : MemOk (x86K.observe (x86State pc call code input)).memory pc call code input := by
    constructor
    · intro i h; rw [mem, inCode i h]
    · intro i h
      rw [mem, noCode _ (by rw [add_toNat (by omega)]; omega), key _ _ (by omega)]
      exact din i h
    · intro i h
      rw [mem, noCode _ (by rw [add_toNat (by omega)]; omega), key _ _ (by omega)]
      exact dout i h
    · intro i h
      rw [mem, noCode _ (by rw [add_toNat (by omega)]; omega), key _ _ (by omega)]
      exact dwork i h
  have hpc : (x86K.observe (x86State pc call code input)).programCounter = pc := rfl
  refine ⟨hpc, startCorrect_of r trivial hpc ok rfl rfl rfl rfl rfl rfl rfl, ?_, ?_⟩
  · intro address lo hi
    rw [hpc] at lo hi
    have h : (UInt64.ofNat address).toNat = address := by rw [UInt64.toNat_ofNat']; omega
    show (x86Code pc code (UInt64.ofNat address)).isSome
    unfold x86Code
    rw [h, ite_eq_left lo, List.getElem?_eq_getElem (by omega)]
    rfl
  · intro address h
    have lt : address < 2 ^ 64 := by omega
    have e : (UInt64.ofNat address).toNat = address := by rw [UInt64.toNat_ofNat']; omega
    refine ⟨?_, noCode _ (by rw [e]; omega)⟩
    show ((x86Dmem call input)[BitVec.ofNat 64 address]?).isSome
    rcases h with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · have := din (address - call.inputAddress.toNat) (by omega)
      rw [show call.inputAddress.toNat + (address - call.inputAddress.toNat) = address by omega] at this
      rw [this]; rfl
    · have := dout (address - call.outputAddress.toNat) (by omega)
      rwa [show call.outputAddress.toNat + (address - call.outputAddress.toNat) = address by omega] at this
    · have := dwork (address - call.workAddress.toNat) (by omega)
      rwa [show call.workAddress.toNat + (address - call.workAddress.toNat) = address by omega] at this

/-- **a correct and loaded start of the x86-64 machine exists exactly if the blocks are where they may be** -/
theorem x86_start_iff (pc : UInt64) (call : Call) (code input : List UInt8) :
    (∃ s : x86K.State, (x86K.observe s).programCounter = pc ∧ StartCorrect x86K s call code input ∧
      LoaderMaps (machine := x86K) X86Executable X86Writable s call code) ↔ Room x86K pc call code input := by
  constructor
  · rintro ⟨s, hpc, h, -⟩
    exact hpc ▸ room_of h
  · exact fun r => ⟨_, x86_start r⟩

/-- **every code, input, output length and work length that fit into the RAM window (1 GiB) have one** -/
theorem x86_start_exists (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 30) code input outputLength workLength) :
    ∃ (s : x86K.State) (call : Call), StartCorrect x86K s call code input ∧
      LoaderMaps (machine := x86K) X86Executable X86Writable s call code ∧
      call.outputLength = outputLength ∧ call.workLength = workLength := by
  have r : Room x86K _ _ code input := layout_room (machine := x86K) (code := code) (input := input)
    (outputLength := outputLength) (workLength := workLength) rfl (by show (0xC0000000 : Nat) ≤ 2 ^ 63; omega) small (show x86K.returnAlignment ∣ 4 from ⟨4, rfl⟩)
    (by show Fits (0xC0000000 - 0x80000000) _ _ _ _; exact fit)
  exact ⟨_, _, (x86_start r).2.1, (x86_start r).2.2, rfl, rfl⟩

/-- `s` with the code bytes `ins` at `r` -/
def x86Put (s : X86KState) (r : UInt64) (ins : List UInt8) : X86KState :=
  { s with code := fun a => if r.toNat ≤ a.toNat ∧ a.toNat < r.toNat + 4 then ins[a.toNat - r.toNat]? else s.code a }

/-- **for every four bytes `ins`: a loaded start with `ins` at the return address** -/
theorem x86_return_exists (code input ins : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 30) code input outputLength workLength) (len : ins.length = 4) :
    ∃ (s : x86K.State) (call : Call), StartCorrect x86K s call code input ∧ LoaderMaps (machine := x86K) X86Executable X86Writable s call code ∧
      readMemory (x86K.observe s) call.returnAddress 4 = some ins ∧ call.outputLength = outputLength ∧ call.workLength = workLength := by
  have hr : x86K.ramEnd ≤ 2 ^ 63 := by show (0xC0000000 : Nat) ≤ 2 ^ 63; omega
  have fit' : Fits (x86K.ramEnd - x86K.ramStart) code input outputLength workLength := by show Fits (0xC0000000 - 0x80000000) _ _ _ _; exact fit
  have r : Room x86K _ _ code input := layout_room (machine := x86K) rfl hr small (show x86K.returnAlignment ∣ 4 from ⟨4, rfl⟩) fit'
  obtain ⟨hpc, sc, hl⟩ := x86_start r
  have free := layout_free (machine := x86K) (input := input) rfl hr fit'
  have top := r.returnInRam.2
  generalize (layout input code.length outputLength workLength).1 = pc at *
  have o1 : (layout input code.length outputLength workLength).2.outputLength = outputLength := rfl
  have o2 : (layout input code.length outputLength workLength).2.workLength = workLength := rfl
  generalize (layout input code.length outputLength workLength).2 = call at *
  have T : x86K.ramEnd = 0xC0000000 := rfl
  have w := returns_of (M := x86K) (t := x86Put (x86State pc call code input) call.returnAddress ins) hr sc (by rw [hpc]; exact free) len trivial rfl rfl
    (fun i hi => by
      show (match (if _ then _ else _ : Option UInt8) with | some b => some b | none => _) = _
      rw [add_toNat (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi])
    (fun a ha => by
      show (match (if _ then _ else _ : Option UInt8) with | some b => some b | none => _) = _
      rw [ite_eq_right (by omega)]; rfl)
  refine ⟨_, _, w.1, ⟨fun a lo hi => ?_, fun a h => ⟨(hl.2 a h).1, ?_⟩⟩, w.2, o1, o2⟩
  all_goals
    simp only [Free, Call.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Apart] at free
    obtain ⟨f1, f2, f3, f4⟩ := free
    have R := r.inRam; simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at R
    obtain ⟨g1, g2, g3, g4⟩ := R
  · change pc.toNat ≤ a at lo; change a < pc.toNat + code.length at hi
    have e : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat']; omega
    show (if _ then _ else _ : Option UInt8).isSome
    rw [e, ite_eq_right (by omega)]; exact hl.1 a (by rw [hpc]; exact lo) (by rw [hpc]; exact hi)
  · have e : (UInt64.ofNat a).toNat = a := by rw [UInt64.toNat_ofNat']; omega
    show (if _ then _ else _ : Option UInt8) = none
    rw [e, ite_eq_right (by omega)]; exact (hl.2 a h).2

/-- one of them: an instruction that does nothing (`nop`) is the caller's next one -/
theorem x86_return_nop (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput) (fit : Fits (2 ^ 30) code input outputLength workLength) :
    ∃ (s : x86K.State) (call : Call), StartCorrect x86K s call code input ∧ LoaderMaps (machine := x86K) X86Executable X86Writable s call code ∧
      readMemory (x86K.observe s) call.returnAddress 4 = some [0x90, 0x90, 0x90, 0x90] ∧ call.outputLength = outputLength ∧ call.workLength = workLength :=
  x86_return_exists code input _ outputLength workLength small fit rfl

/-- **a return address that is odd**: a correct and loaded start (code at 0x80000000, return to 0x80004001) -/
theorem x86_start_odd : ∃ (s : x86K.State) (call : Call), call.returnAddress.toNat % 2 = 1 ∧
    StartCorrect x86K s call [0xC3] [0] ∧ LoaderMaps (machine := x86K) X86Executable X86Writable s call [0xC3] := by
  have r : Room x86K 0x80000000 ⟨0x80004001, 0x80001000, 1, 0x80002000, 16, 0x80003000, 8⟩ [0xC3] [0] := by
    constructor
    case inRam => simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false]; rintro b (h | h | h | h) <;> subst h <;> decide
    case disjoint => unfold Call.blocks Apart; decide
    case returnOutside => simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false]; unfold Outside; rintro b (h | h | h | h) <;> subst h <;> decide
    case returnOutsideCode => unfold Apart; decide
    case returnAligned => exact Nat.mod_one _
    all_goals first | rfl | decide
  exact ⟨_, _, by decide, (x86_start r).2.1, (x86_start r).2.2⟩

#print axioms x86_start_odd
#print axioms x86_start_iff
#print axioms x86_start_exists
#print axioms x86_return_exists
#print axioms x86_return_nop
end StartWitness
