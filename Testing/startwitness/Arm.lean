/- Testing/startwitness/Arm: correct and loaded starts of the AArch64 machine (DeepMind's model) exist, for every layout
that can be one.  Memory permissions are per byte in this model. -/
import Spec.ARM.DeepMind
import Common

namespace StartWitness
open Proven.Top Proven.Top.Alloc Arm64

def rx : Perm := { r := true, w := false, x := true }
def rw : Perm := { r := true, w := true, x := false }

/-- the loader: the code is read-execute, every other byte of `startMem` read-write, the rest is unmapped -/
def armMem (pc : UInt64) (call : Call) (code input : List UInt8) : Memory :=
  ⟨fun a => ((startMem pc call code input)[a.toNat]?).map fun b =>
    (some (if pc.toNat ≤ a.toNat ∧ a.toNat < pc.toNat + code.length then rx else rw), b)⟩

/-- the registers that the call asks for (`armMapping`: x30, x0, x1, x2, x4, x3, x14) -/
def armX (call : Call) (inputLength : Nat) (i : BitVec 5) : BitVec 64 :=
  UInt64.toBitVec <|
    if i = 30 then call.returnAddress else if i = 0 then call.inputAddress else if i = 1 then inputLength.toUInt64
    else if i = 2 then call.workAddress else if i = 4 then call.workAddress + call.workLength.toUInt64
    else if i = 3 then call.outputAddress else if i = 14 then call.outputLength.toUInt64 else 0

def armState (pc : UInt64) (call : Call) (code input : List UInt8) : Arm64.State :=
  { regs := { regs := armX call input.length }, pc := pc.toBitVec, mem := armMem pc call code input, status := .Running }

theorem arm_observe_memory (pc : UInt64) (call : Call) (code input : List UInt8) (a : UInt64) :
    (armDM.observe (armState pc call code input)).memory a =
      ((startMem pc call code input)[a.toNat]?).map UInt8.ofBitVec := by
  show (armDMObserve (armState pc call code input)).memory a = _
  simp only [armDMObserve, armState, armMem, Memory.perm, Memory.read8, UInt64.toNat_toBitVec]
  cases (startMem pc call code input)[a.toNat]? <;> simp

theorem arm_start {pc : UInt64} {call : Call} {code input : List UInt8} (r : Room armDM pc call code input) :
    (armDM.observe (armState pc call code input)).programCounter = pc ∧
      StartCorrect armDM (armState pc call code input) call code input ∧
      LoaderMaps (machine := armDM) ArmDMExecutable ArmDMWritable (armState pc call code input) call code := by
  have top : armDM.ramEnd = 0xC0000000 := rfl
  have ok := startMem_ok r (by show (0xC0000000 : Nat) ≤ 2 ^ 63; omega) (arm_observe_memory pc call code input)
  have hpc : (armDM.observe (armState pc call code input)).programCounter = pc := rfl
  refine ⟨hpc, startCorrect_of r rfl hpc ok rfl rfl rfl rfl rfl rfl rfl, ?_⟩
  obtain ⟨⟨dio, diw, dic⟩, ⟨dow, doc⟩, dwc⟩ := apart_all r
  have inc := r.inRam (pc, code.length) (by simp [Call.blocks])
  have ini := r.inRam (call.inputAddress, call.inputLength) (by simp [Call.blocks])
  have ino := r.inRam (call.outputAddress, call.outputLength) (by simp [Call.blocks])
  have inw := r.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  have il := r.inputLength
  simp only [Apart, top] at dic doc dwc inc ini ino inw
  have nat : ∀ address : Nat, address < 2 ^ 64 → (BitVec.ofNat 64 address).toNat = address := fun a h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  /- a byte that the machine shows is in `startMem` -/
  have there : ∀ (a : UInt64) (i : Nat), a.toNat + i < 2 ^ 64 →
      ((armDM.observe (armState pc call code input)).memory (a + i.toUInt64)).isSome →
      ∃ b, (startMem pc call code input)[a.toNat + i]? = some b := by
    intro a i h s
    rw [arm_observe_memory, add_toNat h, Option.isSome_map] at s
    exact Option.isSome_iff_exists.1 s
  constructor
  · intro address lo hi
    rw [hpc] at lo hi
    have lt : address < 2 ^ 64 := by omega
    obtain ⟨b, hb⟩ := there pc (address - pc.toNat) (by omega) (by rw [ok.code _ (by omega)]; rfl)
    rw [show pc.toNat + (address - pc.toNat) = address by omega] at hb
    have c : pc.toNat ≤ address ∧ address < pc.toNat + code.length := ⟨lo, hi⟩
    simp [ArmDMExecutable, Memory.canExec, Memory.allPerm, Memory.perm, armState, armMem, nat _ lt, hb, c, rx,
      Perm.rwx]
  · intro address h
    have lt : address < 2 ^ 64 := by omega
    have c : ¬ (pc.toNat ≤ address ∧ address < pc.toNat + code.length) := by omega
    have hb : ∃ b, (startMem pc call code input)[address]? = some b := by
      rcases h with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
      · have := there call.inputAddress (address - call.inputAddress.toNat) (by omega)
          (by rw [ok.input _ (by omega)]; rfl)
        rwa [show call.inputAddress.toNat + (address - call.inputAddress.toNat) = address by omega] at this
      · have := there call.outputAddress (address - call.outputAddress.toNat) (by omega) (ok.output _ (by omega))
        rwa [show call.outputAddress.toNat + (address - call.outputAddress.toNat) = address by omega] at this
      · have := there call.workAddress (address - call.workAddress.toNat) (by omega) (ok.work _ (by omega))
        rwa [show call.workAddress.toNat + (address - call.workAddress.toNat) = address by omega] at this
    obtain ⟨b, hb⟩ := hb
    constructor <;>
      simp [Memory.canRead, Memory.canWrite, Memory.allPerm, Memory.allNoLazyFree, Memory.isLazyFree, Memory.perm,
        armState, armMem, nat _ lt, hb, c, rw, Perm.rwx]

/-- **a correct and loaded start of the AArch64 machine exists exactly if the blocks are where they may be** -/
theorem arm_start_iff (pc : UInt64) (call : Call) (code input : List UInt8) :
    (∃ s : armDM.State, (armDM.observe s).programCounter = pc ∧ StartCorrect armDM s call code input ∧
      LoaderMaps (machine := armDM) ArmDMExecutable ArmDMWritable s call code) ↔ Room armDM pc call code input := by
  constructor
  · rintro ⟨s, hpc, h, -⟩
    exact hpc ▸ room_of h
  · exact fun r => ⟨_, arm_start r⟩

/-- **every code, input, output length and work length that fit into the RAM window (1 GiB) have one** -/
theorem arm_start_exists (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 30) code input outputLength workLength) :
    ∃ (s : armDM.State) (call : Call), StartCorrect armDM s call code input ∧
      LoaderMaps (machine := armDM) ArmDMExecutable ArmDMWritable s call code ∧
      call.outputLength = outputLength ∧ call.workLength = workLength := by
  have r : Room armDM _ _ code input := layout_room (machine := armDM) (code := code) (input := input)
    (outputLength := outputLength) (workLength := workLength) rfl (by show (0xC0000000 : Nat) ≤ 2 ^ 63; omega) small (show armDM.returnAlignment ∣ 4 from ⟨1, rfl⟩)
    (by show Fits (0xC0000000 - 0x80000000) _ _ _ _; exact fit)
  exact ⟨_, _, (arm_start r).2.1, (arm_start r).2.2, rfl, rfl⟩

/-- `s` with the read-execute bytes `ins` at `r` -/
def armPut (s : Arm64.State) (r : UInt64) (ins : List UInt8) : Arm64.State :=
  { s with mem := ⟨fun a => if r.toNat ≤ a.toNat ∧ a.toNat < r.toNat + 4 then ins[a.toNat - r.toNat]?.map fun b => (some rx, b.toBitVec) else s.mem.1 a⟩ }

/-- **for every four bytes `ins`: a loaded start with `ins` at the return address** -/
theorem arm_return_exists (code input ins : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput)
    (fit : Fits (2 ^ 30) code input outputLength workLength) (len : ins.length = 4) :
    ∃ (s : armDM.State) (call : Call), StartCorrect armDM s call code input ∧ LoaderMaps (machine := armDM) ArmDMExecutable ArmDMWritable s call code ∧
      readMemory (armDM.observe s) call.returnAddress 4 = some ins ∧ call.outputLength = outputLength ∧ call.workLength = workLength := by
  have hr : armDM.ramEnd ≤ 2 ^ 63 := by show (0xC0000000 : Nat) ≤ 2 ^ 63; omega
  have fit' : Fits (armDM.ramEnd - armDM.ramStart) code input outputLength workLength := by show Fits (0xC0000000 - 0x80000000) _ _ _ _; exact fit
  have r : Room armDM _ _ code input := layout_room (machine := armDM) rfl hr small (show armDM.returnAlignment ∣ 4 from ⟨1, rfl⟩) fit'
  obtain ⟨hpc, sc, hl⟩ := arm_start r
  have free := layout_free (machine := armDM) (input := input) rfl hr fit'
  have top := r.returnInRam.2
  generalize (layout input code.length outputLength workLength).1 = pc at *
  have o1 : (layout input code.length outputLength workLength).2.outputLength = outputLength := rfl
  have o2 : (layout input code.length outputLength workLength).2.workLength = workLength := rfl
  generalize (layout input code.length outputLength workLength).2 = call at *
  have T : armDM.ramEnd = 0xC0000000 := rfl
  have w := returns_of (M := armDM) (t := armPut (armState pc call code input) call.returnAddress ins) hr sc (by rw [hpc]; exact free) len rfl rfl rfl
    (fun i hi => by
      show (armDMObserve _).memory _ = _
      have e : ((call.returnAddress + i.toUInt64).toBitVec).toNat = call.returnAddress.toNat + i := by rw [UInt64.toNat_toBitVec, add_toNat (by omega)]
      have c : call.returnAddress.toNat ≤ call.returnAddress.toNat + i ∧ call.returnAddress.toNat + i < call.returnAddress.toNat + 4 := by omega
      simp only [armDMObserve, armPut, Memory.perm, Memory.read8]
      generalize (call.returnAddress + i.toUInt64).toBitVec = x at e ⊢
      simp [e, c, List.getElem?_eq_getElem hi])
    (fun a ha => by
      show (armDMObserve _).memory _ = (armDMObserve _).memory _
      have c : ¬ (call.returnAddress.toNat ≤ a.toNat ∧ a.toNat < call.returnAddress.toNat + 4) := by omega
      simp [armDMObserve, armPut, Memory.perm, Memory.read8, c]
      rfl)
  refine ⟨_, _, w.1, ⟨fun a lo hi => ?_, fun a h => ?_⟩, w.2, o1, o2⟩
  all_goals
    simp only [Free, Call.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Apart] at free
    obtain ⟨f1, f2, f3, f4⟩ := free
    have R := r.inRam; simp only [Call.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at R
    obtain ⟨g1, g2, g3, g4⟩ := R
  · change pc.toNat ≤ a at lo; change a < pc.toNat + code.length at hi
    have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
    have c : ¬ (call.returnAddress.toNat ≤ a ∧ a < call.returnAddress.toNat + 4) := by omega
    have q := hl.1 a (by rw [hpc]; exact lo) (by rw [hpc]; exact hi)
    simpa [ArmDMExecutable, Memory.canExec, Memory.allPerm, Memory.perm, armPut, e, c, -BitVec.toNat_ofNat] using q
  · have e : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
    have c : ¬ (call.returnAddress.toNat ≤ a ∧ a < call.returnAddress.toNat + 4) := by omega
    have q := hl.2 a h
    simpa [ArmDMWritable, Memory.canRead, Memory.canWrite, Memory.allPerm, Memory.allNoLazyFree, Memory.isLazyFree, Memory.perm, armPut, e, c, -BitVec.toNat_ofNat] using q

/-- one of them: an instruction that does nothing (`nop`) is the caller's next one -/
theorem arm_return_nop (code input : List UInt8) (outputLength workLength : Nat) (small : input.length ≤ maxInput) (fit : Fits (2 ^ 30) code input outputLength workLength) :
    ∃ (s : armDM.State) (call : Call), StartCorrect armDM s call code input ∧ LoaderMaps (machine := armDM) ArmDMExecutable ArmDMWritable s call code ∧
      readMemory (armDM.observe s) call.returnAddress 4 = some [0x1F, 0x20, 0x03, 0xD5] ∧ call.outputLength = outputLength ∧ call.workLength = workLength :=
  arm_return_exists code input _ outputLength workLength small fit rfl

#print axioms arm_start_iff
#print axioms arm_start_exists
#print axioms arm_return_exists
#print axioms arm_return_nop
end StartWitness
