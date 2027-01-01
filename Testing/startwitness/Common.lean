/- Testing/startwitness/Common: the part of "a correct start exists" that does not depend on the machine.
`Room`: the conditions of `StartCorrect` that do not mention the state (where the blocks are). `write`: a block of bytes in a memory given as a map. -/
import Spec.Loader
import Nano.Run.ReturnTo
import Std.Data.ExtHashMap

namespace StartWitness
open Proven.Top Proven.Top.Alloc

/-- where the code and the blocks of a call are: everything that `StartCorrect` asks that does not mention the state -/
structure Room (machine : Machine) (pc : UInt64) (call : Call) (code input : List UInt8) : Prop where
  inputLength : call.inputLength = input.length
  inputSmall : input.length ≤ maxInput
  codeAligned : pc.toNat % 4 = 0
  returnAligned : call.returnAddress.toNat % machine.returnAlignment = 0
  workAligned : call.workAddress.toNat % 8 = 0
  returnOutsideCode : Apart (call.returnAddress, 4) (pc, code.length)
  returnInRam : machine.ramStart ≤ call.returnAddress.toNat ∧ call.returnAddress.toNat + 4 ≤ machine.ramEnd
  inRam : ∀ block ∈ call.blocks pc code.length, machine.ramStart ≤ block.1.toNat ∧ block.1.toNat + block.2 ≤ machine.ramEnd
  disjoint : (call.blocks pc code.length).Pairwise Apart
  returnOutside : ∀ block ∈ call.blocks pc code.length, Outside call.returnAddress block

theorem add_toNat {a : UInt64} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a + i.toUInt64).toNat = a.toNat + i := by
  have hi : i.toUInt64.toNat = i := by
    show (UInt64.ofNat i).toNat = i
    rw [UInt64.toNat_ofNat']; omega
  rw [UInt64.toNat_add, hi]; omega

theorem mapM_of_get {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β),
    l.length = r.length → (∀ i (h : i < l.length) (h' : i < r.length), f l[i] = some r[i]) → l.mapM f = some r
  | [], [], _, _ => rfl
  | a :: l, b :: r, hl, h => by
    have h0 : f a = some b := h 0 (by simp) (by simp)
    have ht := mapM_of_get f l r (by simpa using hl) (fun i hi hi' => h (i + 1) (by simpa using hi) (by simpa using hi'))
    rw [List.mapM_cons, h0, ht]; rfl

theorem get_of_mapM {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β),
    l.mapM f = some r → ∀ a ∈ l, (f a).isSome
  | [], _, _, _, ha => by simp at ha
  | b :: l, r, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hb : f b with
    | none => rw [hb] at h; simp at h
    | some v =>
      cases ht : l.mapM f with
      | none => rw [hb, ht] at h; simp at h
      | some t =>
        rcases List.mem_cons.1 ha with rfl | ha
        · simp [hb]
        · exact get_of_mapM f l t ht a ha

/-- `readMemory` gives `bytes` if every byte is there -/
theorem read_of {s : MachineState} {a : UInt64} {bytes : List UInt8}
    (h : ∀ i (hi : i < bytes.length), s.memory (a + i.toUInt64) = some bytes[i]) :
    readMemory s a bytes.length = some bytes := by
  unfold readMemory
  refine mapM_of_get _ _ _ (by simp) (fun i _ hi => ?_)
  rw [List.getElem_range]; exact h i hi

theorem read_isSome {s : MachineState} {a : UInt64} {n : Nat} {bytes : List UInt8} (h : readMemory s a n = some bytes)
    (i : Nat) (hi : i < n) : (s.memory (a + i.toUInt64)).isSome :=
  get_of_mapM _ _ _ h i (List.mem_range.2 hi)

/-! ## a memory as a map -/

abbrev Mem := Std.ExtHashMap Nat (BitVec 8)

def write (m : Mem) (a : Nat) : List UInt8 → Mem
  | [] => m
  | b :: rest => (write m (a + 1) rest).insert a b.toBitVec

theorem write_out (m : Mem) : ∀ (l : List UInt8) (a x : Nat), x < a ∨ a + l.length ≤ x → (write m a l)[x]? = m[x]?
  | [], _, _, _ => rfl
  | b :: rest, a, x, h => by
    simp only [List.length_cons] at h
    have hne : a ≠ x := by omega
    rw [write, Std.ExtHashMap.getElem?_insert]
    simp only [beq_iff_eq, hne, ite_false]
    exact write_out m rest (a + 1) x (by omega)

theorem write_in (m : Mem) : ∀ (l : List UInt8) (a i : Nat) (h : i < l.length), (write m a l)[a + i]? = some l[i].toBitVec
  | [], _, _, h => by simp at h
  | b :: rest, a, 0, _ => by simp [write]
  | b :: rest, a, i + 1, h => by
    have hne : a ≠ a + (i + 1) := by omega
    rw [write, Std.ExtHashMap.getElem?_insert]
    simp only [beq_iff_eq, hne, ite_false]
    have e : a + (i + 1) = (a + 1) + i := by omega
    rw [e, write_in m rest (a + 1) i (by simpa using h)]
    simp

/-- the memory of a start: the code, the input, and zeros in the output and the work block -/
def startMem (pc : UInt64) (call : Call) (code input : List UInt8) : Mem :=
  write (write (write (write ∅ pc.toNat code) call.inputAddress.toNat input)
    call.outputAddress.toNat (List.replicate call.outputLength 0)) call.workAddress.toNat (List.replicate call.workLength 0)

/-- what `StartCorrect` needs of the memory the machine shows -/
structure MemOk (mem : UInt64 → Option UInt8) (pc : UInt64) (call : Call) (code input : List UInt8) : Prop where
  code : ∀ i (h : i < code.length), mem (pc + i.toUInt64) = some code[i]
  input : ∀ i (h : i < input.length), mem (call.inputAddress + i.toUInt64) = some input[i]
  output : ∀ i, i < call.outputLength → (mem (call.outputAddress + i.toUInt64)).isSome
  work : ∀ i, i < call.workLength → (mem (call.workAddress + i.toUInt64)).isSome

/-- the blocks of `Room` are apart, spelled out for `omega` -/
theorem apart_all {machine : Machine} {pc : UInt64} {call : Call} {code input : List UInt8}
    (r : Room machine pc call code input) :
    (Apart (call.inputAddress, call.inputLength) (call.outputAddress, call.outputLength) ∧
      Apart (call.inputAddress, call.inputLength) (call.workAddress, call.workLength) ∧
      Apart (call.inputAddress, call.inputLength) (pc, code.length)) ∧
    (Apart (call.outputAddress, call.outputLength) (call.workAddress, call.workLength) ∧
      Apart (call.outputAddress, call.outputLength) (pc, code.length)) ∧
    Apart (call.workAddress, call.workLength) (pc, code.length) := by
  have d := r.disjoint
  simp only [Call.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at d
  exact ⟨d.1, d.2.1, d.2.2.1⟩

/-- the map `startMem` shows such a memory -/
theorem startMem_ok {machine : Machine} {pc : UInt64} {call : Call} {code input : List UInt8}
    {mem : UInt64 → Option UInt8} (r : Room machine pc call code input) (top : machine.ramEnd ≤ 2 ^ 63)
    (hmem : ∀ a : UInt64, mem a = ((startMem pc call code input)[a.toNat]?).map UInt8.ofBitVec) :
    MemOk mem pc call code input := by
  obtain ⟨⟨dio, diw, dic⟩, ⟨dow, doc⟩, dwc⟩ := apart_all r
  have inc := r.inRam (pc, code.length) (by simp [Call.blocks])
  have ini := r.inRam (call.inputAddress, call.inputLength) (by simp [Call.blocks])
  have ino := r.inRam (call.outputAddress, call.outputLength) (by simp [Call.blocks])
  have inw := r.inRam (call.workAddress, call.workLength) (by simp [Call.blocks])
  have il := r.inputLength
  simp only [Apart] at dio diw dic dow doc dwc inc ini ino inw
  constructor
  · intro i h
    rw [hmem, add_toNat (by omega)]
    unfold startMem
    rw [write_out _ _ _ _ (by simp; omega), write_out _ _ _ _ (by simp; omega), write_out _ _ _ _ (by omega),
      write_in _ _ _ _ h]
    simp
  · intro i h
    rw [hmem, add_toNat (by omega)]
    unfold startMem
    rw [write_out _ _ _ _ (by simp; omega), write_out _ _ _ _ (by simp; omega), write_in _ _ _ _ h]
    simp
  · intro i h
    rw [hmem, add_toNat (by omega), Option.isSome_map]
    unfold startMem
    rw [write_out _ _ _ _ (by simp; omega), write_in _ _ _ _ (by simpa using h)]
    rfl
  · intro i h
    rw [hmem, add_toNat (by omega), Option.isSome_map]
    unfold startMem
    rw [write_in _ _ _ _ (by simpa using h)]
    rfl

/-- a state whose memory is `MemOk` and whose registers hold what the call asks meets `StartCorrect` -/
theorem startCorrect_of {machine : Machine} {s : machine.State} {pc : UInt64} {call : Call} {code input : List UInt8}
    (r : Room machine pc call code input) (conf : machine.configured s)
    (hpc : (machine.observe s).programCounter = pc)
    (ok : MemOk (machine.observe s).memory pc call code input)
    (hra : (machine.observe s).register machine.mapping.returnAddress = call.returnAddress)
    (hia : (machine.observe s).register machine.mapping.inputAddress = call.inputAddress)
    (hil : (machine.observe s).register machine.mapping.inputLength = input.length.toUInt64)
    (hwa : (machine.observe s).register machine.mapping.workAddress = call.workAddress)
    (hwt : (machine.observe s).register machine.mapping.workTop = call.workAddress + call.workLength.toUInt64)
    (hoa : (machine.observe s).register machine.mapping.outputAddress = call.outputAddress)
    (hor : (machine.observe s).register machine.mapping.outputRoom = call.outputLength.toUInt64) :
    StartCorrect machine s call code input :=
  { configured := conf
    codeLoaded := by rw [hpc]; exact read_of ok.code
    inputLoaded := read_of ok.input
    inputLength := r.inputLength
    inputSmall := r.inputSmall
    returnRegister := hra
    inputRegister := hia
    lengthRegister := hil
    workRegister := hwa
    workTopRegister := hwt
    outputRegister := hoa
    outputRoomRegister := hor
    codeAligned := hpc ▸ r.codeAligned
    returnAligned := r.returnAligned
    workAligned := r.workAligned
    returnOutsideCode := hpc ▸ r.returnOutsideCode
    returnInRam := r.returnInRam
    returnOutside := hpc ▸ r.returnOutside
    inRam := hpc ▸ r.inRam
    disjoint := hpc ▸ r.disjoint
    outputPresent := ok.output
    workPresent := ok.work }

/-- and nothing less will do: every correct start has `Room` -/
theorem room_of {machine : Machine} {s : machine.State} {call : Call} {code input : List UInt8} (h : StartCorrect machine s call code input) :
    Room machine (machine.observe s).programCounter call code input :=
  { h with }

/-! ## there is room for every size that fits -/

/-- one layout: the return address `shift` bytes (at most 4) behind the start of RAM, 8 bytes behind that start the code, the input, the output and (8-aligned) the work block -/
def layoutAt (shift : Nat) (input : List UInt8) (codeLength outputLength workLength : Nat) : UInt64 × Call :=
  let pc := 0x80000008
  let ia := pc + codeLength
  let oa := ia + input.length
  let wa := (oa + outputLength + 7) / 8 * 8
  (UInt64.ofNat pc, ⟨UInt64.ofNat (0x80000000 + shift), UInt64.ofNat ia, input.length, UInt64.ofNat wa, workLength,
    UInt64.ofNat oa, outputLength⟩)

/-- the return address at the start of RAM -/
abbrev layout := layoutAt 0

/-- the sizes fit into `ram` bytes (8 for the return address, at most 7 to align the work block) -/
def Fits (ram : Nat) (code input : List UInt8) (outputLength workLength : Nat) : Prop :=
  8 + code.length + input.length + outputLength + 7 + workLength ≤ ram

theorem layoutAt_room {machine : Machine} {shift : Nat} (near : shift ≤ 4) {code input : List UInt8} {outputLength workLength : Nat}
    (start : machine.ramStart = 0x80000000) (stop : machine.ramEnd ≤ 2 ^ 63) (small : input.length ≤ maxInput) (align : machine.returnAlignment ∣ 0x80000000 + shift)
    (fit : Fits (machine.ramEnd - machine.ramStart) code input outputLength workLength) :
    Room machine (layoutAt shift input code.length outputLength workLength).1
      (layoutAt shift input code.length outputLength workLength).2 code input := by
  unfold Fits at fit
  have n : ∀ a : Nat, a ≤ machine.ramEnd → (UInt64.ofNat a).toNat = a := fun a h => by
    rw [UInt64.toNat_ofNat']; omega
  have h1 : 0x80000008 + code.length + input.length + outputLength + 7 + workLength ≤ machine.ramEnd := by omega
  have e0 : (UInt64.ofNat (0x80000000 + shift)).toNat = 0x80000000 + shift := n _ (by omega)
  have e1 : (UInt64.ofNat 0x80000008).toNat = 0x80000008 := n _ (by omega)
  have e2 : (UInt64.ofNat (0x80000008 + code.length)).toNat = 0x80000008 + code.length := n _ (by omega)
  have e3 : (UInt64.ofNat (0x80000008 + code.length + input.length)).toNat = 0x80000008 + code.length + input.length :=
    n _ (by omega)
  have e4 : (UInt64.ofNat ((0x80000008 + code.length + input.length + outputLength + 7) / 8 * 8)).toNat
      = (0x80000008 + code.length + input.length + outputLength + 7) / 8 * 8 := n _ (by omega)
  constructor
  all_goals try simp only [layoutAt, Call.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.pairwise_cons, Apart, Outside, e0, e1, e2, e3, e4, start, List.Pairwise.nil, and_true]
  all_goals first
    | exact small
    | exact Nat.mod_eq_zero_of_dvd align
    | omega
    | (refine ⟨?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    | (refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | omega | (intro _ h; cases h))

theorem layout_room {machine : Machine} {code input : List UInt8} {outputLength workLength : Nat}
    (start : machine.ramStart = 0x80000000) (stop : machine.ramEnd ≤ 2 ^ 63) (small : input.length ≤ maxInput) (align : machine.returnAlignment ∣ 4)
    (fit : Fits (machine.ramEnd - machine.ramStart) code input outputLength workLength) :
    Room machine (layout input code.length outputLength workLength).1
      (layout input code.length outputLength workLength).2 code input :=
  layoutAt_room (by decide) start stop small (Nat.dvd_trans align (by decide)) fit

/-- the four bytes at the return address are in no block of the call -/
def Free (pc : UInt64) (call : Call) (codeLength : Nat) : Prop := ∀ block ∈ call.blocks pc codeLength, Apart (call.returnAddress, 4) block

theorem layoutAt_free {machine : Machine} {shift : Nat} (near : shift ≤ 4) {code input : List UInt8} {outputLength workLength : Nat}
    (start : machine.ramStart = 0x80000000) (stop : machine.ramEnd ≤ 2 ^ 63) (fit : Fits (machine.ramEnd - machine.ramStart) code input outputLength workLength) :
    Free (layoutAt shift input code.length outputLength workLength).1 (layoutAt shift input code.length outputLength workLength).2 code.length := by
  unfold Fits at fit
  have n : ∀ a : Nat, a ≤ machine.ramEnd → (UInt64.ofNat a).toNat = a := fun a h => by rw [UInt64.toNat_ofNat']; omega
  have e0 : (UInt64.ofNat (0x80000000 + shift)).toNat = 0x80000000 + shift := n _ (by omega)
  have e1 : (UInt64.ofNat 0x80000008).toNat = 0x80000008 := n _ (by omega)
  have e2 : (UInt64.ofNat (0x80000008 + code.length)).toNat = 0x80000008 + code.length := n _ (by omega)
  have e3 : (UInt64.ofNat (0x80000008 + code.length + input.length)).toNat = 0x80000008 + code.length + input.length := n _ (by omega)
  have e4 : (UInt64.ofNat ((0x80000008 + code.length + input.length + outputLength + 7) / 8 * 8)).toNat = (0x80000008 + code.length + input.length + outputLength + 7) / 8 * 8 := n _ (by omega)
  simp only [Free, layoutAt, Call.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Apart, e0, e1, e2, e3, e4]
  omega

theorem layout_free {machine : Machine} {code input : List UInt8} {outputLength workLength : Nat}
    (start : machine.ramStart = 0x80000000) (stop : machine.ramEnd ≤ 2 ^ 63) (fit : Fits (machine.ramEnd - machine.ramStart) code input outputLength workLength) :
    Free (layout input code.length outputLength workLength).1 (layout input code.length outputLength workLength).2 code.length :=
  layoutAt_free (by decide) start stop fit

/-- `t` is the correct start `s` with the bytes `ins` at the return address -/
theorem returns_of {M : Machine} (hr : M.ramEnd ≤ 2 ^ 63) {s t : M.State} {call : Call} {code input ins : List UInt8} (h : StartCorrect M s call code input)
    (free : Free (M.observe s).programCounter call code.length) (len : ins.length = 4) (cfg : M.configured t) (pc : (M.observe t).programCounter = (M.observe s).programCounter)
    (reg : (M.observe t).register = (M.observe s).register) (here : ∀ i (hi : i < ins.length), (M.observe t).memory (call.returnAddress + i.toUInt64) = some ins[i])
    (else_ : ∀ a : UInt64, (a.toNat < call.returnAddress.toNat ∨ call.returnAddress.toNat + 4 ≤ a.toNat) → (M.observe t).memory a = (M.observe s).memory a) :
    StartCorrect M t call code input ∧ readMemory (M.observe t) call.returnAddress 4 = some ins := by
  have out : ∀ x n, (x, n) ∈ call.blocks (M.observe s).programCounter code.length → ∀ i, i < n → (M.observe t).memory (x + i.toUInt64) = (M.observe s).memory (x + i.toUInt64) := by
    intro x n hm i hi
    have a := free _ hm; have b := (h.inRam _ hm).2
    simp only [Apart] at a b
    exact else_ _ (by rw [add_toNat (by omega)]; omega)
  have rd : ∀ x n, (x, n) ∈ call.blocks (M.observe s).programCounter code.length → readMemory (M.observe t) x n = readMemory (M.observe s) x n := fun x n hm => by
    unfold readMemory; exact mapM_eq_of fun i hi => out x n hm i (List.mem_range.1 hi)
  have b1 : (call.inputAddress, call.inputLength) ∈ call.blocks (M.observe s).programCounter code.length := by simp [Call.blocks]
  have b2 : (call.outputAddress, call.outputLength) ∈ call.blocks (M.observe s).programCounter code.length := by simp [Call.blocks]
  have b3 : (call.workAddress, call.workLength) ∈ call.blocks (M.observe s).programCounter code.length := by simp [Call.blocks]
  have b4 : ((M.observe s).programCounter, code.length) ∈ call.blocks (M.observe s).programCounter code.length := by simp [Call.blocks]
  have hins := read_of (s := M.observe t) (a := call.returnAddress) here
  rw [len] at hins
  refine ⟨?_, hins⟩
  · rw [h.inputLength] at b1
    exact { h with
      configured := cfg
      codeLoaded := by rw [pc, rd _ _ b4]; exact h.codeLoaded
      inputLoaded := by rw [rd _ _ b1]; exact h.inputLoaded
      returnRegister := by rw [reg]; exact h.returnRegister
      inputRegister := by rw [reg]; exact h.inputRegister
      lengthRegister := by rw [reg]; exact h.lengthRegister
      workRegister := by rw [reg]; exact h.workRegister
      workTopRegister := by rw [reg]; exact h.workTopRegister
      outputRegister := by rw [reg]; exact h.outputRegister
      outputRoomRegister := by rw [reg]; exact h.outputRoomRegister
      codeAligned := by rw [pc]; exact h.codeAligned
      returnOutsideCode := by rw [pc]; exact h.returnOutsideCode
      returnOutside := by rw [pc]; exact h.returnOutside
      inRam := by rw [pc]; exact h.inRam
      disjoint := by rw [pc]; exact h.disjoint
      outputPresent := fun i hi => by rw [out _ _ b2 i hi]; exact h.outputPresent i hi
      workPresent := fun i hi => by rw [out _ _ b3 i hi]; exact h.workPresent i hi }

end StartWitness
