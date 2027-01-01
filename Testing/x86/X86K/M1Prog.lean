/- M1 (Testing/notes/X86_PLAN.md §6): one small hand-written x86-64 program, `copy`, proved end to end on `x86K`
(Kraken's semantics through the PROPOSED Spec file Spec/X86/Kraken.lean) in `CompileCorrect` shape: for every start
state that `StartCorrect` and `LoaderMaps` describe, the machine runs to the return address with the input copied to
the output block, the length in the output-length register, a non-OOM status, memory changed only in the output
prefix, the kept registers unchanged; it is the first time that the run is there.

    0  mov rcx, 0              48 C7 C1 00000000
    7  L: cmp rcx, rsi         48 39 F1
   10  jae done                0F 83 2A000000
   16  mov rax, rdi            48 89 F8
   19  add rax, rcx            48 01 C8
   22  movzx r9, byte [rax]    4C 0F B6 8C 20 00000000
   31  mov rax, r8             4C 89 C0
   34  add rax, rcx            48 01 C8
   37  mov byte [rax], r9b     44 88 8C 20 00000000
   45  lea rcx, [rcx+1]        48 8D 8C 21 01000000
   53  jmp L                   E9 CDFFFFFF
   58  done: mov rdi, 0        48 C7 C7 00000000
   65  jmp r15                 41 FF E7
-/
import X86K.M1Mem
import Nano.Run.ReturnTo
namespace X86K
open Proven.Top JT
open Kraken (Labels)
open Kraken.X64 hiding MachineState

def m1 : List UInt8 := [0x48,0xC7,0xC1,0,0,0,0, 0x48,0x39,0xF1, 0x0F,0x83,0x2A,0,0,0, 0x48,0x89,0xF8,
  0x48,0x01,0xC8, 0x4C,0x0F,0xB6,0x8C,0x20,0,0,0,0, 0x4C,0x89,0xC0, 0x48,0x01,0xC8, 0x44,0x88,0x8C,0x20,0,0,0,0,
  0x48,0x8D,0x8C,0x21,1,0,0,0, 0xE9,0xCD,0xFF,0xFF,0xFF, 0x48,0xC7,0xC7,0,0,0,0, 0x41,0xFF,0xE7]

theorem m1_length : m1.length = 68 := rfl

theorem ofBitVec_add (P : Int64) (k : Nat) :
    UInt64.ofBitVec (P + Int64.ofNat k).toBitVec = UInt64.ofBitVec P.toBitVec + k.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp [Int64.toBitVec_add]
  rfl

theorem fetchAt {s s0 : X86KState} (hc : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) m1) (hs : s.code = s0.code)
    (k n : Nat) (hk : k + n ≤ 68) (hn : n ≤ 16) (hpc : s.core.pc = s0.core.pc + Int64.ofNat k) :
    x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = (m1.drop k).take n ++
      fetchRest s.code (UInt64.ofBitVec s.core.pc.toBitVec) n := by
  have hl : ((m1.drop k).take n).length = n := by simp [m1_length]; omega
  rw [hs] at *
  generalize hb : UInt64.ofBitVec s0.core.pc.toBitVec = b at hc
  rw [hpc, ofBitVec_add, hb]
  have := fetch_app (code := s0.code) (pc := b + k.toUInt64) (bs := (m1.drop k).take n) (by omega) (by
    intro i hi
    rw [hl] at hi
    have := hc (k + i) (by rw [m1_length]; omega)
    have e : k.toUInt64 + i.toUInt64 = (k + i).toUInt64 := by
      apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]
    rw [UInt64.add_assoc, e, this]
    simp [List.getElem_take, List.getElem_drop])
  rw [hl] at this
  exact this

theorem obs_pc (s : X86KState) : (x86K.observe s).programCounter = UInt64.ofBitVec s.core.pc.toBitVec := rfl

/-- the pc as a 64-bit number after `n` bytes -/
theorem pcU_add (pc : Int64) (n : Nat) :
    UInt64.ofBitVec (pc + Int64.ofNat n).toBitVec = UInt64.ofBitVec pc.toBitVec + n.toUInt64 := ofBitVec_add pc n

/-- a state `n` bytes into the block of `m` bytes at `s0` -/
theorem in_block {s0 s : X86KState} {n m : Nat} (hw : (x86K.observe s0).programCounter.toNat + m < 2 ^ 64) (p : s.core.pc = s0.core.pc + Int64.ofNat n) (hn : n < m) :
    (x86K.observe s0).programCounter.toNat ≤ (x86K.observe s).programCounter.toNat ∧ (x86K.observe s).programCounter.toNat < (x86K.observe s0).programCounter.toNat + m := by
  have e : (x86K.observe s).programCounter = (x86K.observe s0).programCounter + n.toUInt64 := by rw [obs_pc, p, pcU_add]; rfl
  have : (x86K.observe s).programCounter.toNat = (x86K.observe s0).programCounter.toNat + n := by
    rw [e, UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  omega

/-- a step from offset `k` of the program -/
theorem step_at {s0 s s' : X86KState} {Q : X86KState → Prop} (hw : (x86K.observe s0).programCounter.toNat + 68 < 2 ^ 64) (k : Nat) (hk : k < 68) (hpc : s.core.pc = s0.core.pc + Int64.ofNat k) (h : x86K.step s = some s')
    (q : ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 68 s' t ∧ Q t) : ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 68 s t ∧ Q t :=
  let ⟨t, r, h'⟩ := q; ⟨t, .step (in_block hw hpc hk) h r, h'⟩

/-- what the start state gives the proof -/
structure Ctx (s0 : X86KState) (inA outA : BitVec 64) (inp : List UInt8) : Prop where
  code : CodeAt s0 (UInt64.ofBitVec s0.core.pc.toBitVec) m1
  rdi : s0.core.data.regs.get64 .rdi = inA
  rsi : s0.core.data.regs.get64 .rsi = BitVec.ofNat 64 inp.length
  r8 : s0.core.data.regs.get64 .r8 = outA
  small : inp.length < 2 ^ 64
  inB : inA.toNat + inp.length < 2 ^ 64
  outB : outA.toNat + inp.length < 2 ^ 64
  apart : (inA.toNat + inp.length ≤ outA.toNat) ∨ (outA.toNat + inp.length ≤ inA.toNat)
  inb : ∀ (j : Nat) (h : j < inp.length), s0.core.data.dmem[inA + BitVec.ofNat 64 j]? = some inp[j]
  out : ∀ j, j < inp.length → (s0.core.data.dmem[outA + BitVec.ofNat 64 j]?).isSome

/-- the loop invariant at `L` after `i` bytes -/
structure Inv (s0 : X86KState) (outA : BitVec 64) (inp : List UInt8) (i : Nat) (s : X86KState) : Prop where
  code : s.code = s0.code
  pc : s.core.pc = s0.core.pc + Int64.ofNat 7
  rcx : s.core.data.regs.get64 .rcx = BitVec.ofNat 64 i
  keep : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r9 → s.core.data.regs.get64 r = s0.core.data.regs.get64 r
  mem : ∀ a : BitVec 64, s.core.data.dmem[a]? =
    if (outA.toNat ≤ a.toNat) ∧ (a.toNat < outA.toNat + i) then some (inp.getD (a.toNat - outA.toNat) 0)
    else s0.core.data.dmem[a]?

theorem regs_rcx (s : X86KState) : s.core.data.regs.rcx.toBitVec = s.core.data.regs.get64 .rcx := rfl
theorem regs_rsi (s : X86KState) : s.core.data.regs.rsi.toBitVec = s.core.data.regs.get64 .rsi := rfl

/-- the output address `outA + i` is outside the bytes written so far, and the input byte `inA + i` is too -/
theorem body_mem {s0 s : X86KState} {inA outA : BitVec 64} {inp : List UInt8} {i : Nat} (hC : Ctx s0 inA outA inp)
    (hI : Inv s0 outA inp i s) (hi : i < inp.length) :
    (s.core.data.dmem[BitVec.ofNat 64 i + inA]? = some inp[i]) ∧
      ((s.core.data.dmem[BitVec.ofNat 64 i + outA]?).isSome) := by
  have hiB : (BitVec.ofNat 64 i + inA).toNat = inA.toNat + i := by
    simp [BitVec.toNat_add]; have := hC.inB; have := hC.small; omega
  have hoB : (BitVec.ofNat 64 i + outA).toNat = outA.toNat + i := by
    simp [BitVec.toNat_add]; have := hC.outB; have := hC.small; omega
  constructor
  · rw [hI.mem, ite_eq_right (by rw [hiB]; have := hC.apart; omega), BitVec.add_comm]
    exact hC.inb i hi
  · rw [hI.mem, ite_eq_right (by rw [hoB]; omega), BitVec.add_comm]
    exact hC.out i hi

theorem body {s0 s : X86KState} {inA outA : BitVec 64} {inp : List UInt8} {i : Nat} (hC : Ctx s0 inA outA inp) (hw : (x86K.observe s0).programCounter.toNat + 68 < 2 ^ 64)
    (hI : Inv s0 outA inp i s) (hi : i < inp.length) : ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 68 s t ∧ Inv s0 outA inp (i + 1) t := by
  have hrsi : s.core.data.regs.get64 .rsi = BitVec.ofNat 64 inp.length := by
    rw [hI.keep _ (by decide) (by decide) (by decide), hC.rsi]
  have hcf : (cmpFlags s.core.data.regs.rcx.toBitVec s.core.data.regs.rsi.toBitVec).cf = true := by
    rw [cmpFlags_cf, regs_rcx, regs_rsi, hI.rcx, hrsi]
    have := hC.small
    simp; omega
  have hrdi : s.core.data.regs.get64 .rdi = inA := by rw [hI.keep _ (by decide) (by decide) (by decide), hC.rdi]
  have hr8 : s.core.data.regs.get64 .r8 = outA := by rw [hI.keep _ (by decide) (by decide) (by decide), hC.r8]
  obtain ⟨hld, hst⟩ := body_mem hC hI hi
  obtain ⟨b0, hb0⟩ := Option.isSome_iff_exists.mp hst
  have hrcx' : s.core.data.regs.rcx.toBitVec = BitVec.ofNat 64 i := hI.rcx
  have hrdi' : s.core.data.regs.rdi.toBitVec = inA := hrdi
  have hr8' : s.core.data.regs.r8.toBitVec = outA := hr8
  refine step_at hw 7 (by decide) hI.pc (t_cmp _ _ (fetchAt hC.code hI.code 7 3 (by decide) (by decide) hI.pc)) ?_
  refine step_at hw 10 (by decide) (by exact pc_add hI.pc 3 10 rfl) (t_jae _ _ 42 _ _ _ _ (by rfl) (fetchAt hC.code (by exact hI.code) 10 6 (by decide) (by decide)
    (by exact pc_add hI.pc 3 10 rfl))) ?_
  refine step_at hw 16 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_movrr _ _ _ _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (fetchAt hC.code (by exact hI.code) 16 3
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine step_at hw 19 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_add _ _ (fetchAt hC.code (by exact hI.code) 19 3
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine step_at hw 22 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_load _ _ inp[i] (fetchAt hC.code (by exact hI.code) 22 9
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))
    (by simpa [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64, hrdi', hrcx'] using hld)) ?_
  refine step_at hw 31 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_movrr _ _ _ _ _ _ (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (fetchAt hC.code (by exact hI.code) 31 3
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine step_at hw 34 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_add _ _ (fetchAt hC.code (by exact hI.code) 34 3
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine step_at hw 37 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_store _ _ (fetchAt hC.code (by exact hI.code) 37 8
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl)) b0
    (by simpa [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64, hr8', hrcx'] using hb0)) ?_
  refine step_at hw 45 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_lea _ _ (fetchAt hC.code (by exact hI.code) 45 8
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine step_at hw 53 (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_jmp _ _ (-51) _ _ _ _ (by rfl) (fetchAt hC.code (by exact hI.code) 53 5
    (by decide) (by decide) (by simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine ⟨_, .stop, ?_⟩
  constructor
  · exact hI.code
  · simp only [hcf, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl
  · simp [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64, hrcx', BitVec.ofNat_add]
  · intro r h1 h2 h3
    have k := hI.keep r h1 h2 h3
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
      (simp only [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64] at k ⊢; exact k)
  · intro a
    simp only [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64]
    rw [stB_get _ _ _ _ inp[i] (by simp [Reg64s.get64]), hrcx', hr8', hI.mem a]
    have hoB : (BitVec.ofNat 64 i + outA).toNat = outA.toNat + i := by
      simp [BitVec.toNat_add]; have := hC.outB; have := hC.small; omega
    by_cases ha : a = BitVec.ofNat 64 i + outA
    · subst ha
      rw [ite_eq_left rfl, ite_eq_left (by rw [hoB]; omega), hoB, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    · have hn : a.toNat ≠ outA.toNat + i := fun e => ha (BitVec.eq_of_toNat_eq (by rw [e, hoB]))
      rw [ite_eq_right ha]
      by_cases hr : (outA.toNat ≤ a.toNat) ∧ (a.toNat < outA.toNat + i)
      · rw [ite_eq_left hr, ite_eq_left (by omega)]
      · rw [ite_eq_right hr, ite_eq_right (by omega)]

theorem loop {s0 : X86KState} {inA outA : BitVec 64} {inp : List UInt8} (hC : Ctx s0 inA outA inp) (hw : (x86K.observe s0).programCounter.toNat + 68 < 2 ^ 64) :
    ∀ k i s, i + k = inp.length → Inv s0 outA inp i s → ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 68 s t ∧ Inv s0 outA inp inp.length t := by
  intro k
  induction k with
  | zero => intro i s h hI; exact ⟨s, .stop, by simpa [← h] using hI⟩
  | succ k ih =>
    intro i s h hI
    obtain ⟨t, h1, h2⟩ := body hC hw hI (by omega)
    obtain ⟨u, h3, h4⟩ := ih (i + 1) t (by omega) h2
    exact ⟨u, h1.trans h3, h4⟩

theorem entry {s0 : X86KState} {inA outA : BitVec 64} {inp : List UInt8} (hC : Ctx s0 inA outA inp) (hw : (x86K.observe s0).programCounter.toNat + 68 < 2 ^ 64) :
    ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 68 s0 t ∧ Inv s0 outA inp 0 t := by
  refine step_at hw 0 (by decide) (by simp) (t_movi _ _ .rcx 0xC1 (Or.inl ⟨rfl, rfl⟩) (fetchAt hC.code rfl 0 7 (by decide) (by decide)
    (by simp))) ?_
  refine ⟨_, .stop, ?_⟩
  constructor
  · rfl
  · rfl
  · simp [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64]
  · intro r h1 h2 h3
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
      simp only [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64]
  · intro a; rw [ite_eq_right (by omega)]; rfl

/-- what the run ends with -/
structure Fin1 (s0 : X86KState) (outA : BitVec 64) (inp : List UInt8) (t : X86KState) : Prop where
  code : t.code = s0.code
  pc : t.core.pc = Int64.ofBitVec (s0.core.data.regs.get64 .r15)
  rdi : t.core.data.regs.get64 .rdi = 0
  keep : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r9 → r ≠ .rdi → t.core.data.regs.get64 r = s0.core.data.regs.get64 r
  mem : ∀ a : BitVec 64, t.core.data.dmem[a]? =
    if (outA.toNat ≤ a.toNat) ∧ (a.toNat < outA.toNat + inp.length) then some (inp.getD (a.toNat - outA.toNat) 0)
    else s0.core.data.dmem[a]?

theorem exit {s0 s : X86KState} {inA outA : BitVec 64} {inp : List UInt8} (hC : Ctx s0 inA outA inp) (hw : (x86K.observe s0).programCounter.toNat + 68 < 2 ^ 64)
    (hI : Inv s0 outA inp inp.length s) : ∃ t, RunsIn x86K (x86K.observe s0).programCounter.toNat 68 s t ∧ Fin1 s0 outA inp t := by
  have hrsi : s.core.data.regs.get64 .rsi = BitVec.ofNat 64 inp.length := by
    rw [hI.keep _ (by decide) (by decide) (by decide), hC.rsi]
  have hcf : (cmpFlags s.core.data.regs.rcx.toBitVec s.core.data.regs.rsi.toBitVec).cf = false := by
    rw [cmpFlags_cf, regs_rcx, regs_rsi, hI.rcx, hrsi]
    simp
  refine step_at hw 7 (by decide) hI.pc (t_cmp _ _ (fetchAt hC.code hI.code 7 3 (by decide) (by decide) hI.pc)) ?_
  refine step_at hw 10 (by decide) (by exact pc_add hI.pc 3 10 rfl) (t_jae _ _ 42 _ _ _ _ (by rfl) (fetchAt hC.code (by exact hI.code) 10 6 (by decide) (by decide)
    (by exact pc_add hI.pc 3 10 rfl))) ?_
  refine step_at hw 58 (by decide) (by simp only [hcf, Bool.false_eq_true, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_movi _ _ .rdi 0xC7 (Or.inr ⟨rfl, rfl⟩) (fetchAt hC.code (by exact hI.code) 58 7
    (by decide) (by decide) (by simp only [hcf, Bool.false_eq_true, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine step_at hw 65 (by decide) (by simp only [hcf, Bool.false_eq_true, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl) (t_jmpr _ _ (fetchAt hC.code (by exact hI.code) 65 3
    (by decide) (by decide) (by simp only [hcf, Bool.false_eq_true, ↓reduceIte, hI.pc, Int64.add_assoc]; rfl))) ?_
  refine ⟨_, .stop, ?_⟩
  constructor
  · exact hI.code
  · have := hI.keep .r15 (by decide) (by decide) (by decide)
    simp only [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64] at this ⊢
    rw [this]
  · simp [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64]
  · intro r h1 h2 h3 h4
    have k := hI.keep r h1 h2 h3
    cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 |
      (simp only [MachineData.setReg, Reg64s.set, Reg64s.set64, Reg64s.get64] at k ⊢; exact k)
  · exact hI.mem

end X86K
