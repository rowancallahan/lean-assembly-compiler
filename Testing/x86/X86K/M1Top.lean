/- M1, the top statement: the hand-written program `m1` (X86K/M1Prog.lean) is a correct compilation of the identity
on bytes, in the repo's own `CompileCorrectLoaded` shape (Spec/Loader.lean), on `x86K` (Kraken's x86-64 semantics
through the PROPOSED Spec file Spec/X86/Kraken.lean) with its loader contract `X86Executable` / `X86Writable`. -/
import X86K.M1Prog
import X86K.Read
namespace X86K
open Proven.Top Proven.Top.Alloc
open Kraken (Labels)
open Kraken.X64 hiding MachineState

/-- M1's source language: one program, the identity on bytes -/
structure CopyP where

instance : Program CopyP := ⟨fun _ x => some x⟩

/-- the "compiler": always `m1`; it allocates nothing -/
def compileCopy (_ : CopyP) : Option CompiledA := some ⟨m1, 1, fun _ => []⟩

theorem obs_code {s : X86KState} {a : UInt64} (h : (s.code a).isSome) : (x86K.observe s).memory a = s.code a := by
  show (match s.code a with | some b => some b | none => _) = _
  cases hc : s.code a <;> simp_all

theorem obs_data {s : X86KState} {a : UInt64} (h : s.code a = none) :
    (x86K.observe s).memory a = s.core.data.dmem[a.toBitVec]? := by
  show (match s.code a with | some b => some b | none => _) = _
  rw [h]

theorem obs_reg (s : X86KState) (n : Nat) (h : n < 16) :
    (x86K.observe s).register n = UInt64.ofBitVec (s.core.data.regs.get64 (x86Reg n)) := by
  show (if n < 16 then _ else _) = _
  rw [ite_eq_left h]

theorem toBitVec_ofNat_add (a : UInt64) (j : Nat) :
    (UInt64.ofNat (a.toNat + j)).toBitVec = a.toBitVec + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem reg_bv {s : X86KState} {n : Nat} {r : Reg64} {v : UInt64} (hn : n < 16) (hr : x86Reg n = r)
    (h : (x86K.observe s).register n = v) : s.core.data.regs.get64 r = v.toBitVec := by
  rw [obs_reg s n hn, hr] at h
  rw [← h]

theorem m1_ctx {s0 : X86KState} {call : Call} {input : List UInt8} (hs : StartCorrect x86K s0 call m1 input)
    (hl : LoaderMaps (machine := x86K) X86Executable X86Writable s0 call m1) (hout : input.length ≤ call.outputLength) :
    Ctx s0 call.inputAddress.toBitVec call.outputAddress.toBitVec input := by
  have hpc : (x86K.observe s0).programCounter = UInt64.ofBitVec s0.core.pc.toBitVec := rfl
  have hiR := hs.inRam (call.inputAddress, call.inputLength) (by simp [Call.blocks])
  have hoR := hs.inRam (call.outputAddress, call.outputLength) (by simp [Call.blocks])
  have hcR := hs.inRam ((x86K.observe s0).programCounter, m1.length) (by simp [Call.blocks])
  have hd := hs.disjoint
  simp only [Call.blocks, List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
    List.not_mem_nil] at hd
  have hap : Apart (call.inputAddress, call.inputLength) (call.outputAddress, call.outputLength) := hd.1.1
  simp only [Apart] at hap
  have hlen := hs.inputLength
  simp only [x86K] at hiR hoR hcR
  refine ⟨?_, ?_, ?_, ?_, hs.inputSmall, by simp only [UInt64.toNat_toBitVec]; omega,
    by simp only [UInt64.toNat_toBitVec]; omega, by simp only [UInt64.toNat_toBitVec]; omega, ?_, ?_⟩
  · intro i hi
    have hr := (read_some hs.codeLoaded).2 i hi
    have hx := hl.1 ((x86K.observe s0).programCounter.toNat + i) (by omega) (by omega)
    simp only [X86Executable] at hx
    rw [obs_code hx] at hr
    rw [← hpc, add_ofNat, hr, List.getElem?_eq_getElem hi]
  · exact reg_bv (n := 7) (r := .rdi) (by decide) rfl hs.inputRegister
  · rw [reg_bv (n := 6) (r := .rsi) (by decide) rfl hs.lengthRegister]; rfl
  · exact reg_bv (n := 8) (r := .r8) (by decide) rfl hs.outputRegister
  · intro j hj
    have hr := (read_some hs.inputLoaded).2 j hj
    have hw := hl.2 (call.inputAddress.toNat + j) (Or.inl ⟨by omega, by omega⟩)
    rw [obs_data hw.2, toBitVec_ofNat_add, List.getElem?_eq_getElem hj] at hr
    exact hr
  · intro j hj
    have hw := hl.2 (call.outputAddress.toNat + j) (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have := hw.1
    rwa [show BitVec.ofNat 64 (call.outputAddress.toNat + j) = call.outputAddress.toBitVec + BitVec.ofNat 64 j by
      rw [← toBitVec_ofNat_add]; rfl] at this

/-- **M1**: `compileCopy` is correct on `x86K` (Kraken), for every start state that `StartCorrect` and the loader
contract describe: the run returns with the input copied to the output block. -/
theorem copy_correct : CompileCorrectLoaded x86K X86Executable X86Writable compileCopy := by
  intro α β prog compiled f enc dec arg s0 call hc hcomp hs hl hout _
  simp only [compileCopy, Option.some.injEq] at hc
  subst hc
  have heq : dec (f arg) = enc arg := by
    have := hcomp arg
    simp only [Program.run, Option.some.injEq] at this
    exact this.symm
  rw [heq] at hout ⊢
  have hC := m1_ctx hs hl hout
  obtain ⟨t1, r1, i1⟩ := entry hC
  obtain ⟨t2, r2, i2⟩ := loop hC (enc arg).length 0 t1 (by omega) i1
  obtain ⟨t, r3, ft⟩ := exit hC i2
  have hoR := hs.inRam (call.outputAddress, call.outputLength) (by simp [Call.blocks])
  simp only [x86K] at hoR
  have hpc : (x86K.observe t).programCounter = call.returnAddress := by
    show UInt64.ofBitVec t.core.pc.toBitVec = _
    rw [ft.pc]
    have := hs.returnRegister
    change (x86K.observe s0).register 15 = _ at this
    rw [obs_reg s0 15 (by decide)] at this
    exact this
  refine ⟨t, runs_trans r1 (runs_trans r2 r3), hpc, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · show (x86K.observe t).register 7 ≠ _
    rw [obs_reg t 7 (by decide)]
    show UInt64.ofBitVec (t.core.data.regs.get64 .rdi) ≠ _
    rw [ft.rdi]; decide
  · apply read_of
    intro i hi
    have hw := hl.2 (call.outputAddress.toNat + i) (Or.inr (Or.inl ⟨by omega, by omega⟩))
    rw [obs_data (s := t) (a := UInt64.ofNat (call.outputAddress.toNat + i)) (by rw [ft.code]; exact hw.2), ft.mem]
    have hn : (UInt64.ofNat (call.outputAddress.toNat + i)).toBitVec.toNat = call.outputAddress.toNat + i := by
      simp; omega
    rw [ite_eq_left (by rw [hn]; simp; omega), hn]
    simp only [UInt64.toNat_toBitVec, Nat.add_sub_cancel_left]
  · show (x86K.observe t).register 6 = _
    rw [obs_reg t 6 (by decide)]
    show UInt64.ofBitVec (t.core.data.regs.get64 .rsi) = _
    rw [ft.keep _ (by decide) (by decide) (by decide) (by decide)]
    have := hs.lengthRegister
    change (x86K.observe s0).register 6 = _ at this
    rw [obs_reg s0 6 (by decide)] at this
    exact this
  · intro a h1 _
    show (match t.code a with | some b => some b | none => _) = (match s0.code a with | some b => some b | none => _)
    rw [ft.code]
    cases s0.code a with
    | some b => rfl
    | none =>
      simp only
      rw [ft.mem, ite_eq_right]
      simp only [Outside] at h1
      simp; omega
  · intro r hr
    simp only [x86K, x86Mapping, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rw [obs_reg t r (by omega), obs_reg s0 r (by omega)]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact congrArg UInt64.ofBitVec (ft.keep _ (by decide) (by decide) (by decide) (by decide))
  · apply halt
    rw [ft.code]
    have hra := hs.returnAbsent
    have : UInt64.ofBitVec t.core.pc.toBitVec = call.returnAddress := hpc
    rw [this]
    show s0.code call.returnAddress = none
    cases h : s0.code call.returnAddress with
    | none => rfl
    | some b =>
      exfalso
      have := obs_code (s := s0) (a := call.returnAddress) (by rw [h]; rfl)
      rw [this, h] at hra
      exact absurd hra (by simp)

end X86K

/-- info: 'X86K.copy_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms X86K.copy_correct
