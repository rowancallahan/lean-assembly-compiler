-- SPDX-License-Identifier: GPL-2.0-only
import Early86
/-! # What `prep` does, from the bytes of start/base.lean, on Kraken's model of x86-64
Two theorems, for the two pieces between which the firmware runs. `entry.S` is not in them: Kraken has no words for its instructions. -/
namespace Early86
open Proven.Top X86K Code Code.Prep Asm Early
open Bytes hiding all lab nano fine Room Is memOf dm Is.fetch Is.sets Is.jumps
set_option autoImplicit false
/-- registers and memory of Kraken's state are those of `c` -/
structure Has (s : X86KState) (c : Cpu) : Prop where
  regs : ∀ k < 16, rg s.core.data k = c.reg k
  mem : memOf s = c.mem
/-- **the bytes of `prepBytes n` can be executed at `A`; `own` is all the memory that may be touched; the next instruction is the one at `A + p`** -/
structure Here (own : Nat → Prop) (A n p : Nat) (s : X86KState) : Prop where
  code : ∀ i < LEN, s.code (UInt64.ofNat (A + i)) = some ((prepBytes n).getD i 0)
  own : ∀ a < 2 ^ 64, (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome ↔ own a
  next : s.core.pc = Int64.ofNat (A + p)
theorem bytes_at : ∀ x ∈ all, x.1 + (x.2.bytes lab x.1).length ≤ (assemble prep).length ∧ ∀ i, (h : i < (x.2.bytes lab x.1).length) → (assemble prep).getD (x.1 + i) 0 = (x.2.bytes lab x.1)[i] := by decide +kernel
theorem fits : (assemble prep).length ≤ LEN := by decide +kernel
theorem left {l r : List UInt8} {i : Nat} (h : i < l.length) : (l ++ r).getD i 0 = l.getD i 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem Here.room {own A n p s} (h : Here own A n p s) : Room own A s := by
  refine ⟨fun x hx i hi => ?_, h.own⟩
  obtain ⟨b1, b2⟩ := bytes_at x hx; have f := fits
  have := h.code (x.1 + i) (by omega)
  rw [← UInt64.ofNat_add, Nat.add_assoc, this, ← b2 i hi]; unfold prepBytes pad
  rw [List.append_assoc, List.append_assoc]; exact congrArg some (left (by omega))
/-- `STOP: start`: the firmware's function for text is about to be called, with these words -/
structure Stops (p : Spots) (c c' : Cpu) : Prop where
  goes : c'.reg 14 = UInt64.ofNat (p.A - STUB) ∧ c'.reg 15 = UInt64.ofNat (p.A + HALT)
  call : c'.reg 1 = ld8 c.mem (p.T + 64) ∧ c'.reg 0 = ld8 c.mem ((ld8 c.mem (p.T + 64)).toNat + 8) ∧ c'.reg 2 = UInt64.ofNat (p.A + SAY)
/-- what must be there to say it -/
structure Voice (p : Spots) (own : Nat → Prop) (m : Base.Mem) : Prop where
  table : can own (p.T + 64) 8 ∧ p.T + 72 < 2 ^ 64 ∧ p.Away (p.T + 64) 8
  text : can own ((ld8 m (p.T + 64)).toNat + 8) 8 ∧ (ld8 m (p.T + 64)).toNat + 16 < 2 ^ 64 ∧ p.Away ((ld8 m (p.T + 64)).toNat + 8) 8
theorem jump {own A s r l c} (h : Is own A s (.jr r :: l) c) : ∃ s', Runs x86K s s' ∧ Has s' c ∧ UInt64.ofBitVec s'.core.pc.toBitVec = c.reg r := by
  obtain ⟨p, hp, hf, ok, _, _⟩ := h.fetch; simp only [fine, Bytes.fine, decide_eq_true_eq] at ok
  obtain ⟨s', e, _, e2, e3⟩ := i_jmpR s r ok hf
  exact ⟨s', runs_one e, ⟨fun k hk => by rw [e2]; exact h.regs k hk, by rw [← h.mem]; unfold memOf; rw [e2]⟩, e3.trans (h.regs r ok)⟩
theorem halt_same {p : Spots} {own Q} {c c' : Cpu} (V : Voice p own c.mem) (a : 144 ≤ p.A) (h3 : c.reg 3 = UInt64.ofNat p.A) (h13 : c.reg 13 = UInt64.ofNat p.T) (e3 : c'.reg 3 = c.reg 3) (e13 : c'.reg 13 = c.reg 13) (m : ∀ a, a < p.P ∨ p.P + PAGES * 4096 ≤ a → c'.mem a = c.mem a)
    (q : ∀ l c'', Stops p c c'' → Q (.jr 14 :: l) c'') : Gets own Q (to 9) c' := by
  obtain ⟨⟨t1, t2, t3⟩, x1, x2, x3⟩ := V; unfold Spots.Away at t3 x3
  have m1 : ld8 c'.mem (p.T + 64) = ld8 c.mem (p.T + 64) := ld_congr fun i i1 i2 => m i (by omega)
  have m2 : ld8 c'.mem ((ld8 c.mem (p.T + 64)).toNat + 8) = ld8 c.mem ((ld8 c.mem (p.T + 64)).toNat + 8) := ld_congr fun i i1 i2 => m i (by omega)
  refine halts (e3.trans h3) (e13.trans h13) a t1 t2 (by rw [m1]; exact x1) (by rw [m1]; exact x2) fun l c'' S => ?_
  obtain ⟨⟨r, rfl⟩, _, g1, g2, g3, g4, g5⟩ := S; rw [m1] at g3 g4; rw [m2] at g4
  exact q r c'' ⟨⟨g1, g2⟩, g3, g4, g5⟩
theorem at_two : all = places 0 (prep1 BACK) ++ places BACK second := by decide +kernel
/-- **the first piece.** entry.S jumps to `A` with rcx from cpuid, rbp cr4, rdi cr3, r13 the system table, rbx `A`, rsp the stack. Then AllocatePages is about to be called as UEFI 2.10, 7.2 wants it, for a processor that can what is needed; or `STOP: start` -/
theorem prep_asks {p : Spots} {own n s c} (H : Here own p.A n 0 s) (R : Has s c) (V : Voice p own c.mem) (h3 : c.reg 3 = UInt64.ofNat p.A) (h4 : c.reg 4 = UInt64.ofNat p.S) (h13 : c.reg 13 = UInt64.ofNat p.T) (a : 144 ≤ p.A)
    (st : can own (p.S + 64) 8 ∧ p.S + 72 < 2 ^ 64) (t : can own (p.T + 96) 8 ∧ p.T + 104 < 2 ^ 64 ∧ (p.T + 104 ≤ p.S + 64 ∨ p.S + 72 ≤ p.T + 96)) (e : ld8 c.mem (p.T + 96) = UInt64.ofNat p.B) (b : can own (p.B + 40) 8 ∧ p.B + 48 < 2 ^ 64 ∧ (p.B + 48 ≤ p.S + 64 ∨ p.S + 72 ≤ p.B + 40)) :
    ∃ s' c', Runs x86K s s' ∧ Has s' c' ∧ UInt64.ofBitVec s'.core.pc.toBitVec = UInt64.ofNat (p.A - STUB) ∧ (Asked p c c' ∨ Stops p c c') := by
  -- of the flags nothing is said
  let c0 : Cpu := { c with cmp := none }
  let Q : List Ins → Cpu → Prop := fun l c' => ∃ r, l = .jr 14 :: r ∧ (Asked p c c' ∨ Stops p c c')
  have g : Gets own Q prep c0 := by
    rw [whole]; exact asks (c := c0) (p := p) h3 h4 h13 a st.1 st.2 t.1 t.2.1 t.2.2 e b.1 b.2.1 b.2.2 (fun c' e3 e13 m => halt_same (c := c0) V a h3 h13 e3 e13 (fun _ _ => by rw [m]) fun l c'' S => ⟨l, rfl, .inr ⟨S.goes, S.call⟩⟩) fun l c' S => ⟨l, rfl, .inl ⟨S.mem, S.goes, S.call, S.boot, S.keep, S.can⟩⟩
  obtain ⟨s1, l, c', r1, i, r, rfl, z⟩ := gets_ok g ⟨H.room, ⟨[], 0, rfl, H.next⟩, R.regs, R.mem, fun _ _ h => by cases h⟩
  obtain ⟨s2, r2, h2, pc⟩ := jump i
  exact ⟨s2, c', runs_trans r1 r2, h2, pc.trans (z.elim (·.goes.1) (·.goes.1)), z⟩
/-- **the second piece.** AllocatePages has answered with rax, and the place `P` in the word on the stack. Then the next instruction is the first one of the gate's copy, at 64 in it, the registers are what entry.S and the base want, and the memory is as `Made` says: the tables (`window_shown`, `others_same`), the gate, the image; or `STOP: start` -/
theorem prep_builds {p : Spots} {own n D s c} (H : Here own p.A n BACK s) (R : Has s c) (V : Voice p own c.mem) (F : p.Fits own c.mem D) (h3 : c.reg 3 = UInt64.ofNat p.A) (h4 : c.reg 4 = UInt64.ofNat p.S) (h6 : c.reg 6 = UInt64.ofNat p.B) (h7 : (c.reg 7).toNat / 4096 % 2 ^ 40 * 4096 = p.C) (h13 : c.reg 13 = UInt64.ofNat p.T)
    (got : c.reg 0 = 0 → ld8 c.mem (p.S + 64) = UInt64.ofNat p.P) :
    ∃ s' c', Runs x86K s s' ∧ Has s' c' ∧ ((UInt64.ofBitVec s'.core.pc.toBitVec = UInt64.ofNat (p.tab + 0x3000 + FIRST) ∧ (ld8 c.mem p.C).toNat % 2 = 1 ∧ Ready p c c' ∧ p.Made c.mem c'.mem D (c.reg 7)) ∨ (UInt64.ofBitVec s'.core.pc.toBitVec = UInt64.ofNat (p.A - STUB) ∧ Stops p c c')) := by
  let c0 : Cpu := { c with cmp := none }
  let Q : List Ins → Cpu → Prop := fun l c' => (∃ r, l = .jr 8 :: r ∧ (ld8 c.mem p.C).toNat % 2 = 1 ∧ Ready p c c' ∧ p.Made c.mem c'.mem D (c.reg 7)) ∨ ∃ r, l = .jr 14 :: r ∧ Stops p c c'
  have g : Gets own Q second c0 := builds (c := c0) F h3 h4 h6 h7 got (fun c' e3 e13 m => halt_same (c := c0) V F.mine.1 h3 h13 e3 e13 m fun l c'' S => .inr ⟨l, rfl, S.goes, S.call⟩) fun l c' _ o R' M => .inl ⟨l, rfl, o, ⟨R'.goes, R'.base, R'.add, R'.gate, R'.boot, R'.copy, R'.system, R'.avx, R'.cr4⟩, M⟩
  obtain ⟨s1, l, c', r1, i, z⟩ := gets_ok g (s := s) ⟨H.room, ⟨_, _, at_two, H.next⟩, R.regs, R.mem, fun _ _ h => by cases h⟩
  rcases z with ⟨r, rfl, o, R', M⟩ | ⟨r, rfl, S⟩
  · obtain ⟨s2, r2, h2, pc⟩ := jump i; exact ⟨s2, c', runs_trans r1 r2, h2, .inl ⟨pc.trans R'.goes, o, R', M⟩⟩
  · obtain ⟨s2, r2, h2, pc⟩ := jump i; exact ⟨s2, c', runs_trans r1 r2, h2, .inr ⟨pc.trans S.goes.1, S⟩⟩
end Early86
