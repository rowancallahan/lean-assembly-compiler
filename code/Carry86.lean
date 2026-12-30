-- SPDX-License-Identifier: GPL-2.0-only
import Bytes
import Change86
import CarryStart
/-! # rounds.lean and the nano program from their bytes, on Kraken's x86-64
From code/Bytes.lean and code/Calls86.lean at 933a89a72, for another program and another memory; what does not speak of the base is taken from there and not repeated. Every instruction is Kraken's, also those of the nano program and `jmp r15` behind `int 0x80`. Only `int 0x80` itself is not: Kraken does not know it, and what it does is `After`. -/
namespace Carry
set_option autoImplicit true
set_option relaxedAutoImplicit false
open Proven.Top Proven.Top.Alloc X86K Code Asm JT NanoMain
open Files hiding places
open Bytes (len_same behind_at pc_nat addr_nat cbytes i_num byte_of inside away)
abbrev Mem := Base.Mem
/-- where the labels are -/
def lab (n : Nat) : Nat := ((labels (places Rounds.AT prog)).lookup n).getD 0
def all : List (Nat × Ins) := places Rounds.AT prog
/-- the same bytes as nano's compiler would write them -/
def nano (p : Nat) : Ins → List UInt8
  | .add d s => bs (C.e106 [] 1 s.toUInt64 d.toUInt64) | .or d s => bs (C.e106 [] 9 s.toUInt64 d.toUInt64) | .and d s => bs (C.e106 [] 33 s.toUInt64 d.toUInt64) | .sub d s => bs (C.e106 [] 41 s.toUInt64 d.toUInt64)
  | .cmp d s => bs (C.e106 [] 57 s.toUInt64 d.toUInt64) | .mov d s => bs (C.e106 [] 137 s.toUInt64 d.toUInt64) | .mul d s => bs (C.e130 [] d.toUInt64 s.toUInt64)
  | .shl d n => bs (C.e113 [] 4 d.toUInt64 n.toUInt64) | .shr d n => bs (C.e113 [] 5 d.toUInt64 n.toUInt64) | .cmpi d n => bs (C.e112 [] 129 7 d.toUInt64 n.toUInt64)
  | .ld d b o => bs (C.e107 [] 139 d.toUInt64 b.toUInt64 o.toUInt64) | .st b o s => bs (C.e107 [] 137 s.toUInt64 b.toUInt64 o.toUInt64)
  | .ldb d b o => bs (C.e108 [] d.toUInt64 b.toUInt64 o.toUInt64) | .stb b o s => bs (C.e109 [] s.toUInt64 b.toUInt64 o.toUInt64) | .lea d b o => bs (C.e107 [] 141 d.toUInt64 b.toUInt64 o.toUInt64)
  | .jcc c l => bs (C.e114 [] c.toUInt64 (4294967296 + lab l - (p + 6)).toUInt64) | .jmp l => bs (C.e103 (bpush [] 233) (4294967296 + lab l - (p + 5)).toUInt64) | .jr r => bs (C.e116 [] r.toUInt64)
  | i => i.bytes lab p
def fine (p : Nat) : Ins → Bool
  | .add d s | .or d s | .and d s | .sub d s | .cmp d s | .mov d s | .mul d s => d < 16 ∧ s < 16
  | .shl d n | .shr d n => d < 16 ∧ n < 64
  | .cmpi d n => d < 16 ∧ sx n.toUInt64 = off n
  | .ld d b o | .st b o d | .ldb d b o | .stb b o d | .lea d b o => d < 16 ∧ b < 16 ∧ sx o.toUInt64 = off o
  | .jcc c l => (c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) ∧ Int64.ofNat p + 6 + imm32B (4294967296 + lab l - (p + 6)).toUInt64 = Int64.ofNat (lab l)
  | .jmp l => Int64.ofNat p + 5 + imm32B (4294967296 + lab l - (p + 5)).toUInt64 = Int64.ofNat (lab l)
  | .jr r => r < 16
  | .num d n => d < 16 ∧ n < 2 ^ 64
  | .adr d l => d < 16 ∧ lab l < 2 ^ 64
  | _ => true
theorem checked : ∀ x ∈ all, x.2.bytes lab x.1 = nano x.1 x.2 ∧ fine x.1 x.2 := by unfold all lab prog; decide +kernel
/-! ## The memory -/
/-- the memory of the process as the small machine sees it -/
def memOf (s : X86KState) : Mem := fun a => if sees a 1 then (s.core.data.dmem[BitVec.ofNat 64 a]?).getD 0 else 0
/-- the flags after a comparison -/
def Flags (s : X86KState) (c : Cpu) : Prop := ∀ a b, c.cmp = some (a, b) → s.core.data.status.cf = decide (a.toNat < b.toNat) ∧ s.core.data.status.zf = (a == b)
/-- **the bytes of rounds.lean lie where they should; the 16 MiB, the work memory of the nano program, the rights and the typed words are there; where the code is, there is no data** (Kraken keeps the two apart) -/
structure Room (s : X86KState) : Prop where
  base : ∀ x ∈ all, CodeAt s (UInt64.ofNat x.1) (x.2.bytes lab x.1)
  own : ∀ a, sees a 1 → (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome
  work : ∀ a, Rounds.WORK ≤ a → a < Rounds.TOP → (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome
  bare : ∀ a, 0x80000000 ≤ a → a < 0x82000000 → ¬ sees a 1 → s.core.data.dmem[BitVec.ofNat 64 a]? = none
/-- Kraken's state `s` is the state of the abstract machine: the code to come, registers, memory, what was compared -/
structure Is (s : X86KState) (l : List Ins) (c : Cpu) : Prop where
  room : Room s
  code : ∃ pre p, all = pre ++ places p l ∧ s.core.pc = Int64.ofNat p
  regs : ∀ k < 16, rg s.core.data k = c.reg k
  mem : memOf s = c.mem
  flags : Flags s c
theorem Is.fetch {s i l c} (h : Is s (i :: l) c) : ∃ p, s.core.pc = Int64.ofNat p ∧ FetchIs s (nano p i) ∧ fine p i ∧ ∃ pre, all = pre ++ places (p + (nano p i).length) l := by
  obtain ⟨pre, p, h1, h2⟩ := h.code
  have m : (p, i) ∈ all := by rw [h1, places]; simp
  obtain ⟨e, f⟩ := checked _ m; have k := h.room.base _ m; simp only at e f k; rw [e] at k
  have le : (nano p i).length ≤ 16 := by have : ∀ x ∈ all, (nano x.1 x.2).length ≤ 16 := by unfold all prog; decide +kernel
                                         exact this _ m
  refine ⟨p, h2, ⟨_, by rw [h2, pc_nat]; exact fetch_app le k⟩, f, pre ++ [(p, i)], ?_⟩
  rw [h1, places, ← e, len_same lab (fun _ => 0)]; simp
theorem dm {s : X86KState} (h : Room s) {a : Nat} (o : sees a 1) : s.core.data.dmem[BitVec.ofNat 64 a]? = some (memOf s a) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h.own a o); simp only [memOf, o, if_true, hx, Option.getD_some]
/-- a step that changes registers only -/
theorem Is.regs' {s s' l l' c c'} {pre : List (Nat × Ins)} {p : Nat} (h : Is s l c) (e1 : s'.code = s.code) (e2 : s'.core.data.dmem = s.core.data.dmem) (q : all = pre ++ places p l') (e3 : s'.core.pc = Int64.ofNat p) (r : ∀ k < 16, rg s'.core.data k = c'.reg k) (m : c'.mem = c.mem) (f : Flags s' c') : Is s' l' c' :=
  ⟨⟨fun x hx i hi => by rw [e1]; exact h.room.base x hx i hi, by rw [e2]; exact h.room.own, by rw [e2]; exact h.room.work, by rw [e2]; exact h.room.bare⟩, ⟨_, _, q, e3⟩, r, by rw [m, ← h.mem]; unfold memOf; rw [e2], f⟩
theorem no_flags {s d x} {c : Cpu} : Flags s (c.set d x) := fun a b h => by cases h
/-- a step of the first kind: one register changes -/
theorem Is.sets {s s' i l c d x n p} {pre : List (Nat × Ins)} (h : Is s (i :: l) c) (hp : s.core.pc = Int64.ofNat p) (e : X86K.Same s s' n) (q : all = pre ++ places (p + n) l) (r : ∀ k < 16, rg s'.core.data k = if k = d then x else rg s.core.data k) : Is s' l (c.set d x) :=
  h.regs' e.code e.dmem q (by rw [e.pc, hp]; simp [Int64.ofNat_add]) (fun k hk => by rw [r k hk, h.regs k hk]; rfl) rfl no_flags
/-- a step that writes bytes -/
theorem Is.puts {s s' i l c p n a} {pre : List (Nat × Ins)} {b : List UInt8} (h : Is s (i :: l) c) (hp : s.core.pc = Int64.ofNat p) (e : s'.code = s.code) (e2 : s'.core.pc = s.core.pc + Int64.ofNat n) (q : all = pre ++ places (p + n) l) (r : s'.core.data.regs = s.core.data.regs) (w : can a b.length)
    (m : ∀ x < 2 ^ 64, s'.core.data.dmem[BitVec.ofNat 64 x]? = if a ≤ x ∧ x < a + b.length then some (b.getD (x - a) 0) else s.core.data.dmem[BitVec.ofNat 64 x]?) : Is s' l (c.put a b) := by
  have w1 := w.1; have w2 := w.2
  have some' : ∀ x < 2 ^ 64, (s.core.data.dmem[BitVec.ofNat 64 x]?).isSome → (s'.core.data.dmem[BitVec.ofNat 64 x]?).isSome := fun x hx g => by rw [m x hx]; split; rfl; exact g
  refine ⟨⟨fun x hx i hi => by rw [e]; exact h.room.base x hx i hi, fun x o => some' x (by unfold sees can at o; omega) (h.room.own x o), fun x o1 o2 => some' x (by simp only [Rounds.TOP] at o2; omega) (h.room.work x o1 o2), fun x o1 o2 o3 => by rw [m x (by omega), if_neg (by omega)]; exact h.room.bare x o1 o2 o3⟩, ⟨_, _, q, by rw [e2, hp]; simp [Int64.ofNat_add]⟩, fun k hk => ?_, ?_, fun a b h => by cases h⟩
  · have : rg s'.core.data k = rg s.core.data k := by unfold rg; rw [r]
    rw [this, h.regs k hk]; rfl
  · show _ = Base.write c.mem a b; rw [← h.mem]; funext x; unfold memOf Base.write
    by_cases hx : sees x 1
    · simp only [hx, if_true]; rw [m x (by unfold sees can at hx; omega)]; split <;> rfl
    · simp only [hx, if_false]; rw [if_neg (by unfold sees can at hx; omega)]
/-! ## The instructions -/
theorem own1 {a n : Nat} (o : sees a n) (k : Nat) (h : k < n) : sees (a + k) 1 := by unfold sees can at *; omega
/-- a jump to a label -/
theorem Is.jumps {s s' l c n} (h : Is s l c) (e1 : s'.code = s.code) (e2 : s'.core.data = s.core.data) (pl : isPlace n) (e3 : s'.core.pc = Int64.ofNat (lab n)) : Is s' (behind n) c := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (by unfold isPlace at pl; exact pl)
  obtain ⟨pre, r⟩ := behind_at n _ _ _ hq
  have : lab n = q := by unfold lab; rw [hq]; rfl
  exact h.regs' e1 (by rw [e2]) (pre := pre) (p := q) (by unfold behind; exact r) (by rw [e3, this]) (fun k hk => by rw [e2]; exact h.regs k hk) rfl (by unfold Flags; rw [e2]; exact h.flags)
/-- what one instruction does, unless it is a jump to an address in a register -/
def One (s : X86KState) (i : Ins) (l : List Ins) (c : Cpu) : Prop :=
  (∃ c', (∀ l, exec (i :: l) c = exec l c') ∧ ∃ s', Runs x86K s s' ∧ Is s' l c') ∨ (∀ l, exec (i :: l) c = .bad) ∨ ∃ n, (∀ l, exec (i :: l) c = .goes n c) ∧ (isPlace n → ∃ s', x86K.step s = some s' ∧ Is s' (behind n) c)
theorem One.set {s i l c d x} (h : ∀ l, exec (i :: l) c = exec l (c.set d x)) (g : ∃ s', x86K.step s = some s' ∧ Is s' l (c.set d x)) : One s i l c := by
  obtain ⟨s', e, k⟩ := g; exact .inl ⟨_, h, s', runs_one e, k⟩
theorem one {s i l c} (h : Is s (i :: l) c) (nj : ∀ r, i ≠ .jr r) : One s i l c := by
  obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch
  have two : ∀ (k d b : Nat), d < 16 ∧ b < 16 → (k = 1 ∨ k = 9 ∨ k = 33 ∨ k = 41) → FetchIs s (bs (C.e106 [] k.toUInt64 b.toUInt64 d.toUInt64)) → all = pre ++ places (p + 3) l →
      ∃ s', x86K.step s = some s' ∧ Is s' l (c.set d (opX k (c.reg d) (c.reg b))) := fun k d b hr hk hf q => by
    obtain ⟨s', e, sm, r⟩ := i_alu s k b d (by omega) hr.2 hr.1 hf
    exact ⟨s', e, h.sets hp sm q (by rw [← h.regs _ hr.1, ← h.regs _ hr.2]; exact r)⟩
  cases i with
  | add d b => simp only [fine, decide_eq_true_eq] at ok; exact .set (fun _ => rfl) (two 1 d b ok (by omega) hf q)
  | or d b => simp only [fine, decide_eq_true_eq] at ok; exact .set (fun _ => rfl) (two 9 d b ok (by omega) hf q)
  | and d b => simp only [fine, decide_eq_true_eq] at ok; exact .set (fun _ => rfl) (two 33 d b ok (by omega) hf q)
  | sub d b => simp only [fine, decide_eq_true_eq] at ok; exact .set (fun _ => rfl) (two 41 d b ok (by omega) hf q)
  | mov d b =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, _, r⟩ := i_mov s b d ok.2 ok.1 hf
    exact .set (fun _ => rfl) ⟨s', e, h.sets hp sm q (by rw [← h.regs _ ok.2]; exact r)⟩
  | mul d b =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r⟩ := i_imul s d b ok.1 ok.2 hf
    exact .set (fun _ => rfl) ⟨s', e, h.sets hp sm q (by rw [← h.regs _ ok.2, ← h.regs _ ok.1]; exact r)⟩
  | shl d n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r⟩ := i_shI s 4 d n (.inl rfl) ok.1 ok.2 hf
    exact .set (fun _ => rfl) ⟨s', e, h.sets hp sm q (by rw [← h.regs _ ok.1]; exact r)⟩
  | shr d n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r⟩ := i_shI s 5 d n (.inr rfl) ok.1 ok.2 hf
    exact .set (fun _ => rfl) ⟨s', e, h.sets hp sm q (by rw [← h.regs _ ok.1]; exact r)⟩
  | num d n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r⟩ := i_num s d n ok.1 ok.2 hf
    exact .set (fun _ => rfl) ⟨s', e, h.sets hp sm q r⟩
  | adr d n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r⟩ := i_num s d (lab n) ok.1 ok.2 hf
    exact .set (x := place n) (fun _ => rfl) ⟨s', e, h.sets hp sm q (by unfold place; exact r)⟩
  | lea d b n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, _, r⟩ := i_lea s d b n.toUInt64 ok.1 ok.2.1 hf
    exact .set (fun _ => rfl) ⟨s', e, h.sets hp sm q (by rw [← h.regs _ ok.2.1, ← ok.2.2]; exact r)⟩
  | cmp d b =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r, f1, f2, _⟩ := i_cmp s b d ok.2 ok.1 hf
    refine .inl ⟨_, fun _ => rfl, s', runs_one e, h.regs' sm.code sm.dmem q (by rw [sm.pc, hp]; exact (Int64.ofNat_add ..).symm) (fun k hk => (r k hk).trans (h.regs k hk)) rfl fun x y g => ?_⟩
    cases g; rw [← h.regs _ ok.1, ← h.regs _ ok.2]; exact ⟨f1, f2⟩
  | cmpi d n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r, f1, f2, _⟩ := i_cmpI s d n.toUInt64 ok.1 hf
    refine .inl ⟨_, fun _ => rfl, s', runs_one e, h.regs' sm.code sm.dmem q (by rw [sm.pc, hp]; exact (Int64.ofNat_add ..).symm) (fun k hk => (r k hk).trans (h.regs k hk)) rfl fun x y g => ?_⟩
    cases g; rw [← h.regs _ ok.1, ← ok.2]; exact ⟨f1, f2⟩
  | ld d b n =>
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : sees (c.addr b n) 8
    · have e0 : rg s.core.data b + sx n.toUInt64 = c.reg b + off n := by rw [h.regs _ ok.2.1, ok.2.2]
      obtain ⟨s', e, sm, r⟩ := i_load s d b n.toUInt64 (ld8 c.mem (c.addr b n)) ok.1 ok.2.1 (fun k hk => by
        rw [e0, addr_nat (a := c.addr b n) rfl, dm h.room (own1 o k hk), h.mem]; exact congrArg some (byte_of _ _ k hk)) hf
      exact .set (fun _ => by rw [exec, if_pos o]) ⟨s', e, h.sets hp sm q r⟩
    · exact .inr (.inl fun _ => by rw [exec, if_neg o])
  | ldb d b n =>
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : sees (c.addr b n) 1
    · have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = BitVec.ofNat 64 (c.addr b n) := by rw [h.regs _ ok.2.1, ok.2.2]; unfold Cpu.addr; apply BitVec.eq_of_toNat_eq; simp
      obtain ⟨s', e, sm, r⟩ := i_movzx s d b n.toUInt64 (c.mem (c.addr b n)) ok.1 ok.2.1 (by rw [e0, dm h.room o, h.mem]) hf
      exact .set (fun _ => by rw [exec, if_pos o]) ⟨s', e, h.sets hp sm q r⟩
    · exact .inr (.inl fun _ => by rw [exec, if_neg o])
  | st b n d =>
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : can (c.addr b n) 8
    · have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = (c.reg b + off n).toBitVec := by rw [h.regs _ ok.2.1, ok.2.2]; exact (UInt64.toBitVec_add ..).symm
      obtain ⟨s', e, e1, e2, e3, e4⟩ := i_store s d b n.toUInt64 ok.1 ok.2.1 (fun k hk => by
        rw [e0, addr_nat (a := c.addr b n) rfl, dm h.room (own1 (.inl o) k hk)]; rfl) hf
      refine .inl ⟨_, fun _ => by rw [exec, if_pos o], s', runs_one e, h.puts hp e1 e2 q e3 (by rw [Base.word_len]; exact o) fun x hx => ?_⟩
      have ins := inside x hx (c.reg b + off n) 8 rfl (by have := o.2; unfold Cpu.addr at this; omega)
      rw [e4, store8_get, e0, Base.word_len, h.regs _ ok.1]
      split
      · rename_i g; rw [ins] at g; rw [if_pos (by unfold Cpu.addr; omega), cbytes]; refine congrArg some ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by unfold Cpu.addr; omega)]; simp only [Option.map_some, Option.getD_some]
        rw [away x hx _ g.1]; rfl
      · rename_i g; rw [ins] at g; rw [if_neg (by unfold Cpu.addr; omega)]
    · exact .inr (.inl fun _ => by rw [exec, if_neg o])
  | stb b n d =>
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : can (c.addr b n) 1
    · have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = (c.reg b + off n).toBitVec := by rw [h.regs _ ok.2.1, ok.2.2]; exact (UInt64.toBitVec_add ..).symm
      obtain ⟨s', e, e1, e2, e3, e4⟩ := i_stb s d b n.toUInt64 ok.1 ok.2.1 (by
        have := addr_nat (z := c.reg b + off n) (a := c.addr b n) rfl 0; simp only [Nat.add_zero] at this
        rw [e0, show (c.reg b + off n).toBitVec = BitVec.ofNat 64 (c.addr b n) by rw [← this]; simp, dm h.room (.inl o)]; rfl) hf
      refine .inl ⟨_, fun _ => by rw [exec, if_pos o], s', runs_one e, h.puts hp e1 e2 q e3 o fun x hx => ?_⟩
      have ins := inside x hx (c.reg b + off n) 1 rfl (by have := o.2; unfold Cpu.addr at this; omega)
      rw [e4, store1_get, e0, h.regs _ ok.1]
      split
      · rename_i g; rw [ins] at g; rw [if_pos (by simp only [Cpu.addr, List.length_singleton]; omega), away x hx _ g.1]
        rw [show x - (c.reg b + off n).toNat = 0 by omega, show x - c.addr b n = 0 by unfold Cpu.addr; omega]; simp [cbyte]
      · rename_i g; rw [ins] at g; rw [if_neg (by simp only [Cpu.addr, List.length_singleton]; omega)]
    · exact .inr (.inl fun _ => by rw [exec, if_neg o])
  | jmp n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, e1, e2, e3⟩ := i_jmp s _ hf
    exact .inr (.inr ⟨n, fun _ => rfl, fun pl => ⟨s', e, h.jumps e1 e2 pl (by rw [e3, hp]; exact ok)⟩⟩)
  | jcc k n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, e1, e2, e3⟩ := i_jcc s k (by omega) _ hf
    cases hc : c.cmp with
    | none => exact .inr (.inl fun _ => by rw [exec]; simp only [hc])
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨f1, f2⟩ := h.flags a b hc
      have t : (x86Cond k).interp s.core.data.status = decide (holds k a b) := by
        rcases ok.1 with rfl | rfl | rfl | rfl <;> simp [x86Cond, CondCode.interp, holds, f1, f2, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Bool.beq_eq_decide_eq]
        by_cases q : a.toNat < b.toNat <;> simp [q] <;> omega
      rw [t] at e3
      by_cases o : holds k a b
      · exact .inr (.inr ⟨n, fun _ => by rw [exec]; simp only [hc, o, if_true], fun pl => ⟨s', e, h.jumps e1 e2 pl (by rw [e3, hp]; simp only [o, decide_true, if_true]; exact ok.2)⟩⟩)
      · exact .inl ⟨c, fun _ => by rw [exec]; simp only [hc, o, if_false], s', runs_one e, h.regs' e1 (by rw [e2]) q (by rw [e3, hp]; simp only [o, decide_false]; exact (Int64.ofNat_add ..).symm) (fun k hk => by rw [e2]; exact h.regs k hk) rfl (by unfold Flags; rw [e2]; exact h.flags)⟩
  | jr r => exact absurd rfl (nj r)
  | lab n => exact .inl ⟨c, fun _ => rfl, s, .stop, ⟨h.room, ⟨pre, p, q, hp⟩, h.regs, h.mem, h.flags⟩⟩
  | even => exact .inr (.inl fun _ => rfl)
/-- **the bytes do what the abstract machine does**, up to a jump to an address in a register -/
theorem exec_ok (rest : List Ins) : ∀ (l : List Ins) {s c}, Is s (l ++ rest) c → match exec l c with
    | .through c' => ∃ s', Runs x86K s s' ∧ Is s' rest c'
    | .goes n c' => isPlace n → ∃ s', Runs x86K s s' ∧ Is s' (behind n) c'
    | .far r l' c' => ∃ s', Runs x86K s s' ∧ Is s' (.jr r :: (l' ++ rest)) c'
    | .bad => True := by
  intro l; induction l with
  | nil => intro s c h; exact ⟨s, .stop, h⟩
  | cons i l ih =>
    intro s c h
    by_cases j : ∃ r, i = .jr r
    · obtain ⟨r, rfl⟩ := j; exact ⟨s, .stop, h⟩
    · rcases one (l := l ++ rest) h (fun r e => j ⟨r, e⟩) with ⟨c', e, s', g, k⟩ | e | ⟨n, e, k⟩
      · rw [e]; have := ih k; revert this; cases exec l c' with
        | bad => exact fun _ => trivial
        | goes n x => exact fun z pl => by obtain ⟨t, r1, r2⟩ := z pl; exact ⟨t, runs_trans g r1, r2⟩
        | through x => exact fun ⟨t, r1, r2⟩ => ⟨t, runs_trans g r1, r2⟩
        | far r l' x => exact fun ⟨t, r1, r2⟩ => ⟨t, runs_trans g r1, r2⟩
      · rw [e]; trivial
      · rw [e]; exact fun pl => by obtain ⟨t, r1, r2⟩ := k pl; exact ⟨t, runs_one r1, r2⟩
/-- a jump to the address in a register: nothing but the place changes -/
theorem far_ok {s r l c} (h : Is s (.jr r :: l) c) : ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.data = s.core.data ∧ UInt64.ofBitVec s'.core.pc.toBitVec = c.reg r := by
  obtain ⟨p, hp, hf, ok, _, _⟩ := h.fetch; simp only [fine, decide_eq_true_eq] at ok
  obtain ⟨s', e, e1, e2, e3⟩ := i_jmpR s r ok hf
  exact ⟨s', e, e1, e2, e3.trans (h.regs r ok)⟩
/-! ## A run of the nano program -/
theorem back_low {b : Nat} (h : Backs b) : 0x80000000 ≤ lab b ∧ lab b + 4 ≤ 0x800016FE ∧ lab b % 4 = 0 := by rcases h with rfl | rfl <;> (unfold lab prog; decide +kernel)
/-- the registers and the memory of a state of Kraken -/
def cpuOf (s : X86KState) : Cpu := ⟨fun k => if k < 16 then rg s.core.data k else 0, none, memOf s⟩
/-- what else is in the memory of the process: the bytes that nano's compiler makes of files/nano/change.lean, behind rounds.lean; and `int 0x80` and `jmp r15` at the gate -/
structure Loaded (E : Env) (comp : CompiledA) (code : UInt64 → Option UInt8) : Prop where
  made : compileNanoX86 (SrcC.mk text) = some comp
  prog : E.prog = coded
  low : 0x800016FE ≤ E.nano.toNat ∧ E.nano.toNat % 4 = 0
  high : E.nano.toNat + comp.code.length ≤ 0x801FF000
  bytes : ∀ i (h : i < comp.code.length), code (E.nano + i.toUInt64) = some comp.code[i]
  gate : ∀ i (h : i < 5), code (E.gate + i.toUInt64) = some ([0xCD, 0x80, 0x41, 0xFF, 0xE7] : List UInt8)[i]
/-- the machine with nothing loaded but the nano program -/
def alone (s : X86KState) (a n : Nat) : X86KState := { s with code := fun x => if a ≤ x.toNat ∧ x.toNat < a + n then s.code x else none }
def callOf (b n : Nat) : Call := ⟨place b, UInt64.ofNat Rounds.INPUT, n, UInt64.ofNat Rounds.WORK, Rounds.TOP - Rounds.WORK, UInt64.ofNat Rounds.OUTPUT, 2097152⟩
theorem un (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by simp; omega
theorem add_off (a i : Nat) : UInt64.ofNat a + i.toUInt64 = UInt64.ofNat (a + i) := by apply UInt64.toNat_inj.1; simp
theorem read_mem (o : Proven.Top.MachineState) (a : UInt64) (l : List UInt8) (h : ∀ i (hi : i < l.length), o.memory (a + i.toUInt64) = some l[i]) : readMemory o a l.length = some l := by
  unfold readMemory
  have : ∀ (l : List UInt8) (k : Nat), (∀ i (hi : i < l.length), o.memory (a + (k + i).toUInt64) = some l[i]) → (List.range' k l.length).mapM (fun j => o.memory (a + j.toUInt64)) = some l := by
    intro l; induction l with
    | nil => intro k _; rfl
    | cons b l ih =>
      intro k h; rw [List.length_cons, List.range'_succ, List.mapM_cons, show o.memory (a + k.toUInt64) = some b from h 0 (by simp), ih (k + 1) fun i hi => by have := h (i + 1) (by simp; omega); rw [show k + 1 + i = k + (i + 1) by omega]; simpa using this]; rfl
  rw [List.range_eq_range']; exact this l 0 (by simpa using h)
theorem cb (l : List UInt8) (o : Nat) (s : Proven.Top.MachineState) (h : readMemory s (UInt64.ofNat o) l.length = some l) : ∀ i (q : i < l.length), s.memory (UInt64.ofNat (o + i)) = some l[i] := by
  have g : ∀ (l : List UInt8) (k : Nat), (List.range' k l.length).mapM (fun j => s.memory (UInt64.ofNat o + j.toUInt64)) = some l → ∀ i (q : i < l.length), s.memory (UInt64.ofNat (o + (k + i))) = some l[i] := by
    intro l; induction l with
    | nil => intro k _ i q; cases q
    | cons b l ih =>
      intro k h i q; rw [List.length_cons, List.range'_succ, List.mapM_cons] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq] at h
      obtain ⟨x, h1, y, h2, rfl, rfl⟩ := h
      cases i with
      | zero => rw [add_off] at h1; exact h1
      | succ i => have := ih (k + 1) h2 i (by simpa using q); rw [show k + (i + 1) = k + 1 + i by omega]; exact this
  intro i q; unfold readMemory at h; rw [List.range_eq_range'] at h; have := g l 0 h i q; rwa [Nat.zero_add] at this
/-- the memory that a run of the nano program needs -/
def Own (a : Nat) : Prop := can a 1 ∨ (Rounds.WORK ≤ a ∧ a < Rounds.TOP)
theorem Own.lo {a} (o : Own a) : 0x82000000 ≤ a ∧ a < 0x8AC00000 := by simp only [Own, can, Rounds.WORK, Rounds.TOP] at o; omega
theorem Room.is {s} (h : Room s) {a} (o : Own a) : (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome := o.elim (fun o => h.own a (.inl o)) fun o => h.work a o.1 o.2
/-- what this machine shows of it -/
theorem shows {s : X86KState} {p n : Nat} {a : Nat} (o : p + n ≤ a ∧ a < 2 ^ 64) : (x86K.observe (alone s p n)).memory (UInt64.ofNat a) = s.core.data.dmem[BitVec.ofNat 64 a]? ∧ (alone s p n).code (UInt64.ofNat a) = none := by
  have g : (alone s p n).code (UInt64.ofNat a) = none := by
    show (if _ then _ else _) = _; rw [if_neg]; rw [un a o.2]; omega
  refine ⟨?_, g⟩
  show (match (alone s p n).code (UInt64.ofNat a) with | some b => some b | none => _) = _; rw [g]; rfl
/-- what a call is to have, in `c` -/
structure Called (c : Cpu) (b n : Nat) : Prop where
  small : n ≤ 1048576
  input : c.reg 7 = UInt64.ofNat Rounds.INPUT
  length : c.reg 6 = UInt64.ofNat n
  work : c.reg 2 = UInt64.ofNat Rounds.WORK
  top : c.reg 4 = UInt64.ofNat Rounds.TOP
  output : c.reg 8 = UInt64.ofNat Rounds.OUTPUT
  back : c.reg 15 = place b
  known : Backs b
theorem place_nat {b : Nat} (h : Backs b) : (place b).toNat = lab b := by unfold place; exact un _ (by have := back_low h; unfold lab at this; omega)
theorem started {s : X86KState} {E : Env} {comp : CompiledA} {c : Cpu} {b n : Nat} (h : Room s) (hP : Loaded E comp s.code) (r : ∀ k < 16, rg s.core.data k = c.reg k) (m : memOf s = c.mem) (pc : UInt64.ofBitVec s.core.pc.toBitVec = E.nano) (C : Called c b n) :
    let s0 := alone s E.nano.toNat comp.code.length
    StartCorrect x86K s0 (callOf b n) comp.code (Base.slice c.mem Rounds.INPUT n) ∧ LoaderMaps (machine := x86K) X86Executable X86Writable s0 (callOf b n) comp.code := by
  intro s0
  have lo := hP.low; have hi := hP.high; have sm := C.small; have bl := back_low C.known; have pl := place_nat C.known
  have len : (Base.slice c.mem Rounds.INPUT n).length = n := by simp [Base.slice]
  have pcn : (x86K.observe s0).programCounter = E.nano := pc
  have cd : ∀ i (hi : i < comp.code.length), s0.code (E.nano + i.toUInt64) = some comp.code[i] := fun i q => by
    have e : (E.nano + i.toUInt64).toNat = E.nano.toNat + i := by rw [UInt64.toNat_add]; simp; omega
    show (if _ then _ else _) = _; rw [if_pos (by rw [e]; omega)]; exact hP.bytes i q
  have sh := fun a (o : Own a) => shows (s := s) (p := E.nano.toNat) (n := comp.code.length) (a := a) (by have := o.lo; omega)
  have on : ∀ a, (Rounds.INPUT ≤ a ∧ a < Rounds.INPUT + n) ∨ (Rounds.OUTPUT ≤ a ∧ a < Rounds.OUTPUT + 2097152) ∨ (Rounds.WORK ≤ a ∧ a < Rounds.WORK + (Rounds.TOP - Rounds.WORK)) → Own a := fun a q => by
    simp only [Own, can, Rounds.INPUT, Rounds.OUTPUT, Rounds.WORK, Rounds.TOP] at *; omega
  refine ⟨⟨trivial, ?_, ?_, len.symm, by rw [len]; exact sm, ?_, ?_, ?_, ?_, ?_, ?_, by rw [pcn]; exact lo.2, ?_, (by decide : (UInt64.ofNat Rounds.WORK).toNat % 8 = 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [pcn]; refine read_mem _ _ _ fun i q => ?_
    show (match s0.code _ with | some b => some b | none => _) = _; rw [cd i q]
  · refine read_mem _ _ _ fun i q => ?_
    rw [len] at q; rw [show (callOf b n).inputAddress = UInt64.ofNat Rounds.INPUT from rfl, add_off]
    have o' : can (Rounds.INPUT + i) 1 := by simp only [can, Rounds.INPUT]; omega
    rw [(sh _ (.inl o')).1, dm h (.inl o'), m]; simp [Base.slice]
  · exact (r 15 (by decide)).trans C.back
  · exact (r 7 (by decide)).trans C.input
  · rw [len]; exact (r 6 (by decide)).trans C.length
  · exact (r 2 (by decide)).trans C.work
  · exact (r 4 (by decide)).trans (C.top.trans (by decide +kernel : UInt64.ofNat Rounds.TOP = UInt64.ofNat Rounds.WORK + (Rounds.TOP - Rounds.WORK).toUInt64))
  · exact (r 8 (by decide)).trans C.output
  · show (place b).toNat % 4 = 0; rw [pl]; exact bl.2.2
  · rw [pcn]; show _ ∨ _; simp only; rw [show (callOf b n).returnAddress = place b from rfl, pl]; omega
  · show 0x80000000 ≤ (place b).toNat ∧ (place b).toNat + 4 ≤ 0xC0000000; rw [pl]; omega
  · show (match s0.code (place b) with | some b => some b | none => s.core.data.dmem[(place b).toBitVec]?) = none
    have g : s0.code (place b) = none := by show (if _ then _ else _) = _; rw [if_neg]; rw [pl]; omega
    rw [g]; dsimp only
    rw [show (place b).toBitVec = BitVec.ofNat 64 (lab b) by rw [← pl]; simp]; exact h.bare _ bl.1 (by omega) (by unfold sees can; omega)
  · rw [pcn]; intro b hb; simp only [Call.blocks, callOf, List.mem_cons, List.not_mem_nil, or_false] at hb
    show 0x80000000 ≤ _ ∧ _ ≤ 0xC0000000
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp only
    · rw [un _ (by decide)]; simp only [Rounds.INPUT]; omega
    · decide
    · decide
    · omega
  · rw [pcn]; simp only [Call.blocks, callOf, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Proven.Top.Apart, un Rounds.INPUT (by decide), un Rounds.OUTPUT (by decide), un Rounds.WORK (by decide)]
    simp only [Rounds.INPUT, Rounds.OUTPUT, Rounds.WORK, Rounds.TOP] at *
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by simp, .nil⟩
  · intro i q; have o' : Own (Rounds.OUTPUT + i) := on _ (.inr (.inl ⟨by omega, by have : i < 2097152 := q; omega⟩))
    rw [show (callOf b n).outputAddress = UInt64.ofNat Rounds.OUTPUT from rfl, add_off, (sh _ o').1]; exact h.is o'
  · intro i q; have o' : Own (Rounds.WORK + i) := on _ (.inr (.inr ⟨by omega, by have : i < Rounds.TOP - Rounds.WORK := q; omega⟩))
    rw [show (callOf b n).workAddress = UInt64.ofNat Rounds.WORK from rfl, add_off, (sh _ o').1]; exact h.is o'
  · rw [pcn]; intro a a1 a2
    have := cd (a - E.nano.toNat) (by omega)
    rw [show E.nano + (a - E.nano.toNat).toUInt64 = UInt64.ofNat a by apply UInt64.toNat_inj.1; rw [UInt64.toNat_add]; simp; omega] at this
    show (s0.code _).isSome = true; rw [this]; rfl
  · intro a q
    have o' : Own a := on a (by simp only [callOf, un Rounds.INPUT (by decide), un Rounds.OUTPUT (by decide), un Rounds.WORK (by decide)] at q; exact q)
    exact ⟨h.is o', (sh a o').2⟩
theorem land {s n c} (h : Room s) (pl : isPlace n) (e : UInt64.ofBitVec s.core.pc.toBitVec = place n) (r : ∀ k < 16, rg s.core.data k = c.reg k) (m : memOf s = c.mem) (f : c.cmp = none) : Is s (behind n) c := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (by unfold isPlace at pl; exact pl)
  obtain ⟨pre, r'⟩ := behind_at n _ _ _ hq
  refine ⟨h, ⟨pre, q, by unfold behind; exact r', ?_⟩, r, m, fun a b h => by rw [f] at h; cases h⟩
  unfold place at e; rw [hq] at e; exact Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 e)
theorem cpuOf_reg (s : X86KState) : ∀ k < 16, rg s.core.data k = (cpuOf s).reg k := fun k hk => by show _ = if k < 16 then _ else _; rw [if_pos hk]
/-- **a run of the nano program**, on all of the memory: it comes back to the label `b`, and has done what `Gave` says -/
theorem called {s : X86KState} {E : Env} {comp : CompiledA} {c : Cpu} {b n : Nat} (h : Room s) (hP : Loaded E comp s.code) (r : ∀ k < 16, rg s.core.data k = c.reg k) (m : memOf s = c.mem) (pc : UInt64.ofBitVec s.core.pc.toBitVec = E.nano) (C : Called c b n) :
    ∃ s', Runs x86K s s' ∧ s'.code = s.code ∧ (Is s' (behind b) (cpuOf s') ∧ UInt64.ofBitVec s'.core.pc.toBitVec = place b) ∧ Gave (E.prog (Base.slice c.mem Rounds.INPUT n)) Rounds.OUTPUT c.mem (cpuOf s') := by
  obtain ⟨sc, lm⟩ := started h hP r m pc C
  have hi := hP.high
  generalize hs0 : alone s E.nano.toNat comp.code.length = s0 at sc lm
  have P0 : Part.Of (fun _ => none) s0 s := by
    subst hs0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a b g => (by change (if _ then _ else _) = _ at g; split at g; exact g; cases g), fun a => by simp [alone]⟩
  -- what holds after every end: the memory outside the work memory and the output `l` is as before
  have fin : ∀ (s1 : X86KState) (l : List UInt8), l.length ≤ 2097152 → Runs x86K s0 s1 → (x86K.observe s1).programCounter = place b → readMemory (x86K.observe s1) (UInt64.ofNat Rounds.OUTPUT) l.length = some l →
      (∀ a, Outside a (UInt64.ofNat Rounds.OUTPUT, l.length) → Outside a (UInt64.ofNat Rounds.WORK, Rounds.TOP - Rounds.WORK) → (x86K.observe s1).memory a = (x86K.observe s0).memory a) →
      ∃ s', Runs x86K s s' ∧ s'.code = s.code ∧ (Is s' (behind b) (cpuOf s') ∧ UInt64.ofBitVec s'.core.pc.toBitVec = place b) ∧ (cpuOf s').mem = Base.write c.mem Rounds.OUTPUT l ∧ ∀ k < 16, (cpuOf s').reg k = (x86K.observe s1).register k := by
    intro s1 l len e1 e2 e3 e4
    obtain ⟨s', g1, g2, g3, g4, g5⟩ := P0.runs e1
    have dm1 : ∀ a : BitVec 64, s'.core.data.dmem[a]? = s1.core.data.dmem[a]? := fun a => by rw [g2.data a]; simp
    have d0 : ∀ a : BitVec 64, s0.core.data.dmem[a]? = s.core.data.dmem[a]? := fun a => by subst hs0; rfl
    have R' : Room s' := ⟨fun x hx i q => by rw [g4]; exact h.base x hx i q, fun a q => by rw [dm1, g5, d0]; exact h.own a q, fun a q q' => by rw [dm1, g5, d0]; exact h.work a q q', fun a q q' q3 => by rw [← Option.not_isSome_iff_eq_none, dm1, g5, d0, h.bare a q q' q3]; simp⟩
    refine ⟨s', g1, g4, ⟨land R' (by rcases C.known with rfl | rfl <;> decide +kernel) (by rw [g2.pc]; exact e2) (cpuOf_reg _) rfl rfl, by rw [g2.pc]; exact e2⟩, ?_, fun k hk => ?_⟩
    · show memOf s' = _; rw [← m]; funext a; unfold memOf Base.write
      by_cases hl : sees a 1
      rotate_left; simp only [hl, if_false]; rw [if_neg (by simp only [sees, can, Rounds.OUTPUT] at *; omega)]
      simp only [hl, if_true]; rw [dm1]
      have lo : E.nano.toNat + comp.code.length ≤ a ∧ a < 2 ^ 64 := by unfold sees can at hl; omega
      have cn : s1.code (UInt64.ofNat a) = none := by rw [g3]; subst hs0; exact (shows lo).2
      have ob : (x86K.observe s1).memory (UInt64.ofNat a) = s1.core.data.dmem[BitVec.ofNat 64 a]? := by show (match s1.code _ with | some b => some b | none => _) = _; rw [cn]; rfl
      have an := un a lo.2
      rw [← ob]; split
      · rename_i q; have := cb l Rounds.OUTPUT _ e3 (a - Rounds.OUTPUT) (by omega); rw [show Rounds.OUTPUT + (a - Rounds.OUTPUT) = a by omega] at this; rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a - Rounds.OUTPUT < l.length by omega)]
      · rename_i q
        rw [e4 _ (by unfold Outside; rw [an]; dsimp only; rw [un _ (by decide)]; omega) (by unfold Outside; rw [an]; left; unfold sees can at hl; exact Nat.lt_of_lt_of_le (by omega : a < 0x83000000) (by decide))]
        subst hs0; rw [(shows lo).1]
    · show (if k < 16 then _ else _) = (if k < 16 then _ else _); rw [if_pos hk, if_pos hk]; unfold rg; rw [g2.regs]
  rw [hP.prog]
  rcases code_ends comp hP.made (Base.slice c.mem Rounds.INPUT n) s0 (callOf b n) sc lm (by show 33555255 ≤ Rounds.TOP - Rounds.WORK; decide) (by show 2 ^ 21 ≤ 2097152; decide) with ⟨s1, hc, len, e1, e2, e3, e4, e5, e6, _⟩ | ⟨s1, hc, e1, e2, e3, e4, e5, _⟩
  · obtain ⟨s', a1, a2, a3, a4, a5⟩ := fin s1 _ len e1 e2 e4 e6
    refine ⟨s', a1, a2, a3, ?_⟩; rw [hc]
    exact ⟨len, a4, (a5 7 (by decide)).trans e3, (a5 6 (by decide)).trans (e5.trans (by simp))⟩
  · obtain ⟨s', a1, a2, a3, a4, a5⟩ := fin s1 [] (by simp) e1 e2 rfl (fun a _ w => e5 a w)
    refine ⟨s', a1, a2, a3, ?_⟩; rw [hc]
    exact ⟨a4.trans (write_nil _ _), .inr ((a5 7 (by decide)).trans e3)⟩
/-! ## The system -/
/-- **what is wanted of `int 0x80`**: the code stays, the next instruction is the one behind it; registers and the 16 MiB are as `Reply` says; no address gains or loses memory -/
structure After (E : Env) (o : List Order) (s : X86KState) (a : Ask) (s' : X86KState) : Prop where
  code : s'.code = s.code
  pc : s'.core.pc = s.core.pc + 2
  does : Reply E o (cpuOf s) a (cpuOf s')
  there : ∀ x : BitVec 64, (s'.core.data.dmem[x]?).isSome = (s.core.data.dmem[x]?).isSome
/-- **From `s` on, whatever the system answers, Kraken comes to a state in `Q`, or to the last run of the nano program that is looked at; it never does what it must not.** As `Leads` in proofs/Carry.lean, but each step is Kraken's, except `int 0x80` at the gate -/
inductive Goes (E : Env) (Good : List Order → Prop) (Q : X86KState → List Order → Prop) : X86KState → List Order → Bool → Nat → Prop
  | here {s o f k} : Q s o → Goes E Good Q s o f k
  | runs {s s' o f k} : Runs x86K s s' → Goes E Good Q s' o f k → Goes E Good Q s o f k
  | ask {s o k a} : UInt64.ofBitVec s.core.pc.toBitVec = E.gate → CodeAt s E.gate [0xCD, 0x80] → Asks E (cpuOf s) a → Good (o ++ a.orders) →
      (∀ s', After E o s a s' → Goes E Good Q s' (if (cpuOf s').reg 0 = 0 then o ++ a.orders else o) ((cpuOf s').reg 0 ≠ 0) k) → Goes E Good Q s o false k
  | last {s o f} : UInt64.ofBitVec s.core.pc.toBitVec = E.nano → Goes E Good Q s o f 0
  | nano {s t s' o f k} : UInt64.ofBitVec s.core.pc.toBitVec = E.nano → x86K.step s = some t → Runs x86K t s' → Goes E Good Q s' o f k → Goes E Good Q s o f (k + 1)
/-- `jmp r15` behind `int 0x80` is Kraken's again -/
theorem gate_ok {E : Env} {comp : CompiledA} {s : X86KState} (hP : Loaded E comp s.code) (pc : s.core.pc = Int64.ofBitVec E.gate.toBitVec + 2) : ∃ s', x86K.step s = some s' ∧ s'.code = s.code ∧ s'.core.data = s.core.data ∧ UInt64.ofBitVec s'.core.pc.toBitVec = rg s.core.data 15 := by
  have f := i_jmpR s 15 (by decide); rw [show bs (C.e116 [] (Nat.toUInt64 15)) = [0x41, 0xFF, 0xE7] by decide +kernel] at f
  refine f ⟨fetchRest s.code (E.gate + 2) 3, ?_⟩
  have e : UInt64.ofBitVec s.core.pc.toBitVec = E.gate + 2 := by rw [pc]; apply UInt64.toBitVec_inj.1; simp
  rw [e]; refine fetch_app (by decide) fun i hi => ?_
  have hi : i < 3 := hi
  have := hP.gate (i + 2) (by omega)
  rw [show E.gate + 2 + i.toUInt64 = E.gate + (i + 2).toUInt64 by apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add]; simp; omega, this]
  rcases i with _ | _ | _ | i <;> first | rfl | omega
theorem Room.kept {s s'} (h : Room s) (c : s'.code = s.code) (d : ∀ x : BitVec 64, (s'.core.data.dmem[x]?).isSome = (s.core.data.dmem[x]?).isSome) : Room s' :=
  ⟨fun x hx i q => by rw [c]; exact h.base x hx i q, fun a q => by rw [d]; exact h.own a q, fun a q q' => by rw [d]; exact h.work a q q', fun a q q' q3 => by rw [← Option.not_isSome_iff_eq_none, d, h.bare a q q' q3]; simp⟩
/-- what the system sees in the registers -/
theorem Asks.as {E : Env} {c c' : Cpu} {a} (h : Asks E c a) (r : ∀ k < 16, c'.reg k = c.reg k) (m : c'.mem = c.mem) : Asks E c' a := by
  cases h with
  | read a b d e f => exact .read (by rw [r _ (by decide)]; exact a) b (by rw [r _ (by decide)]; exact d) (by rw [r _ (by decide)]; exact e) f
  | write a b d e f => rw [← m]; exact .write (by rw [r _ (by decide)]; exact a) b (by rw [r _ (by decide)]; exact d) (by rw [r _ (by decide)]; exact e) f
  | flush a => exact .flush (by rw [r _ (by decide)]; exact a)
/-- no run changes the code -/
theorem runs_code {s s' : X86KState} (r : Runs x86K s s') : s'.code = s.code := by
  obtain ⟨_, _, _, a, _⟩ := (show Part.Of (fun _ => none) s s from ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ g => g, fun a => by simp⟩).runs r; exact a
/-- **what the small machine does, the bytes do** -/
theorem goes {E : Env} {comp : CompiledA} {Good : List Order → Prop} {Q : World → Prop} {w : World} (L : Leads E Good Q w) : ∀ {s : X86KState}, Loaded E comp s.code → Is s w.code w.cpu →
    Goes E Good (fun s o => ∃ w, Q w ∧ w.log = o ∧ Is s w.code w.cpu ∧ Loaded E comp s.code) s w.log w.failed w.runs := by
  induction L with
  | here q => exact fun hP h => .here ⟨_, q, rfl, h, hP⟩
  | through e _ ih =>
    intro s hP h; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', r, h'⟩ := this
    exact .runs r (ih (by rw [runs_code r]; exact hP) h')
  | goes e pl _ ih =>
    intro s hP h; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', r, h'⟩ := this pl
    exact .runs r (ih (by rw [runs_code r]; exact hP) h')
  | far e _ ih =>
    intro s hP h; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', r, h'⟩ := this
    exact .runs r (ih (by rw [runs_code r]; exact hP) h')
  | @back l c o f k r n e pl _ ih =>
    intro s hP h; obtain ⟨s', st, e1, e2, e3⟩ := far_ok h
    refine .runs (runs_one st) (ih (by rw [e1]; exact hP) ?_)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (by unfold isPlace at pl; exact pl)
    refine h.jumps e1 e2 pl ?_
    rw [e] at e3; unfold place at e3; exact Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 e3)
  | @ask l c o k r n a e1 e2 pl hA g _ ih =>
    intro s hP h; obtain ⟨s1, st, c1, c2, c3⟩ := far_ok h; simp only at c3
    have h1 : ∀ k < 16, rg s1.core.data k = c.reg k := fun k hk => by rw [c2]; exact h.regs k hk
    have m1 : memOf s1 = c.mem := by rw [← h.mem]; unfold memOf; rw [c2]
    have r1 : ∀ k < 16, (cpuOf s1).reg k = c.reg k := fun k hk => (cpuOf_reg s1 k hk).symm.trans (h1 k hk)
    have hP1 : Loaded E comp s1.code := by rw [c1]; exact hP
    have R1 : Room s1 := h.room.kept c1 fun x => by rw [c2]
    have pc1 : UInt64.ofBitVec s1.core.pc.toBitVec = E.gate := c3.trans e1
    refine .runs (runs_one st) (.ask pc1 (fun i hi => ?_) (hA.as r1 m1) g fun s2 A => ?_)
    · have hi : i < 2 := hi
      have := hP1.gate i (by omega); rw [this]; rcases i with _ | _ | i <;> first | rfl | omega
    have hP2 : Loaded E comp s2.code := by rw [A.code]; exact hP1
    obtain ⟨s3, st3, d1, d2, d3⟩ := gate_ok hP2 (by rw [A.pc, ← pc1]; rfl)
    -- the answer, as the small machine sees it
    let c' : Cpu := ⟨fun k => if k < 16 then rg s2.core.data k else c.reg k, none, memOf s2⟩
    have y : ∀ k < 16, c'.reg k = rg s2.core.data k := fun k hk => if_pos hk
    have R := A.does
    have rp : Reply E o c a c' := by
      refine ⟨fun i hi => ?_, fun b hb => ?_, fun hb => (R.other hb).trans m1⟩
      · by_cases q : i < 16
        · rw [y i q, cpuOf_reg _ i q, R.regs i hi, r1 i q]
        · exact if_neg q
      · obtain ⟨g1, g2⟩ := R.read b hb; rw [r1 6 (by decide)] at g1 g2
        exact ⟨fun i hi => (g1 i hi).trans (congrFun m1 i), fun z => g2 (by rw [← cpuOf_reg _ 0 (by decide), ← y 0 (by decide)]; exact z)⟩
    have z : (cpuOf s2).reg 0 = c'.reg 0 := by rw [← cpuOf_reg _ 0 (by decide), y 0 (by decide)]
    have R3 : Room s3 := (R1.kept A.code A.there).kept d1 fun x => by rw [d2]
    have fin := ih c' rp (s := s3) (by rw [d1]; exact hP2) (land R3 pl (by
      rw [d3, cpuOf_reg _ 15 (by decide), R.regs 15 (by decide), r1 15 (by decide), e2]) (fun k hk => by rw [d2]; exact (y k hk).symm) (by unfold memOf; rw [d2]; rfl) rfl)
    rw [z]; exact .runs (runs_one st3) fin
  | last e =>
    intro s hP h; obtain ⟨s1, st, c1, c2, c3⟩ := far_ok h
    exact .runs (runs_one st) (.last (c3.trans e))
  | @run l c o f k r n b known e small r7 r6 r2 r4 r8 r15 _ ih =>
    intro s hP h; obtain ⟨s1, st, c1, c2, c3⟩ := far_ok h
    have hP1 : Loaded E comp s1.code := by rw [c1]; exact hP
    obtain ⟨s2, d1, d2, ⟨d3, dp⟩, d4⟩ := called (h.room.kept c1 fun x => by rw [c2]) hP1 (fun k hk => by rw [c2]; exact h.regs k hk) (by rw [← h.mem]; unfold memOf; rw [c2]) (c3.trans e) ⟨small, r7, r6, r2, r4, r8, r15, known⟩
    cases d1 with
    | stop =>
      have := congrArg UInt64.toNat ((c3.trans e).symm.trans dp); rw [place_nat known] at this
      have := hP.low; have := back_low known; omega
    | step a b => exact .runs (runs_one st) (.nano (c3.trans e) a b (ih _ d4 (by rw [d2]; exact hP1) d3))
/-- a run that ends in `Q` may run on from there -/
theorem Goes.on {E Good} {Q Q' : X86KState → List Order → Prop} (h : ∀ s o, Q s o → ∃ s', Runs x86K s s' ∧ Q' s' o) {s o f k} (g : Goes E Good Q s o f k) : Goes E Good Q' s o f k := by
  induction g with
  | here q => obtain ⟨s', r, q'⟩ := h _ _ q; exact .runs r (.here q')
  | runs r _ ih => exact .runs r ih
  | ask a b c d _ ih => exact .ask a b c d ih
  | last a => exact .last a
  | nano a b c _ ih => exact .nano a b c ih
/-! ## The first two instructions, which differ from command to command -/
/-- `movabs r10, n` and `jmp` to rounds.lean, at 0x80000000, in each program of run.S -/
def head (n : Nat) : List UInt8 := ([rex 1 0 10, (0xB8 + 10 % 8).toUInt8] ++ le8 n) ++ bs (C.e103 (bpush [] 233) 4081)
theorem head_ok {s : X86KState} {n : Nat} (hn : n < 2 ^ 64) (pc : UInt64.ofBitVec s.core.pc.toBitVec = 0x80000000) (h : CodeAt s 0x80000000 (head n)) :
    ∃ s' : X86KState, Runs x86K s s' ∧ s'.code = s.code ∧ s'.core.data.dmem = s.core.data.dmem ∧ UInt64.ofBitVec s'.core.pc.toBitVec = UInt64.ofNat Rounds.AT ∧ ∀ k < 16, rg s'.core.data k = if k = 10 then UInt64.ofNat n else rg s.core.data k := by
  have l1 : ([rex 1 0 10, (0xB8 + 10 % 8).toUInt8] ++ le8 n).length = 10 := rfl
  have l2 : (bs (C.e103 (bpush [] 233) 4081)).length = 5 := by decide +kernel
  have p0 : s.core.pc = Int64.ofNat 0x80000000 := Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 pc)
  have part : CodeAt s 0x80000000 ([rex 1 0 10, (0xB8 + 10 % 8).toUInt8] ++ le8 n) := fun i hi => by
    rw [h i (by unfold head; rw [List.length_append]; omega)]; unfold head; exact congrArg some (List.getElem_append_left hi)
  obtain ⟨s1, e1, sm, r⟩ := i_num s 10 n (by decide) hn ⟨_, by rw [pc]; exact fetch_app (by rw [l1]; decide) part⟩
  have p1 : UInt64.ofBitVec s1.core.pc.toBitVec = 0x8000000A := by rw [sm.pc, p0]; decide +kernel
  have next : CodeAt s1 0x8000000A (bs (C.e103 (bpush [] 233) 4081)) := fun i hi => by
    rw [sm.code, show (0x8000000A : UInt64) + i.toUInt64 = 0x80000000 + (10 + i).toUInt64 by apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add]; simp; omega, h (10 + i) (by unfold head; rw [List.length_append, l1]; omega)]
    unfold head; refine congrArg some ?_; rw [List.getElem_append_right (by rw [l1]; omega)]; simp only [l1, Nat.add_sub_cancel_left]
  obtain ⟨s2, e2, c1, c2, c3⟩ := i_jmp s1 4081 ⟨_, by rw [p1]; exact fetch_app (by rw [l2]; decide) next⟩
  exact ⟨s2, runs_trans (runs_one e1) (runs_one e2), c1.trans sm.code, by rw [c2, sm.dmem], by rw [c3, show s1.core.pc = Int64.ofNat 0x8000000A from Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 p1)]; decide +kernel, fun k hk => by rw [c2]; exact r k hk⟩
/-- **where such a process stands**: at its first instruction, and the first two are these; or at the first of rounds.lean, with the number of the command in r10. So run.S starts it for `cp`, and `save` for `touch` -/
def Starts (cmd : Cmd) (s : X86KState) : Prop :=
  (UInt64.ofBitVec s.core.pc.toBitVec = 0x80000000 ∧ CodeAt s 0x80000000 (head cmd.byte.toNat)) ∨ (UInt64.ofBitVec s.core.pc.toBitVec = UInt64.ofNat Rounds.AT ∧ rg s.core.data 10 = UInt64.ofNat cmd.byte.toNat)
theorem Starts.runs {cmd : Cmd} {s : X86KState} (h : Starts cmd s) :
    ∃ s' : X86KState, Runs x86K s s' ∧ s'.code = s.code ∧ s'.core.data.dmem = s.core.data.dmem ∧ UInt64.ofBitVec s'.core.pc.toBitVec = UInt64.ofNat Rounds.AT ∧ ∀ k < 16, rg s'.core.data k = if k = 10 then UInt64.ofNat cmd.byte.toNat else rg s.core.data k := by
  rcases h with ⟨pc, first⟩ | ⟨pc, r⟩
  · exact head_ok (by have := cmd.byte.toNat_lt; omega) pc first
  · exact ⟨s, .stop, rfl, rfl, pc, fun k _ => by split; · rename_i e; rw [e]; exact r
                                                 · rfl⟩
/-- **The bytes of rounds.lean, with the bytes that nano's compiler makes of files/nano/change.lean, do what is typed**, on Kraken's x86-64, from the first instruction of the process on, with what `sys` gives it (`Fresh`). Whatever the system answers (`After`), and however many runs of the nano program are looked at:
- they ask for a flush first, and then each write and each flush is the next one of the orders of `change`, for the operation that `wanted` says, with its bytes, in their order, and in the workspace; if the words are unclear, for nothing at all;
- they ask for nothing after an answer that is not 0;
- if they come to the end with 0 in r8, the words mean an operation, and all its orders are done; if with 1 to 6, nothing was written; if the words are unclear, r8 is the reason, or 8.
That they come to the end is not said. That there is such a beginning, and an answer to each request: `state_some`, `after_some`. -/
theorem typed86 {E : Env} {n : Nat} {old : List UInt8} {cmd : Cmd} {words : List _root_.Text} {comp : CompiledA} (hD : Full E.disk) (range : n < 2 ^ 32) {s : X86KState} (room : Room s) (loaded : Loaded E comp s.code) (starts : Starts cmd s) (given : Fresh E n old words (cpuOf s)) (k : Nat) :
    Goes E (Early (Meant E n old cmd words))
      (fun s o => UInt64.ofBitVec s.core.pc.toBitVec = E.stop ∧ (rg s.core.data 8 = 0 → ∃ os, o = .flush :: os ∧ Meant E n old cmd words os) ∧ (rg s.core.data 8 ≠ 0 → (rg s.core.data 8).toNat ≤ 6 → o = [.flush]) ∧
        ∀ u, wanted old cmd words = .error u → o = [] ∧ (rg s.core.data 8 = UInt64.ofNat u.code ∨ rg s.core.data 8 = 8)) s [] false k := by
  have P : Follows E.prog Change.m := by rw [loaded.prog]; exact coded_part
  obtain ⟨s1, r1, c1, d1, p1, g1⟩ := starts.runs
  have m1 : memOf s1 = memOf s := by unfold memOf; rw [d1]
  have h : Is s1 prog (cpuOf s1) := ⟨room.kept c1 fun x => by rw [d1], ⟨[], Rounds.AT, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 p1)⟩, cpuOf_reg s1, rfl, fun a b h => by cases h⟩
  have rr : ∀ k < 16, k ≠ 10 → (cpuOf s1).reg k = (cpuOf s).reg k := fun k hk ne => (cpuOf_reg _ k hk).symm.trans ((g1 k hk).trans ((if_neg ne).trans (cpuOf_reg _ k hk)))
  have F : Fresh E n old words (cpuOf s1) := by
    have m1 : (cpuOf s1).mem = (cpuOf s).mem := m1
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6⟩ := given
    exact ⟨a1, a2, a3, by rw [rr 7 (by decide) (by decide)]; exact a4, by rw [rr 6 (by decide) (by decide)]; exact a5, by rw [m1]; exact a6, a7, a8, by rw [m1]; exact a9, by rw [m1]; exact b1, b2, b3, by rw [m1]; exact b4, by rw [m1]; exact b5, b6⟩
  refine .runs r1 ((goes (comp := comp) (spoken_typed hD P range F ((cpuOf_reg _ 10 (by decide)).symm.trans ((g1 10 (by decide)).trans (if_pos rfl))) k) (by rw [c1]; exact loaded) h).on fun s o ⟨w, ⟨⟨r, l, e, st⟩, z1, z2, z3⟩, lg, i, _⟩ => ?_)
  rw [e] at i; obtain ⟨s', a, _, c2, c3⟩ := far_ok i
  have r8 : rg s'.core.data 8 = w.cpu.reg 8 := by rw [c2]; exact i.regs 8 (by decide)
  exact ⟨s', runs_one a, c3.trans st, by rw [r8, ← lg]; exact z1, by rw [r8, ← lg]; exact z2, by rw [r8, ← lg]; exact z3⟩
/-! ## The assumptions can be met -/
/-- each memory that one can say is one of Kraken's -/
theorem mem_some (f : BitVec 64 → Option UInt8) : ∃ m : DataMem, ∀ x : BitVec 64, m[x]? = f x := by
  have : ∀ n : Nat, ∃ m : DataMem, ∀ x : BitVec 64, m[x]? = if x.toNat < n then f x else none := by
    intro n; induction n with
    | zero => exact ⟨∅, fun x => by simp⟩
    | succ n ih =>
      obtain ⟨m, h⟩ := ih
      by_cases hn : n < 2 ^ 64
      · cases e : f (BitVec.ofNat 64 n) with
        | none =>
          refine ⟨m, fun x => ?_⟩; rw [h]
          by_cases q : x.toNat = n
          · have : x = BitVec.ofNat 64 n := by apply BitVec.eq_of_toNat_eq; simp; omega
            rw [if_neg (by omega), if_pos (by omega), this, e]
          · by_cases q' : x.toNat < n
            · rw [if_pos q', if_pos (by omega)]
            · rw [if_neg q', if_neg (by omega)]
        | some b =>
          refine ⟨m.insert (BitVec.ofNat 64 n) b, fun x => ?_⟩; rw [Std.ExtHashMap.getElem?_insert, h]
          by_cases q : x.toNat = n
          · have : x = BitVec.ofNat 64 n := by apply BitVec.eq_of_toNat_eq; simp; omega
            rw [if_pos (by simp [this]), if_pos (by omega), this, e]
          · rw [if_neg (by simp only [beq_iff_eq]; intro g; apply q; rw [← g]; simp; omega)]
            by_cases q' : x.toNat < n
            · rw [if_pos q', if_pos (by omega)]
            · rw [if_neg q', if_neg (by omega)]
      · exact ⟨m, fun x => by rw [h, if_pos (by omega), if_pos (by omega)]⟩
  obtain ⟨m, h⟩ := this (2 ^ 64); exact ⟨m, fun x => by rw [h, if_pos x.isLt]⟩
/-- the bytes that this file speaks of are those that `lean --run files/process/rounds.lean` writes -/
theorem all_bytes : all.flatMap (fun x => x.2.bytes lab x.1) = Rounds.bytes Rounds.code := by unfold all lab prog; rfl
theorem all_length : (Rounds.bytes Rounds.code).length = 1790 := by decide +kernel
theorem image : ∀ x ∈ all, 0x80001000 ≤ x.1 ∧ x.1 + (x.2.bytes lab x.1).length ≤ 0x800016FE ∧ ((Rounds.bytes Rounds.code).drop (x.1 - 0x80001000)).take (x.2.bytes lab x.1).length = x.2.bytes lab x.1 := by unfold all lab prog; decide +kernel
/-- the code of such a process: the beginning, `int 0x80` and `jmp r15`, rounds.lean, the nano program -/
def coding (cmd : Cmd) (nano : List UInt8) (a : Nat) : Option UInt8 :=
  if 0x80002000 ≤ a then nano[a - 0x80002000]? else if 0x80001000 ≤ a then (Rounds.bytes Rounds.code)[a - 0x80001000]? else if 0x80000010 ≤ a then ([0xCD, 0x80, 0x41, 0xFF, 0xE7] : List UInt8)[a - 0x80000010]? else if 0x80000000 ≤ a then (head cmd.byte.toNat)[a - 0x80000000]? else none
/-- it has no data but the 16 MiB, the work memory, its rights and the typed words, no code behind `n` bytes of nano's program, and never both at one address -/
def Tight (s : X86KState) (n : Nat) : Prop := (∀ (x : BitVec 64), (s.core.data.dmem[x]?).isSome → sees x.toNat 1 ∨ (Rounds.WORK ≤ x.toNat ∧ x.toNat < Rounds.TOP)) ∧ (∀ (a : UInt64), (s.code a).isSome → 0x80000000 ≤ a.toNat ∧ a.toNat < 0x80002000 + n) ∧ (∀ a < 2 ^ 64, (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome → s.code (UInt64.ofNat a) = none)
/-- **for each typed line of less than 1 MiB there is a state of Kraken as `typed86` wants it**, if nano's compiler takes the text and what it gives fits in front of the rights -/
theorem state_some (some_state : X86KState) (first : Nat) (D : Files.Disk) {n : Nat} {old : List UInt8} {cmd : Cmd} {words : List _root_.Text} {comp : CompiledA} (range : n < 2 ^ 32) (room : old.length ≤ 2097152) (small : (spoken words).length + 1 < 2 ^ 20) (ends : ∀ w ∈ words, 0 ∉ w) (made : compileNanoX86 (SrcC.mk text) = some comp) (fits : comp.code.length ≤ 0x100000) :
    ∃ (E : Env) (s : X86KState), (E.first = first ∧ E.disk = D) ∧ Room s ∧ Loaded E comp s.code ∧ UInt64.ofBitVec s.core.pc.toBitVec = 0x80000000 ∧ CodeAt s 0x80000000 (head cmd.byte.toNat) ∧ Fresh E n old words (cpuOf s) ∧ Tight s comp.code.length := by
  let E : Env := ⟨coded, UInt64.ofNat Rounds.GATE, UInt64.ofNat Rounds.NANO, UInt64.ofNat Rounds.STOP, first, n, D⟩
  obtain ⟨c, G⟩ := fresh_some E old words rfl rfl rfl (by show n < _; omega) room small ends
  generalize hm : c.mem = m at *
  obtain ⟨d, hd⟩ := mem_some fun x => if sees x.toNat 1 ∨ (Rounds.WORK ≤ x.toNat ∧ x.toNat < Rounds.TOP) then some (m x.toNat) else none
  let s : X86KState := { some_state with code := fun x => coding cmd comp.code x.toNat, core := { some_state.core with pc := Int64.ofNat 0x80000000, data := { some_state.core.data with dmem := d, regs := (some_state.core.data.regs.set64 (x86Reg 6) (UInt64.ofNat (spoken words).length).toBitVec).set64 (x86Reg 7) (0x81000000 : UInt64).toBitVec } } }
  have ds : ∀ a < 2 ^ 64, s.core.data.dmem[BitVec.ofNat 64 a]? = if sees a 1 ∨ (Rounds.WORK ≤ a ∧ a < Rounds.TOP) then some (m a) else none := fun a ha => by
    show d[BitVec.ofNat 64 a]? = _; rw [hd]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have mm : ∀ a, sees a 1 → memOf s a = m a := fun a o => by
    unfold memOf; rw [if_pos o, ds a (by unfold sees can at o; omega), if_pos (.inl o)]; rfl
  have hl : (head cmd.byte.toNat).length = 15 := by unfold head; rw [List.length_append, show (bs (C.e103 (bpush [] 233) 4081)).length = 5 by decide +kernel]; rfl
  have len := all_length
  have low : ∀ a, ¬ (0x80000000 ≤ a ∧ a < 0x80002000 + comp.code.length) → coding cmd comp.code a = none := fun a h => by
    unfold coding; split
    · exact List.getElem?_eq_none (by omega)
    repeat (split; · omega)
    rfl
  refine ⟨E, s, ⟨rfl, rfl⟩, ⟨fun x hx i hi => ?_, fun a o => ?_, fun a o1 o2 => ?_, fun a o1 o2 o3 => ?_⟩, ⟨made, rfl, by show _ ≤ (UInt64.ofNat Rounds.NANO).toNat ∧ (UInt64.ofNat Rounds.NANO).toNat % 4 = 0; decide, by show (UInt64.ofNat Rounds.NANO).toNat + _ ≤ _; rw [un _ (by decide)]; simp only [Rounds.NANO]; omega, fun i h => ?_, fun i h => ?_⟩, (by decide +kernel : UInt64.ofBitVec (Int64.ofNat 0x80000000).toBitVec = 0x80000000), fun i hi => ?_, ?_, fun x hx => ?_, fun a ha => ?_, fun a ha h => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := image x hx
    have e : (UInt64.ofNat x.1 + i.toUInt64).toNat = x.1 + i := by rw [add_off]; exact un _ (by omega)
    show coding _ _ _ = _; unfold coding; rw [e, if_neg (by omega), if_pos (by omega)]
    have := congrArg (·[i]?) g3; rw [List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem hi] at this
    rw [← this, show x.1 + i - 0x80001000 = x.1 - 0x80001000 + i by omega]
  · rw [ds a (by unfold sees can at o; omega), if_pos (.inl o)]; rfl
  · rw [ds a (by simp only [Rounds.TOP] at o2; omega), if_pos (.inr ⟨o1, o2⟩)]; rfl
  · rw [ds a (by omega), if_neg]; rintro (z | z); exact o3 z; simp only [Rounds.WORK, Rounds.TOP] at z; omega
  · have e : (UInt64.ofNat Rounds.NANO + i.toUInt64).toNat = 0x80002000 + i := by rw [add_off]; exact un _ (by simp only [Rounds.NANO]; omega)
    show coding _ _ (UInt64.ofNat Rounds.NANO + i.toUInt64).toNat = _; unfold coding; rw [e, if_pos (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem h
  · have e : (UInt64.ofNat Rounds.GATE + i.toUInt64).toNat = 0x80000010 + i := by rw [add_off]; exact un _ (by simp only [Rounds.GATE]; omega)
    show coding _ _ (UInt64.ofNat Rounds.GATE + i.toUInt64).toNat = _; unfold coding; rw [e, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem h
  · have e : ((0x80000000 : UInt64) + i.toUInt64).toNat = 0x80000000 + i := by rw [show (0x80000000 : UInt64) = UInt64.ofNat 0x80000000 from rfl, add_off]; exact un _ (by omega)
    show coding _ _ _ = _; unfold coding; rw [e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem hi
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6⟩ := G; rw [hm] at a6 a9 b1 b4 b5
    have rr := fun k (hk : k < 16) => (rgs (some_state.core.data.regs.set64 (x86Reg 6) (UInt64.ofNat (spoken words).length).toBitVec) 7 k (by decide) hk (0x81000000 : UInt64).toBitVec)
    have num8 : ∀ b x, (∀ i, b ≤ i → i < b + 8 → sees i 1) → ld8 m b = x → ld8 (memOf s) b = x := fun b x o h => by rw [← h]; exact ld_congr fun i i1 i2 => mm i (o i i1 i2)
    refine ⟨a1, a2, a3, ?_, ?_, (Base.slice_congr fun i i1 i2 => mm i (by unfold sees; omega)).trans a6, a7, a8, num8 _ _ (fun i i1 i2 => by unfold sees; omega) a9, num8 _ _ (fun i i1 i2 => by unfold sees; omega) b1, b2, b3, num8 _ _ (fun i i1 i2 => by unfold sees can; omega) b4, fun i hi => (mm _ (by unfold sees can; omega)).trans (b5 i hi), b6⟩
    · rw [← cpuOf_reg _ 7 (by decide)]; exact (rr 7 (by decide)).trans (if_pos rfl)
    · rw [← cpuOf_reg _ 6 (by decide)]; exact (rr 6 (by decide)).trans ((if_neg (by decide)).trans ((rgs some_state.core.data.regs 6 6 (by decide) (by decide) _).trans (if_pos rfl)))
  · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 hx; have e : d[x]? = some b := e; rw [hd] at e; exact Classical.byContradiction fun z => by rw [if_neg z] at e; cases e
  · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 ha; have e : coding cmd comp.code a.toNat = some b := e; exact Classical.byContradiction fun z => by rw [low _ z] at e; cases e
  · rw [ds a ha] at h; split at h
    · rename_i z; show coding _ _ (UInt64.ofNat a).toNat = none; rw [un a ha]; refine low a ?_
      simp only [sees, can, Rounds.WORK, Rounds.TOP] at z; omega
    · cases h
/-- **each request can be answered, with 0 and with anything else** -/
theorem after_some {E : Env} {o : List Order} {s : X86KState} {a : Ask} (room : Room s) (x : UInt64) (asks : Asks E (cpuOf s) a) (h : ∀ b, a = .read b → (done E.disk o b).length = 512) : ∃ s', After E o s a s' ∧ (cpuOf s').reg 0 = x := by
  obtain ⟨c', R, r0⟩ := reply_some (E := E) (o := o) (c := cpuOf s) (a := a) x h
  obtain ⟨d, hd⟩ := mem_some fun y => if sees y.toNat 1 then some (c'.mem y.toNat) else s.core.data.dmem[y]?
  let s' : X86KState := { s with core := { s.core with pc := s.core.pc + 2, data := { s.core.data with dmem := d, regs := s.core.data.regs.set64 (x86Reg 0) x.toBitVec } } }
  have rr : ∀ k < 16, rg s'.core.data k = if k = 0 then x else rg s.core.data k := fun k hk => rgs s.core.data.regs 0 k (by decide) hk x.toBitVec
  have out : ∀ y, ¬ sees y 1 → c'.mem y = 0 := fun y hy => by
    have z : (cpuOf s).mem y = 0 := if_neg hy
    cases asks with
    | read e1 e2 e3 e4 e5 =>
      rename_i b a; rw [← z]; refine (R.read b rfl).1 y ?_
      have : ((cpuOf s).reg 6).toNat = a := by rw [e4]; exact un _ (by have := e5.2; omega)
      rw [this]; unfold sees can at *; omega
    | write _ _ _ _ _ => rw [R.other (by simp)]; exact z
    | flush _ => rw [R.other (by simp)]; exact z
  have mm : (cpuOf s').mem = c'.mem := by
    funext y; show (if sees y 1 then (d[BitVec.ofNat 64 y]?).getD 0 else 0) = _
    by_cases hy : sees y 1
    · have : (BitVec.ofNat 64 y).toNat = y := by unfold sees can at hy; simp; omega
      rw [if_pos hy, hd, this, if_pos hy]; rfl
    · rw [if_neg hy, out y hy]
  have r0' : (cpuOf s').reg 0 = x := by rw [← cpuOf_reg _ 0 (by decide), rr 0 (by decide)]; rfl
  refine ⟨s', ⟨rfl, rfl, ⟨fun i hi => ?_, fun b hb => ?_, fun hb => mm.trans (R.other hb)⟩, fun y => ?_⟩, r0'⟩
  · show (if i < 16 then _ else _) = (if i < 16 then _ else _); split
    · rename_i q; rw [rr i q, if_neg hi]
    · rfl
  · rw [mm, r0', ← r0]; exact R.read b hb
  · show (d[y]?).isSome = _; rw [hd]; split
    · rename_i q; have := room.own _ q; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; rw [this]; rfl
    · rfl
end Carry
