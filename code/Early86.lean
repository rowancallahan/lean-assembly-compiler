-- SPDX-License-Identifier: GPL-2.0-only
import Bytes
import Window
/-! # `prep` from its bytes, on Kraken's x86-64
As Bytes.lean does it for the base; but the code lies at an address `A` that nobody knows before, and which memory there is, is a parameter. -/
namespace Early86
set_option autoImplicit true
set_option relaxedAutoImplicit false
open Proven.Top X86K Code Code.Prep Asm JT Early
open Bytes hiding all lab nano fine Room Is memOf dm Is.fetch Is.sets Is.jumps
def all : List (Nat × Ins) := places 0 prep
/-- where the labels are, counted from the beginning of `prep` -/
def lab (n : Nat) : Nat := ((labels all).lookup n).getD 0
/-- the same bytes as nano's compiler would write them -/
def nano (p : Nat) : Ins → List UInt8
  | .jcc c l => bs (C.e114 [] c.toUInt64 (4294967296 + lab l - (p + 6)).toUInt64) | .jmp l => bs (C.e103 (bpush [] 233) (4294967296 + lab l - (p + 5)).toUInt64)
  | i => Bytes.nano p i
def fine (p : Nat) : Ins → Bool
  | .jcc c l => (c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) ∧ ((labels all).lookup l).isSome ∧ Int64.ofNat p + 6 + imm32B (4294967296 + lab l - (p + 6)).toUInt64 = Int64.ofNat (lab l)
  | .jmp l => ((labels all).lookup l).isSome ∧ Int64.ofNat p + 5 + imm32B (4294967296 + lab l - (p + 5)).toUInt64 = Int64.ofNat (lab l)
  | .num d n => d < 16 ∧ n < 2 ^ 64
  | .even | .adr _ _ => false
  | i => Bytes.fine p i
theorem checked : ∀ x ∈ all, x.2.bytes lab x.1 = nano x.1 x.2 ∧ fine x.1 x.2 ∧ (nano x.1 x.2).length ≤ 16 := by decide +kernel
/-- **the code of `prep` lies at `A`, and there is the memory `own` and no other** -/
structure Room (own : Nat → Prop) (A : Nat) (s : X86KState) : Prop where
  code : ∀ x ∈ all, CodeAt s (UInt64.ofNat (A + x.1)) (x.2.bytes lab x.1)
  own : ∀ a < 2 ^ 64, (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome ↔ own a
def memOf (s : X86KState) : Base.Mem := fun a => if a < 2 ^ 64 then (s.core.data.dmem[BitVec.ofNat 64 a]?).getD 0 else 0
structure Is (own : Nat → Prop) (A : Nat) (s : X86KState) (l : List Ins) (c : Cpu) : Prop where
  room : Room own A s
  code : ∃ pre p, all = pre ++ places p l ∧ s.core.pc = Int64.ofNat (A + p)
  regs : ∀ k < 16, rg s.core.data k = c.reg k
  mem : memOf s = c.mem
  flags : Flags s c
variable {own : Nat → Prop} {A : Nat} {Q : List Ins → Cpu → Prop}
theorem Is.fetch {s i l c} (h : Is own A s (i :: l) c) : ∃ p, s.core.pc = Int64.ofNat (A + p) ∧ FetchIs s (nano p i) ∧ fine p i ∧ ∃ pre, all = pre ++ places (p + (nano p i).length) l := by
  obtain ⟨pre, p, h1, h2⟩ := h.code
  have m : (p, i) ∈ all := by rw [h1, places]; simp
  obtain ⟨e, f, le⟩ := checked _ m; have k := h.room.code _ m; simp only at e f k le; rw [e] at k
  refine ⟨p, h2, ⟨_, by rw [h2, pc_nat]; exact fetch_app le k⟩, f, pre ++ [(p, i)], ?_⟩
  rw [h1, places, ← e, len_same lab (fun _ => 0)]; simp
theorem dm {s : X86KState} (h : Room own A s) {a : Nat} (o : own a) (b : a < 2 ^ 64) : s.core.data.dmem[BitVec.ofNat 64 a]? = some (memOf s a) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((h.own a b).2 o); simp only [memOf, b, if_true, hx, Option.getD_some]
/-- a step that changes registers only -/
theorem Is.quiet {s s' l l' c c'} {pre : List (Nat × Ins)} {p : Nat} (h : Is own A s l c) (e1 : s'.code = s.code) (e2 : s'.core.data.dmem = s.core.data.dmem) (q : all = pre ++ places p l') (e3 : s'.core.pc = Int64.ofNat (A + p)) (r : ∀ k < 16, rg s'.core.data k = c'.reg k) (m : c'.mem = c.mem) (f : Flags s' c') : Is own A s' l' c' :=
  ⟨⟨fun x hx i hi => by rw [e1]; exact h.room.code x hx i hi, by rw [e2]; exact h.room.own⟩, ⟨_, _, q, e3⟩, r, by rw [m, ← h.mem]; unfold memOf; rw [e2], f⟩
theorem on (A p n : Nat) : Int64.ofNat (A + p) + Int64.ofNat n = Int64.ofNat (A + (p + n)) := by rw [← Int64.ofNat_add, Nat.add_assoc]
theorem Is.sets {s s' i l c d x n p} {pre : List (Nat × Ins)} (h : Is own A s (i :: l) c) (hp : s.core.pc = Int64.ofNat (A + p)) (e : Same s s' n) (q : all = pre ++ places (p + n) l) (r : ∀ k < 16, rg s'.core.data k = if k = d then x else rg s.core.data k) : Is own A s' l (c.set d x) :=
  h.quiet e.code e.dmem q (by rw [e.pc, hp]; exact on ..) (fun k hk => by rw [r k hk, h.regs k hk]; rfl) rfl no_flags
theorem Is.jumps {s s' l c n} (h : Is own A s l c) (e1 : s'.code = s.code) (e2 : s'.core.data = s.core.data) (pl : ((labels all).lookup n).isSome) (e3 : s'.core.pc = Int64.ofNat (A + lab n)) : Is own A s' (to n) c := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 pl
  obtain ⟨pre, r⟩ := behind_at n prep 0 q (by unfold all at hq; exact hq)
  have : lab n = q := by unfold lab; rw [hq]; rfl
  exact h.quiet e1 (by rw [e2]) (pre := pre) (p := q) (by unfold to all; exact r) (by rw [e3, this]) (fun k hk => by rw [e2]; exact h.regs k hk) rfl (by unfold Flags; rw [e2]; exact h.flags)
theorem far (A p k : Nat) (x : Int64) (l : Nat) (h : Int64.ofNat p + Int64.ofNat k + x = Int64.ofNat l) : Int64.ofNat (A + p) + Int64.ofNat k + x = Int64.ofNat (A + l) := by
  rw [Int64.ofNat_add, Int64.ofNat_add, ← h]; simp only [Int64.add_assoc]
/-- the registers only -/
theorem quiet_ok {s i l c c'} (h : Is own A s (i :: l) c) (g : quiet c i = some c') : ∃ s', Runs x86K s s' ∧ Is own A s' l c' := by
  obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch
  have two : ∀ (k d b : Nat), d < 16 ∧ b < 16 → (k = 1 ∨ k = 9 ∨ k = 33 ∨ k = 41) → FetchIs s (bs (C.e106 [] k.toUInt64 b.toUInt64 d.toUInt64)) → all = pre ++ places (p + 3) l →
      ∃ s', Runs x86K s s' ∧ Is own A s' l (c.set d (opX k (c.reg d) (c.reg b))) := fun k d b hr hk hf q => by
    obtain ⟨s', e, sm, r⟩ := i_alu s k b d (by omega) hr.2 hr.1 hf
    exact ⟨s', runs_one e, h.sets hp sm q (by rw [← h.regs _ hr.1, ← h.regs _ hr.2]; exact r)⟩
  cases i with
  | add d b => simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; exact two 1 d b ok (by omega) hf q
  | or d b => simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; exact two 9 d b ok (by omega) hf q
  | and d b => simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; exact two 33 d b ok (by omega) hf q
  | sub d b => simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; exact two 41 d b ok (by omega) hf q
  | mov d b =>
    simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; obtain ⟨s', e, sm, _, r⟩ := i_mov s b d ok.2 ok.1 hf
    exact ⟨s', runs_one e, h.sets hp sm q (by rw [← h.regs _ ok.2]; exact r)⟩
  | shl d n =>
    simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; obtain ⟨s', e, sm, r⟩ := i_shI s 4 d n (.inl rfl) ok.1 ok.2 hf
    exact ⟨s', runs_one e, h.sets hp sm q (by rw [← h.regs _ ok.1]; exact r)⟩
  | shr d n =>
    simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; obtain ⟨s', e, sm, r⟩ := i_shI s 5 d n (.inr rfl) ok.1 ok.2 hf
    exact ⟨s', runs_one e, h.sets hp sm q (by rw [← h.regs _ ok.1]; exact r)⟩
  | num d n =>
    simp only [fine, decide_eq_true_eq] at ok; cases g; obtain ⟨s', e, sm, r⟩ := i_num s d n ok.1 ok.2 hf
    exact ⟨s', runs_one e, h.sets hp sm q r⟩
  | lea d b n =>
    simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; obtain ⟨s', e, sm, _, r⟩ := i_lea s d b n.toUInt64 ok.1 ok.2.1 hf
    exact ⟨s', runs_one e, h.sets hp sm q (by rw [← h.regs _ ok.2.1, ← ok.2.2]; exact r)⟩
  | cmp d b =>
    simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; obtain ⟨s', e, sm, r, f1, f2, _⟩ := i_cmp s b d ok.2 ok.1 hf
    refine ⟨s', runs_one e, h.quiet sm.code sm.dmem q (by rw [sm.pc, hp]; exact on ..) (fun k hk => (r k hk).trans (h.regs k hk)) rfl fun x y g => ?_⟩
    cases g; rw [← h.regs _ ok.1, ← h.regs _ ok.2]; exact ⟨f1, f2⟩
  | cmpi d n =>
    simp only [fine, Bytes.fine, decide_eq_true_eq] at ok; cases g; obtain ⟨s', e, sm, r, f1, f2, _⟩ := i_cmpI s d n.toUInt64 ok.1 hf
    refine ⟨s', runs_one e, h.quiet sm.code sm.dmem q (by rw [sm.pc, hp]; exact on ..) (fun k hk => (r k hk).trans (h.regs k hk)) rfl fun x y g => ?_⟩
    cases g; rw [← h.regs _ ok.1, ← ok.2]; exact ⟨f1, f2⟩
  | lab n => cases g; exact ⟨s, .stop, h.room, ⟨pre, p, q, hp⟩, h.regs, h.mem, h.flags⟩
  | _ => cases g
theorem load_ok {s l c d b n} (h : Is own A s (.ld d b n :: l) c) (o : can own (c.addr b n) 8) : ∃ s', Runs x86K s s' ∧ Is own A s' l (c.set d (ld8 c.mem (c.addr b n))) := by
  obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch; simp only [fine, Bytes.fine, decide_eq_true_eq] at ok
  have e0 : rg s.core.data b + sx n.toUInt64 = c.reg b + off n := by rw [h.regs _ ok.2.1, ok.2.2]
  obtain ⟨s', e, sm, r⟩ := i_load s d b n.toUInt64 (ld8 c.mem (c.addr b n)) ok.1 ok.2.1 (fun k hk => by
    rw [e0, addr_nat (a := c.addr b n) rfl, dm h.room (o.2 k hk) (by have := o.1; omega), h.mem]; exact congrArg some (byte_of _ _ k hk)) hf
  exact ⟨s', runs_one e, h.sets hp sm q r⟩
theorem store_ok {s l c d b n} (h : Is own A s (.st b n d :: l) c) (o : can own (c.addr b n) 8) : ∃ s', Runs x86K s s' ∧ Is own A s' l (c.put (c.addr b n) (Base.word (c.reg d))) := by
  obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch; simp only [fine, Bytes.fine, decide_eq_true_eq] at ok
  have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = (c.reg b + off n).toBitVec := by rw [h.regs _ ok.2.1, ok.2.2]; rfl
  obtain ⟨s', e, e1, e2, e3, e4⟩ := i_store s d b n.toUInt64 ok.1 ok.2.1 (fun k hk => by
    rw [e0, addr_nat (a := c.addr b n) rfl, dm h.room (o.2 k hk) (by have := o.1; omega)]; rfl) hf
  have m : ∀ x < 2 ^ 64, s'.core.data.dmem[BitVec.ofNat 64 x]? = if c.addr b n ≤ x ∧ x < c.addr b n + 8 then some ((Base.word (c.reg d)).getD (x - c.addr b n) 0) else s.core.data.dmem[BitVec.ofNat 64 x]? := fun x hx => by
    rw [e4, store8_get, e0, h.regs _ ok.1]
    have lt := (c.reg b + off n).toNat_lt; have o1 := o.1
    have ins : ((BitVec.ofNat 64 x - (c.reg b + off n).toBitVec).toNat < 8) = (c.addr b n ≤ x ∧ x < c.addr b n + 8) := by
      unfold Cpu.addr at *; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, eq_iff_iff]; omega
    split
    · rename_i g; rw [ins] at g; rw [if_pos g, cbytes]; refine congrArg some ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; simp only [Option.map_some, Option.getD_some]
      rw [away x hx _ g.1]; rfl
    · rename_i g; rw [ins] at g; rw [if_neg g]
  refine ⟨s', runs_one e, ⟨fun x hx i hi => by rw [e1]; exact h.room.code x hx i hi, fun x hx => ?_⟩, ⟨_, _, q, by rw [e2, hp]; exact on ..⟩, fun k hk => ?_, ?_, fun a b h => by cases h⟩
  · rw [m x hx]; split
    · rename_i g; exact ⟨fun _ => by have := o.2 (x - c.addr b n) (by omega); rwa [show c.addr b n + (x - c.addr b n) = x by omega] at this, fun _ => rfl⟩
    · exact h.room.own x hx
  · have : rg s'.core.data k = rg s.core.data k := by unfold rg; rw [e3]
    rw [this, h.regs k hk]; rfl
  · show _ = Base.write c.mem (c.addr b n) _; rw [← h.mem]; funext x; unfold memOf Base.write; rw [Base.word_len]
    by_cases hx : x < 2 ^ 64
    · simp only [hx, if_true]; rw [m x hx]; split <;> rfl
    · simp only [hx, if_false]; rw [if_neg (by have := o.1; omega)]
/-- **the bytes do what `Gets` says** -/
theorem gets_ok {l c} (g : Gets own Q l c) : ∀ {s}, Is own A s l c → ∃ s' l' c', Runs x86K s s' ∧ Is own A s' l' c' ∧ Q l' c' := by
  induction g with
  | here q => exact fun h => ⟨_, _, _, .stop, h, q⟩
  | op a _ ih => intro s h; obtain ⟨s1, r1, h1⟩ := quiet_ok h a; obtain ⟨s2, l', c', r2, k⟩ := ih h1; exact ⟨s2, l', c', runs_trans r1 r2, k⟩
  | ld a _ ih => intro s h; obtain ⟨s1, r1, h1⟩ := load_ok h a; obtain ⟨s2, l', c', r2, k⟩ := ih h1; exact ⟨s2, l', c', runs_trans r1 r2, k⟩
  | st a _ ih => intro s h; obtain ⟨s1, r1, h1⟩ := store_ok h a; obtain ⟨s2, l', c', r2, k⟩ := ih h1; exact ⟨s2, l', c', runs_trans r1 r2, k⟩
  | jmp _ ih =>
    intro s h; obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch; simp only [fine, decide_eq_true_eq] at ok
    obtain ⟨s1, e, e1, e2, e3⟩ := i_jmp s _ hf
    obtain ⟨s2, l', c', r2, k⟩ := ih (h.jumps e1 e2 ok.1 (by rw [e3, hp]; exact far _ _ 5 _ _ ok.2)); exact ⟨s2, l', c', runs_trans (runs_one e) r2, k⟩
  | @jcc k n l c a b hc _ _ i1 i2 =>
    intro s h; obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch; simp only [fine, decide_eq_true_eq] at ok
    obtain ⟨s1, e, e1, e2, e3⟩ := i_jcc s k (by omega) _ hf
    obtain ⟨f1, f2⟩ := h.flags a b hc
    have t : (x86Cond k).interp s.core.data.status = decide (holds k a b) := by
      rcases ok.1 with rfl | rfl | rfl | rfl <;> simp [x86Cond, CondCode.interp, holds, f1, f2, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Bool.beq_eq_decide_eq]
      by_cases q : a.toNat < b.toNat <;> simp [q] <;> omega
    rw [t] at e3
    by_cases o : holds k a b
    · obtain ⟨s2, l', c', r2, k⟩ := i1 o (h.jumps e1 e2 ok.2.1 (by rw [e3, hp]; simp only [o, decide_true, if_true]; exact far _ _ 6 _ _ ok.2.2)); exact ⟨s2, l', c', runs_trans (runs_one e) r2, k⟩
    · obtain ⟨s2, l', c', r2, k⟩ := i2 o (h.quiet e1 (by rw [e2]) q (by rw [e3, hp]; simp only [o, decide_false]; exact on ..) (fun k hk => by rw [e2]; exact h.regs k hk) rfl (by unfold Flags; rw [e2]; exact h.flags)); exact ⟨s2, l', c', runs_trans (runs_one e) r2, k⟩
end Early86
