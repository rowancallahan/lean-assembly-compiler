-- SPDX-License-Identifier: GPL-2.0-only
import Part
import X86K.KInstM
import Machine
import Moves
/-! # The base from its bytes: on Kraken's x86-64 each of its instructions does what proofs/Machine.lean says
nano's library for its own compiler (X86K.KInst, KInstM; Apache-2.0, used as it is) knows what each form of instruction does. Here: the bytes that start/base.lean writes are of these forms. -/
namespace Bytes
set_option autoImplicit true
set_option relaxedAutoImplicit false
open Proven.Top X86K Code Asm JT
abbrev Mem := Base.Mem
/-- where the labels are -/
def lab (n : Nat) : Nat := ((labels (places START prog)).lookup n).getD 0
def all : List (Nat × Ins) := places START prog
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
  | .num d n => d < 16 ∧ n < 2 ^ 63
  | .adr d l => d < 16 ∧ lab l < 2 ^ 63
  | _ => true
theorem checked : ∀ x ∈ all, x.2.bytes lab x.1 = nano x.1 x.2 ∧ fine x.1 x.2 := by decide +kernel
/-! ## Places -/
theorem len_same (f g : Nat → Nat) (p : Nat) (i : Ins) : (i.bytes f p).length = (i.bytes g p).length := by cases i <;> rfl
theorem behind_at (n : Nat) : ∀ (l : List Ins) p q, (labels (places p l)).lookup n = some q → ∃ pre, places p l = pre ++ places q (after n l) := by
  intro l; induction l with
  | nil => intro p q h; simp [places, labels] at h
  | cons i l ih =>
    intro p q h
    by_cases hi : i = .lab n
    · subst hi; have : p = q := by simpa [places, labels] using h
      subst this; exact ⟨[(p, .lab n)], by simp [places, after, isLab, Ins.bytes]⟩
    · have e : after n (i :: l) = after n l := by rw [after, if_neg]; intro g; apply hi; cases i <;> simp_all [isLab]
      have h' : (labels (places (p + (i.bytes (fun _ => 0) p).length) l)).lookup n = some q := by
        rw [← h, places]; cases i with
        | lab m => have : (n == m) = false := by simp; intro g; exact hi (by rw [g])
                   simp [labels, List.lookup, this]
        | _ => rfl
      obtain ⟨pre, r⟩ := ih _ _ h'
      exact ⟨(p, i) :: pre, by rw [places, r, e]; rfl⟩
/-! ## The memory -/
/-- what belongs to the base: its tables, its memory, the programs' work memory -/
def Own (a : Nat) : Prop := canRead a 1 ∨ (WORK ≤ a ∧ a < TOP)
/-- the memory of the model, without the programs' work memory, whose bytes nobody looks at -/
def memOf (s : X86KState) : Mem := fun a => if a < LIMIT then (s.core.data.dmem[BitVec.ofNat 64 a]?).getD 0 else 0
/-- the flags after a comparison -/
def Flags (s : X86KState) (c : Cpu) : Prop := ∀ a b, c.cmp = some (a, b) → s.core.data.status.cf = decide (a.toNat < b.toNat) ∧ s.core.data.status.zf = (a == b)
/-- **the base's code lies where it should, and its memory is there and nothing else** -/
structure Room (s : X86KState) : Prop where
  base : ∀ x ∈ all, CodeAt s (UInt64.ofNat x.1) (x.2.bytes lab x.1)
  own : ∀ a < 2 ^ 64, (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome ↔ Own a
/-- Kraken's state `s` is the state of the abstract machine: the code to come, registers, memory, what was compared -/
structure Is (s : X86KState) (l : List Ins) (c : Cpu) : Prop where
  room : Room s
  code : ∃ pre p, all = pre ++ places p l ∧ s.core.pc = Int64.ofNat p
  regs : ∀ k < 16, rg s.core.data k = c.reg k
  mem : memOf s = c.mem
  flags : Flags s c
theorem pc_nat (p : Nat) : UInt64.ofBitVec (Int64.ofNat p).toBitVec = UInt64.ofNat p := rfl
theorem Is.fetch {s i l c} (h : Is s (i :: l) c) : ∃ p, s.core.pc = Int64.ofNat p ∧ FetchIs s (nano p i) ∧ fine p i ∧ ∃ pre, all = pre ++ places (p + (nano p i).length) l := by
  obtain ⟨pre, p, h1, h2⟩ := h.code
  have m : (p, i) ∈ all := by rw [h1, places]; simp
  obtain ⟨e, f⟩ := checked _ m; have k := h.room.base _ m; simp only at e f k; rw [e] at k
  have le : (nano p i).length ≤ 16 := by have : ∀ x ∈ all, (nano x.1 x.2).length ≤ 16 := by decide +kernel
                                         exact this _ m
  refine ⟨p, h2, ⟨_, by rw [h2, pc_nat]; exact fetch_app le k⟩, f, pre ++ [(p, i)], ?_⟩
  rw [h1, places, ← e, len_same lab (fun _ => 0)]; simp
theorem dm {s : X86KState} (h : Room s) {a : Nat} (o : Own a) (b : a < LIMIT) : s.core.data.dmem[BitVec.ofNat 64 a]? = some (memOf s a) := by
  have := (h.own a (by simp only [LIMIT] at b; omega)).2 o
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this; simp only [memOf, b, if_true, hx, Option.getD_some]
theorem addr_nat {z : UInt64} {a : Nat} (h : z.toNat = a) (k : Nat) : z.toBitVec + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + k) := by
  subst h; apply BitVec.eq_of_toNat_eq; simp
theorem cbytes (x : UInt64) : Base.word x = (List.range 8).map (cbyte x) := by
  have e : ∀ n : Nat, n < 32 → x >>> 32 >>> n.toUInt64 = x >>> (32 + n).toUInt64 := fun n h => by
    apply UInt64.toNat_inj.1; simp only [UInt64.toNat_shiftRight]; rw [show (n.toUInt64).toNat % 64 = n by simp; omega, show ((32 + n).toUInt64).toNat % 64 = 32 + n by simp; omega, Nat.shiftRight_add]; rfl
  have e1 := e 8 (by decide); have e2 := e 16 (by decide); have e3 := e 24 (by decide)
  simp [Base.word, Base.four, cbyte, List.range_succ] at *; exact ⟨congrArg _ e1, congrArg _ e2, congrArg _ e3⟩
/-- a step that changes registers only -/
theorem Is.regs' {s s' l l' c c'} {pre : List (Nat × Ins)} {p : Nat} (h : Is s l c) (e1 : s'.code = s.code) (e2 : s'.core.data.dmem = s.core.data.dmem) (q : all = pre ++ places p l') (e3 : s'.core.pc = Int64.ofNat p) (r : ∀ k < 16, rg s'.core.data k = c'.reg k) (m : c'.mem = c.mem) (f : Flags s' c') : Is s' l' c' :=
  ⟨⟨fun x hx i hi => by rw [e1]; exact h.room.base x hx i hi, by rw [e2]; exact h.room.own⟩, ⟨_, _, q, e3⟩, r, by rw [m, ← h.mem]; unfold memOf; rw [e2], f⟩
theorem no_flags {s d x} {c : Cpu} : Flags s (c.set d x) := fun a b h => by cases h
/-- a step of the first kind: one register changes -/
theorem Is.sets {s s' i l c d x n p} {pre : List (Nat × Ins)} (h : Is s (i :: l) c) (hp : s.core.pc = Int64.ofNat p) (e : Same s s' n) (q : all = pre ++ places (p + n) l) (r : ∀ k < 16, rg s'.core.data k = if k = d then x else rg s.core.data k) : Is s' l (c.set d x) :=
  h.regs' e.code e.dmem q (by rw [e.pc, hp]; simp [Int64.ofNat_add]) (fun k hk => by rw [r k hk, h.regs k hk]; rfl) rfl no_flags
/-- a step that writes bytes -/
theorem Is.puts {s s' i l c p n a} {pre : List (Nat × Ins)} {b : List UInt8} (h : Is s (i :: l) c) (hp : s.core.pc = Int64.ofNat p) (e : s'.code = s.code) (e2 : s'.core.pc = s.core.pc + Int64.ofNat n) (q : all = pre ++ places (p + n) l) (r : s'.core.data.regs = s.core.data.regs) (w : canWrite a b.length)
    (m : ∀ x < 2 ^ 64, s'.core.data.dmem[BitVec.ofNat 64 x]? = if a ≤ x ∧ x < a + b.length then some (b.getD (x - a) 0) else s.core.data.dmem[BitVec.ofNat 64 x]?) : Is s' l (c.put a b) := by
  refine ⟨⟨fun x hx i hi => by rw [e]; exact h.room.base x hx i hi, fun x hx => ?_⟩, ⟨_, _, q, by rw [e2, hp]; simp [Int64.ofNat_add]⟩, fun k hk => ?_, ?_, fun a b h => by cases h⟩
  · rw [m x hx]; split
    · rename_i g; exact ⟨fun _ => .inl (.inr ⟨by have := w.1; omega, by have := w.2; omega⟩), fun _ => rfl⟩
    · exact h.room.own x hx
  · have : rg s'.core.data k = rg s.core.data k := by unfold rg; rw [r]
    rw [this, h.regs k hk]; rfl
  · show _ = Base.write c.mem a b; rw [← h.mem]; funext x; unfold memOf Base.write
    by_cases hx : x < LIMIT
    · simp only [hx, if_true]; rw [m x (by simp only [LIMIT] at hx; omega)]; split <;> rfl
    · simp only [hx, if_false]; rw [if_neg (by have := w.2; omega)]
/-! ## The instructions -/
def num8 (b : List UInt8) : Nat := (b.getD 0 0).toNat + 2 ^ 8 * (b.getD 1 0).toNat + 2 ^ 16 * (b.getD 2 0).toNat + 2 ^ 24 * (b.getD 3 0).toNat + 2 ^ 32 * (b.getD 4 0).toNat + 2 ^ 40 * (b.getD 5 0).toNat + 2 ^ 48 * (b.getD 6 0).toNat + 2 ^ 56 * (b.getD 7 0).toNat
/-- `mov r64, imm64`: nano's compiler does not write it, so its library has no lemma for it -/
theorem dec_num (d n : Nat) (hd : d < 16) (pc : Int64) (rest : List UInt8) : x86Decode pc (([rex 1 0 d, (0xB8 + d % 8).toUInt8] ++ le8 n) ++ rest) = some (dW (.mov (.reg (x86R64 d)) (.imm (.int64 (Int64.ofNat (num8 (le8 n)))))) 10) := by
  have g : ∀ (c : Prop) [Decidable c] (a b r : Option X86Dec), a = r → b = r → (if c then a else b) = r := fun c _ a b r h h' => by split <;> assumption
  cases16 hd <;> exact (if_neg (by decide)).trans (g _ _ _ _ rfl rfl)
theorem num8_le (n : Nat) (h : n < 2 ^ 64) : num8 (le8 n) = n := by
  simp [num8, Code.le8, Code.le4]; omega
theorem i_num (s : X86KState) (d n : Nat) (hd : d < 16) (hn : n < 2 ^ 64) (hf : FetchIs s ([rex 1 0 d, (0xB8 + d % 8).toUInt8] ++ le8 n)) :
    ∃ s', x86K.step s = some s' ∧ Same s s' 10 ∧ ∀ k < 16, rg s'.core.data k = if k = d then UInt64.ofNat n else rg s.core.data k := by
  obtain ⟨rest, hf⟩ := hf
  refine ⟨?s', ?h1, ?h2⟩
  case h1 =>
    rw [step_of (by rw [hf]; exact dec_num d n hd _ _), num8_le n hn]
    kexec
    rfl
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k hk => ?_⟩
  refine (rgs _ d k hd hk _).trans ?_
  split
  · apply UInt64.toBitVec_inj.1; simp [Int64.toBitVec_ofNat]; rfl
  · rfl
theorem own1 {a n : Nat} (o : canRead a n) (k : Nat) (h : k < n) : canRead (a + k) 1 := by rcases o with o | o; exact .inl ⟨by omega, by omega⟩; exact .inr ⟨by omega, by omega⟩
theorem reach {a n : Nat} (o : canRead a n) (k : Nat) (h : k < n) : a + k < LIMIT := by simp only [canRead, TABLE, FONTS, Code.W, LIMIT] at *; omega
theorem byte_of (m : Mem) (a k : Nat) (h : k < 8) : m (a + k) = cbyte (ld8 m a) k := by
  have e := word_ld m a; rw [cbytes] at e; have := congrArg (·[k]?) e; simpa [Base.slice, h] using this.symm
theorem inside (x : Nat) (hx : x < 2 ^ 64) (z : UInt64) (n : Nat) {a : Nat} (e : z.toNat = a) (h : a + n < 2 ^ 64) : ((BitVec.ofNat 64 x - z.toBitVec).toNat < n) = (z.toNat ≤ x ∧ x < z.toNat + n) := by
  have := z.toNat_lt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, UInt64.toNat_toBitVec, eq_iff_iff]; omega
theorem away (x : Nat) (hx : x < 2 ^ 64) (z : UInt64) (h : z.toNat ≤ x) : (BitVec.ofNat 64 x - z.toBitVec).toNat = x - z.toNat := by
  have := z.toNat_lt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, UInt64.toNat_toBitVec]; omega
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
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r⟩ := i_num s d n ok.1 (by omega) hf
    exact .set (fun _ => rfl) ⟨s', e, h.sets hp sm q r⟩
  | adr d n =>
    simp only [fine, decide_eq_true_eq] at ok; obtain ⟨s', e, sm, r⟩ := i_num s d (lab n) ok.1 (by omega) hf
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
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : canRead (c.addr b n) 8
    · have e0 : rg s.core.data b + sx n.toUInt64 = c.reg b + off n := by rw [h.regs _ ok.2.1, ok.2.2]
      obtain ⟨s', e, sm, r⟩ := i_load s d b n.toUInt64 (ld8 c.mem (c.addr b n)) ok.1 ok.2.1 (fun k hk => by
        rw [e0, addr_nat (a := c.addr b n) rfl, dm h.room (.inl (own1 o k hk)) (reach o k hk), h.mem]; exact congrArg some (byte_of _ _ k hk)) hf
      exact .set (fun _ => by rw [exec, if_pos o]) ⟨s', e, h.sets hp sm q r⟩
    · exact .inr (.inl fun _ => by rw [exec, if_neg o])
  | ldb d b n =>
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : canRead (c.addr b n) 1
    · have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = BitVec.ofNat 64 (c.addr b n) := by rw [h.regs _ ok.2.1, ok.2.2]; unfold Cpu.addr; apply BitVec.eq_of_toNat_eq; simp
      obtain ⟨s', e, sm, r⟩ := i_movzx s d b n.toUInt64 (c.mem (c.addr b n)) ok.1 ok.2.1 (by rw [e0, dm h.room (.inl o) (reach o 0 (by decide)), h.mem]) hf
      exact .set (fun _ => by rw [exec, if_pos o]) ⟨s', e, h.sets hp sm q r⟩
    · exact .inr (.inl fun _ => by rw [exec, if_neg o])
  | st b n d =>
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : canWrite (c.addr b n) 8
    · have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = (c.reg b + off n).toBitVec := by rw [h.regs _ ok.2.1, ok.2.2]; rfl
      obtain ⟨s', e, e1, e2, e3, e4⟩ := i_store s d b n.toUInt64 ok.1 ok.2.1 (fun k hk => by
        rw [e0, addr_nat (a := c.addr b n) rfl, dm h.room (.inl (own1 (.inr o) k hk)) (reach (.inr o) k hk)]; rfl) hf
      refine .inl ⟨_, fun _ => by rw [exec, if_pos o], s', runs_one e, h.puts hp e1 e2 q e3 (by rw [Base.word_len]; exact o) fun x hx => ?_⟩
      have ins := inside x hx (c.reg b + off n) 8 rfl (by have := o.2; simp only [LIMIT] at this; exact Nat.lt_of_le_of_lt this (by decide))
      rw [e4, store8_get, e0, Base.word_len, h.regs _ ok.1]
      split
      · rename_i g; rw [ins] at g; rw [if_pos (by unfold Cpu.addr; omega), cbytes]; refine congrArg some ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by unfold Cpu.addr; omega)]; simp only [Option.map_some, Option.getD_some]
        rw [away x hx _ g.1]; rfl
      · rename_i g; rw [ins] at g; rw [if_neg (by unfold Cpu.addr; omega)]
    · exact .inr (.inl fun _ => by rw [exec, if_neg o])
  | stb b n d =>
    simp only [fine, decide_eq_true_eq] at ok; by_cases o : canWrite (c.addr b n) 1
    · have e0 : (rg s.core.data b).toBitVec + (sx n.toUInt64).toBitVec = (c.reg b + off n).toBitVec := by rw [h.regs _ ok.2.1, ok.2.2]; rfl
      obtain ⟨s', e, e1, e2, e3, e4⟩ := i_stb s d b n.toUInt64 ok.1 ok.2.1 (by
        have := addr_nat (z := c.reg b + off n) (a := c.addr b n) rfl 0; simp only [Nat.add_zero] at this
        rw [e0, show (c.reg b + off n).toBitVec = BitVec.ofNat 64 (c.addr b n) by rw [← this]; simp, dm h.room (.inl (.inr o)) (reach (.inr o) 0 (by decide))]; rfl) hf
      refine .inl ⟨_, fun _ => by rw [exec, if_pos o], s', runs_one e, h.puts hp e1 e2 q e3 o fun x hx => ?_⟩
      have ins := inside x hx (c.reg b + off n) 1 rfl (by have := o.2; simp only [LIMIT] at this; exact Nat.lt_of_le_of_lt this (by decide))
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
end Bytes
