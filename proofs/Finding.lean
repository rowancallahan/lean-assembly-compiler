-- SPDX-License-Identifier: GPL-2.0-only
import Begins
/-! # The start of the base: the devices -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop} {Z Z' : Nat → Prop}
theorem Knows.but {font m m'} (h : Knows F P font Z m) (a n : Nat) (q : a + n ≤ Base.size) (z : ∀ x, Z' x → Z x ∧ (x < a ∨ a + n ≤ x)) (e : ∀ i, (i < V + 80 ∨ (V + 88 ≤ i ∧ i < V + 96) ∨ (V + 4096 ≤ i ∧ i < V + 4480)) → i < Code.W + a ∨ Code.W + a + n ≤ i → m' i = m i) : Knows F P font Z' m' := by
  simp only [Base.size] at q
  have g : ∀ b x, ld8 m b = x → (V ≤ b ∧ b + 8 ≤ V + 80) ∨ b = V + 88 → ld8 m' b = x := fun b x h q2 => by rw [← h]; exact ld_congr fun i i1 i2 => e i (by nums at *; omega) (by nums at *; omega)
  exact ⟨h.load.but a n q z fun i hi => e i (by simp only [low56] at hi; nums at *; omega), by rw [slice_congr fun i i1 i2 => e i (by nums at *; omega) (by nums at *; omega)]; exact h.boot, g _ _ h.keys (by decide), g _ _ h.event (by decide), g _ _ h.board (by decide), g _ _ h.me (by decide)⟩
/-- the length of a sector; 0 if the firmware wants memory at places that we do not have -/
def Firm.bytes (F : Firm) (i : Nat) : Nat := if F.w4 (F.media i + 16) ≤ 4096 then F.w4 (F.media i + 12) else 0
/-- what `drive` gets to know of device `i`: 16 bytes -/
def row (F : Firm) (i : Nat) : List UInt8 := Base.le4 (F.byte (F.media i + 5)).toNat ++ Base.le4 (F.bytes i) ++ word (F.w8 (F.media i + 24))
/-- after `i` devices -/
structure Rows (F : Firm) (P : Progs) (font : List UInt8) (i : Nat) (m : Mem) : Prop where
  know : Knows F P font (fun x => x < INFO + 32 ∨ INFO + 32 + 16 * i ≤ x) m
  say : ld8 m (V + 80) = F.w8 (F.output + 8)
  count : ld8 m (V + 136) = UInt64.ofNat F.devs
  few : F.devs ≤ 4000
  list : slice m HANDLES (8 * F.devs) = F.rd F.list (8 * F.devs)
  next : ld8 m (V + 152) = UInt64.ofNat i
  dev : ∀ j < i, ld8 m (DEV + 32 * j) = F.block j ∧ (ld8 m (DEV + 32 * j + 8)).toNat = F.w4 (F.media j) ∧ ld8 m (DEV + 32 * j + 16) = F.reads j
  rows : ∀ j < i, slice m (Code.W + INFO + 32 + 16 * j) 16 = row F j
theorem Rows.voice {font i m} (h : Rows F P font i m) : Voice F m := ⟨h.know.load.add, h.know.load.gate, h.say, h.know.me⟩
def s104 : List Ins := List.flatten [vars, [.ld 0 11 0x2108, .st 11 80 0], Code.real 2 BLOCKS, Code.real 9 (V + 136), Code.real 10 (V + 144), [.num 1 2, .num 8 0, .ld 0 11 (0x1000 + 312), .adr 15 105, .ld 14 11 32, .jr 14]]
def s105 : List Ins := List.flatten [vars, Code.good, [.ld 8 11 136, .cmpi 8 4001, .jcc atLeast stop, .shl 8 3, .ld 2 11 144], Code.real 1 HANDLES, [.ld 0 11 48, .adr 15 106, .ld 14 11 32, .jr 14]]
def s106 : List Ins := List.flatten [vars, [.num 0 0, .st 11 152 0, .lab 107]]
theorem at_104 : behind 104 = s104 ++ ([.lab 105] ++ behind 105) := by decide +kernel
theorem at_105 : behind 105 = s105 ++ ([.lab 106] ++ behind 106) := by decide +kernel
theorem at_106 : behind 106 = s106 ++ behind 107 := by decide +kernel
theorem list_devices (A : F.Apart) {font c s t} (K : Knows F P font (fun _ => True) c.mem) (h8 : ld8 c.mem (V + 8456) = F.w8 (F.output + 8)) (hs : ¬F.Able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, s, t⟩)
    (k : ∀ c', c'.reg 11 = UInt64.ofNat V → Rows F P font 0 c'.mem → Leads F P Good Q ⟨behind 107, c', s, t⟩) : Leads F P Good Q ⟨behind 104, c, s, t⟩ := by
  have g := K.load.gate; have a := K.load.add; have d := ld_look K.boot 312 (by decide)
  nums at g a h8; replace d : ld8 c.mem 2200965432 = F.fn 312 := d
  rw [at_104]; apply does; unfold s104; walk [g, a, h8, d]
  have no : F.fn 312 ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  have K1 : Knows F P font (fun _ => True) (write c.mem 2200961104 (word (F.w8 (F.output + 8)))) := K.but 0 0 (by decide) (fun x _ => ⟨trivial, by omega⟩) fun i h _ => write_off _ _ _ _ (by rw [word_len]; nums at h; omega)
  have y1 : ld8 (write c.mem 2200961104 (word (F.w8 (F.output + 8)))) 2200961104 = F.w8 (F.output + 8) := ld_same ..
  refine call 105 rfl rfl (by decide +kernel) no (.devs (V + 136) (V + 144) rfl rfl (by show (2147492096 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K1.load.disks rfl (by show (2200961160 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by show (2200961168 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide) rfl (by decide)) fun c1 s1 R => ?_
  obtain ⟨m1, e, R1⟩ := R.devs (V + 136) (V + 144) rfl rfl (by show (2147492096 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K1.load.disks rfl (by show (2200961160 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by show (2200961168 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide) rfl (by decide)
  have ok : F.able → c1.reg 0 = 0 := fun y => R.able y (.devs (V + 136) (V + 144) rfl rfl (by show (2147492096 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K1.load.disks rfl (by show (2200961160 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by show (2200961168 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide) rfl (by decide)) (.inl rfl)
  subst e; unfold But at m1; nums at m1 R1
  have K2 : Knows F P font (fun _ => True) c1.mem := K1.but 0 0 (by decide) (fun x _ => ⟨trivial, by omega⟩) fun i h _ => m1 i (by nums at h; omega)
  have y2 : ld8 c1.mem 2200961104 = F.w8 (F.output + 8) := by rw [← y1]; exact ld_congr fun i _ i2 => m1 i (by omega)
  have V2 : Voice F c1.mem := ⟨K2.load.add, K2.load.gate, y2, K2.me⟩
  have g := K2.load.gate; have a := K2.load.add; have cp := K2.load.copy; nums at g a cp
  rw [at_105]; apply does; unfold s105
  by_cases z : c1.reg 0 = 0
  case neg => walk [z]; exact ⟨by decide +kernel, hs (fun y => z (ok y.1)) _ V2⟩
  obtain ⟨r1, lt, r2⟩ := R1 z
  have dn : (UInt64.ofNat F.devs).toNat = F.devs := by simp; omega
  walk [z, g, a, cp, r1, r2]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, dn, UInt64.reduceToNat]
  refine ⟨fun q => ⟨by decide +kernel, hs (fun y => by have := y.2.1; omega) _ V2⟩, fun few => ?_⟩
  have n8 : UInt64.ofNat F.devs <<< 3 = UInt64.ofNat (8 * F.devs) := by apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftLeft, dn]; simp [Nat.shiftLeft_eq]; omega
  have no : F.copy ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  refine call 106 rfl rfl (by decide +kernel) no (.look HANDLES (8 * F.devs) rfl (by show (2201026560 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) n8 (.inl (by show (F.list, _) ∈ _; simp)) (by unfold canWrite; nums; omega)) fun c3 s3 R => ?_
  obtain ⟨m3, e⟩ := R.look HANDLES (8 * F.devs) rfl (by show (2201026560 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) n8 (.inl (by show (F.list, _) ∈ _; simp)) (by unfold canWrite; nums; omega)
  subst e; replace m3 : c3.mem = write c1.mem HANDLES (F.rd F.list (8 * F.devs)) := m3
  have l3 := rd_len F F.list (8 * F.devs)
  have o3 : ∀ i, i < 2201026560 → c3.mem i = c1.mem i := fun i h => by rw [m3]; exact write_off _ _ _ _ (by nums; omega)
  have m4 : ∀ i, (i < 2200961176 ∨ (2200961184 ≤ i ∧ i < 2201026560)) → write c3.mem 2200961176 (word 0) i = c1.mem i := fun i h => by rw [write_off _ _ _ _ (by rw [word_len]; omega), o3 i (by omega)]
  rw [at_106]; apply does; unfold s106; walk []
  refine k _ rfl ⟨K2.but 0 0 (by decide) (fun x _ => ⟨trivial, by omega⟩) fun i h _ => m4 i (by nums at h; omega), ?_, ?_, by omega, ?_, ?_, fun j h => absurd h (by omega), fun j h => absurd h (by omega)⟩ <;> nums
  · rw [← y2]; exact ld_congr fun i _ i2 => m4 i (by omega)
  · rw [← r1]; exact ld_congr fun i _ i2 => m4 i (by omega)
  · rw [slice_other _ _ _ _ _ (by rw [word_len]; omega), m3]; have := slice_write c1.mem HANDLES (F.rd F.list (8 * F.devs)); rw [l3] at this; exact this
  · exact ld_same ..
end Asm
