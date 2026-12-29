-- SPDX-License-Identifier: GPL-2.0-only
import Turns
/-! # The start of the base: what it asks the firmware before the first record -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
theorem slice_look {F : Firm} {m : Mem} {a n : Nat} {p : UInt64} (h : slice m a n = F.rd p n) (k l : Nat) (q : k + l ≤ n) : slice m (a + k) l = F.rd (p + UInt64.ofNat k) l := by
  have e : slice m (a + k) l = ((slice m a n).drop k).take l := by rw [slice_drop _ _ _ _ (by omega), slice_take _ _ _ _ (by omega)]
  rw [e, h]; unfold Firm.rd; apply List.ext_getElem (by simp; omega)
  intro i _ _; simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, UInt64.ofNat_add, UInt64.add_assoc]
theorem ld_look {F : Firm} {m : Mem} {a n : Nat} {p : UInt64} (h : slice m a n = F.rd p n) (k : Nat) (q : k + 8 ≤ n) : ld8 m (a + k) = F.w8 (p + UInt64.ofNat k) := by unfold ld8; rw [slice_look h k 8 q]; rfl
theorem rd_len (F : Firm) (p : UInt64) (n : Nat) : (F.rd p n).length = n := by simp [Firm.rd]
/-- the copy of a piece of the firmware's memory -/
def peekC (l a n : Nat) : List Ins := List.flatten [Code.real 1 a, [.num 8 n, .ld 0 11 48, .adr 15 l, .ld 14 11 32, .jr 14]]
theorem peek_ok (A : F.Apart) {l a n c s t rest} {p : UInt64} (h11 : c.reg 11 = UInt64.ofNat V) (h2 : c.reg 2 = p) (hl : isPlace l) (h16 : ld8 c.mem (V + 16) = F.add) (h48 : ld8 c.mem (V + 48) = F.copy) (h32 : ld8 c.mem (V + 32) = F.gate)
    (hp : F.Fixed p n) (hw : canWrite a n) (k : ∀ c', c'.mem = write c.mem a (F.rd p n) → Leads F P Good Q ⟨behind l, c', s, t⟩) : Leads F P Good Q ⟨peekC l a n ++ rest, c, s, t⟩ := by
  replace h11 : c.reg 11 = 2200961024 := by rw [h11]; decide
  nums at h16 h48 h32
  apply does; unfold peekC; walk [h11, h16, h48, h32]
  have no : F.copy ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  refine call l rfl rfl hl no (.look a n rfl rfl rfl (by show F.Fixed (c.reg 2) n; rw [h2]; exact hp) hw) fun c' s' R => ?_
  obtain ⟨m, e⟩ := R.look a n rfl rfl rfl (by show F.Fixed (c.reg 2) n; rw [h2]; exact hp) hw
  subst e; exact k c' (by rw [m]; show write c.mem a (F.rd (c.reg 2) n) = _; rw [h2])
/-- what entry.S and the image have put into the memory. `font`: with its two sizes in front; `Z`: where W is still zero -/
structure Loaded (F : Firm) (P : Progs) (font : List UInt8) (Z : Nat → Prop) (m : Mem) : Prop where
  add : ld8 m (V + 16) = F.add
  boot : ld8 m (V + 24) = F.boot
  gate : ld8 m (V + 32) = F.gate
  system : ld8 m (V + 40) = F.system
  copy : ld8 m (V + 48) = F.copy
  zero : ∀ i < Base.size, Z i → m (Code.W + i) = 0
  table : ∀ k < 23, ld8 m (TABLE + 8 * k) = P.at' k
  size : ld8 m (TABLE + 184) = UInt64.ofNat font.length
  small : font.length ≤ 65536
  font : slice m FONTS font.length = font
  disks : slice m BLOCKS 16 = BLOCK_IO
  shows : slice m GRAPHICS 16 = GRAPHICS_OUTPUT
def low56 : Nat := V + 56
variable {Z Z' : Nat → Prop}
/-- a change of `n` bytes at `a` in W, and of anything from V + 56 on -/
theorem Loaded.but {font m m'} (h : Loaded F P font Z m) (a n : Nat) (q : a + n ≤ Base.size) (z : ∀ x, Z' x → Z x ∧ (x < a ∨ a + n ≤ x)) (e : ∀ i < low56, i < Code.W + a ∨ Code.W + a + n ≤ i → m' i = m i) : Loaded F P font Z' m' := by
  simp only [Base.size] at q
  have g : ∀ b x, ld8 m b = x → b + 8 ≤ Code.W ∨ (V ≤ b ∧ b + 8 ≤ low56) → ld8 m' b = x := fun b x h q2 => by rw [← h]; exact ld_congr fun i i1 i2 => e i (by simp only [low56] at *; nums at *; omega) (by nums at *; omega)
  have s : ∀ b n, b + n ≤ Code.W → slice m' b n = slice m b n := fun b n q2 => slice_congr fun i _ i2 => e i (by simp only [low56]; nums at *; omega) (by omega)
  have sm := h.small
  exact ⟨g _ _ h.add (by decide), g _ _ h.boot (by decide), g _ _ h.gate (by decide), g _ _ h.system (by decide), g _ _ h.copy (by decide), fun i i1 i2 => by rw [e _ (by simp only [Base.size, low56] at *; nums at *; omega) (by have := (z i i2).2; omega)]; exact h.zero i i1 (z i i2).1,
    fun k hk => g _ _ (h.table k hk) (by simp only [low56]; nums; omega), g _ _ h.size (by decide), sm, by rw [s _ _ (by nums; omega)]; exact h.font, by rw [s _ _ (by decide)]; exact h.disks, by rw [s _ _ (by decide)]; exact h.shows⟩
theorem Loaded.move {font m m'} (h : Loaded F P font Z m) (e : ∀ i < low56, m' i = m i) : Loaded F P font Z m' := h.but 0 0 (by decide) (fun x hx => ⟨hx, by omega⟩) fun i hi _ => e i hi
theorem up (m : Mem) (a : Nat) (l : List UInt8) (h : low56 ≤ a) : ∀ i < low56, write m a l i = m i := fun i hi => write_off _ _ _ _ (by omega)
def s0 : List Ins := List.flatten [vars, [.ld 2 11 24]]
def s100 : List Ins := List.flatten [vars, [.num 1 0, .num 2 0, .num 8 0, .num 9 0, .ld 0 11 (0x1000 + 256), .adr 15 101, .ld 14 11 32, .jr 14]]
def s101 : List Ins := List.flatten [vars, [.ld 2 11 40]]
def s102 : List Ins := List.flatten [vars, [.ld 0 11 0x2040, .st 11 88 0, .ld 2 11 0x2030, .st 11 72 2]]
def s103 : List Ins := List.flatten [vars, [.ld 0 11 0x2108, .st 11 56 0, .ld 0 11 0x2110, .st 11 64 0, .ld 2 11 88]]
theorem at_0 : prog = s0 ++ (peekC 100 (V + 0x1000) 384 ++ ([.lab 100] ++ behind 100)) := by decide +kernel
theorem at_100 : behind 100 = s100 ++ ([.lab 101] ++ behind 101) := by decide +kernel
theorem at_101 : behind 101 = s101 ++ (peekC 102 (V + 0x2000) 104 ++ ([.lab 102] ++ behind 102)) := by decide +kernel
theorem at_102 : behind 102 = s102 ++ (peekC 103 (V + 0x2100) 24 ++ ([.lab 103] ++ behind 103)) := by decide +kernel
theorem at_103 : behind 103 = s103 ++ (peekC 104 (V + 0x2100) 16 ++ ([.lab 104] ++ behind 104)) := by decide +kernel
/-- the functions of the firmware that are needed are known -/
structure Knows (F : Firm) (P : Progs) (font : List UInt8) (Z : Nat → Prop) (m : Mem) : Prop where
  load : Loaded F P font Z m
  boot : slice m (V + 4096) 384 = F.rd F.boot 384
  keys : ld8 m (V + 56) = F.w8 (F.input + 8)
  event : ld8 m (V + 64) = F.w8 (F.input + 16)
  board : ld8 m (V + 72) = F.input
  me : ld8 m (V + 88) = F.output
theorem first_calls (A : F.Apart) {font c s t} (L : Loaded F P font Z c.mem) (k : ∀ c', Knows F P font Z c'.mem → ld8 c'.mem (V + 8456) = F.w8 (F.output + 8) → Leads F P Good Q ⟨behind 104, c', s, t⟩) : Leads F P Good Q ⟨prog, c, s, t⟩ := by
  have fx : ∀ x, x ∈ [(F.boot, 384), (F.system, 104), (F.input, 24), (F.output, 16), (F.list, 8 * F.devs), (F.gop, 32), (F.mode, 40), (F.info, 40)] → F.Fixed x.1 x.2 := fun x h => .inl h
  have b := L.boot; nums at b
  rw [at_0]; apply does; unfold s0; walk [b]
  refine peek_ok A rfl rfl (by decide +kernel) L.add L.copy L.gate (fx (F.boot, 384) (by simp)) (by decide) fun c1 m1 => ?_
  have L1 : Loaded F P font Z c1.mem := L.move (by rw [m1]; exact up _ _ _ (by decide))
  have t1 : slice c1.mem (V + 4096) 384 = F.rd F.boot 384 := by rw [m1]; have := slice_write c.mem (V + 4096) (F.rd F.boot 384); rwa [rd_len] at this
  have g1 := L1.gate; have d1 := ld_look t1 256 (by decide); nums at g1 d1
  rw [at_100]; apply does; unfold s100; walk [g1, d1]
  have no : F.fn 256 ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  refine call 101 rfl rfl (by decide +kernel) no (.dog rfl rfl rfl rfl rfl) fun c2 s2 R => ?_
  obtain ⟨m2, e⟩ := R.dog rfl rfl rfl rfl rfl; subst e; simp only at m2
  rw [← m2] at L1 t1
  have v2 := L1.system; nums at v2
  rw [at_101]; apply does; unfold s101; walk [v2]
  refine peek_ok A rfl rfl (by decide +kernel) L1.add L1.copy L1.gate (fx (F.system, 104) (by simp)) (by decide) fun c3 m3 => ?_
  replace m3 : c3.mem = write c2.mem (V + 8192) (F.rd F.system 104) := m3
  have L3 : Loaded F P font Z c3.mem := L1.move (by rw [m3]; exact up _ _ _ (by decide))
  have t3 : slice c3.mem (V + 4096) 384 = F.rd F.boot 384 := by rw [m3, slice_other _ _ _ _ _ (by rw [rd_len]; decide)]; exact t1
  have y3 : slice c3.mem (V + 8192) 104 = F.rd F.system 104 := by rw [m3]; have := slice_write c2.mem (V + 8192) (F.rd F.system 104); rwa [rd_len] at this
  have o3 := ld_look y3 64 (by decide); have i3 := ld_look y3 48 (by decide)
  replace o3 : ld8 c3.mem 2200969280 = F.output := o3; replace i3 : ld8 c3.mem 2200969264 = F.input := i3
  rw [at_102]; apply does; unfold s102; walk [o3, i3]
  have L4 := L3.move (m' := write (write c3.mem 2200961112 (word F.output)) 2200961096 (word F.input)) fun i hi => by rw [up _ _ _ (by decide) i hi, up _ _ _ (by decide) i hi]
  refine peek_ok A rfl rfl (by decide +kernel) L4.add L4.copy L4.gate (fx (F.input, 24) (by simp)) (by decide) fun c5 m5 => ?_
  replace m5 : c5.mem = write (write (write c3.mem 2200961112 (word F.output)) 2200961096 (word F.input)) (V + 8448) (F.rd F.input 24) := m5
  have L5 : Loaded F P font Z c5.mem := L4.move (by rw [m5]; exact up _ _ _ (by decide))
  have t5 : slice c5.mem (V + 4096) 384 = F.rd F.boot 384 := by rw [m5, slice_other _ _ _ _ _ (by rw [rd_len]; decide), slice_other _ _ _ _ _ (by rw [word_len]; decide), slice_other _ _ _ _ _ (by rw [word_len]; decide)]; exact t3
  have y5 : slice c5.mem (V + 8448) 24 = F.rd F.input 24 := by rw [m5]; have := slice_write (write (write c3.mem 2200961112 (word F.output)) 2200961096 (word F.input)) (V + 8448) (F.rd F.input 24); rwa [rd_len] at this
  have f5 : ld8 c5.mem 2200969480 = F.w8 (F.input + 8) := ld_look y5 8 (by decide); have e5 : ld8 c5.mem 2200969488 = F.w8 (F.input + 16) := ld_look y5 16 (by decide)
  have b5 : ld8 c5.mem 2200961096 = F.input := by rw [m5, ld_other _ _ _ _ (by rw [rd_len]; decide), ld_same]
  have p5 : ld8 c5.mem 2200961112 = F.output := by rw [m5, ld_other _ _ _ _ (by rw [rd_len]; decide), ld_other' _ _ _ _ (by decide), ld_same]
  rw [at_103]; apply does; unfold s103; walk [f5, e5, p5]
  have L6 := L5.move (m' := write (write c5.mem 2200961080 (word (F.w8 (F.input + 8)))) 2200961088 (word (F.w8 (F.input + 16)))) fun i hi => by rw [up _ _ _ (by decide) i hi, up _ _ _ (by decide) i hi]
  refine peek_ok A rfl rfl (by decide +kernel) L6.add L6.copy L6.gate (fx (F.output, 16) (by simp)) (by decide) fun c7 m7 => ?_
  replace m7 : c7.mem = write (write (write c5.mem 2200961080 (word (F.w8 (F.input + 8)))) 2200961088 (word (F.w8 (F.input + 16)))) (V + 8448) (F.rd F.output 16) := m7
  have y7 : slice c7.mem (V + 8448) 16 = F.rd F.output 16 := by rw [m7]; have := slice_write (write (write c5.mem 2200961080 (word (F.w8 (F.input + 8)))) 2200961088 (word (F.w8 (F.input + 16)))) (V + 8448) (F.rd F.output 16); rwa [rd_len] at this
  have r16 := rd_len F F.output 16
  refine k c7 ⟨L6.move (by rw [m7]; exact up _ _ _ (by decide)), ?_, ?_, ?_, ?_, ?_⟩ (ld_look y7 8 (by decide)) <;> nums <;> rw [m7]
  · rw [slice_other _ _ _ _ _ (by rw [r16]; decide), slice_other _ _ _ _ _ (by rw [word_len]; decide), slice_other _ _ _ _ _ (by rw [word_len]; decide)]; exact t5
  · rw [ld_other _ _ _ _ (by rw [r16]; decide), ld_other' _ _ _ _ (by decide), ld_same]
  · rw [ld_other _ _ _ _ (by rw [r16]; decide), ld_same]
  · rw [ld_other _ _ _ _ (by rw [r16]; decide), ld_other' _ _ _ _ (by decide), ld_other' _ _ _ _ (by decide)]; exact b5
  · rw [ld_other _ _ _ _ (by rw [r16]; decide), ld_other' _ _ _ _ (by decide), ld_other' _ _ _ _ (by decide)]; exact p5
end Asm
