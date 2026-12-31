-- SPDX-License-Identifier: GPL-2.0-only
import Fine
import Checked
/-! # An example of all that is assumed: so it can all be true at once
A screen of 80 x 80 pixels, one disk, two fonts with letters of one pixel, a list and three clocks. Each wait ends with a tick; GetTime says always the same time. It has an answer to everything that the base may ask (`answers`). Without that, "whatever the firmware answers" could be true because it never answers -/
namespace Asm
open Code Base
def T0 : List UInt8 := [0xEA, 7, 12, 31, 12, 34, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0]
/-- its tables: 8 bytes at each address -/
def tables0 : List (Nat × Nat) := [(0x1030, 0x3000), (0x1040, 0x3100), (0x1058, 0x3500), (0x2050, 0x101), (0x2058, 0x102), (0x2060, 0x103), (0x2098, 0x104), (0x2100, 0x105), (0x2138, 0x106), (0x2140, 0x107), (0x3008, 0x108), (0x3010, 0x201), (0x3108, 0x109), (0x3218, 0x3300), (0x3308, 0x3400), (0x3318, 0x10000000000),
  (0x3404, 80 + 80 * 4294967296), (0x3420, 80), (0x3518, 0x10A), (0x3600, 0x202), (0x3708, 0x3800), (0x3718, 0x10B), (0x3720, 0x10C)]
def F0 : Firm where
  add := 0
  gate := 1
  boot := 0x2000
  system := 0x1000
  copy := 0x100
  list := 0x3600
  gop := 0x3200
  byte p := match tables0.find? fun e => decide (e.1 ≤ p.toNat ∧ p.toNat < e.1 + 8) with | some e => (e.2 / 256 ^ (p.toNat - e.1)).toUInt8 | none => 0
  read _ _ n := some (List.replicate n 0)
  happens _ := .tick (some T0)
  timer := 0x203
  devs := 1
  block _ := 0x3700
  able := True
theorem no {c : Cpu} {x y : UInt64} {p : Prop} (h : c.reg 0 = x) (n : x ≠ y) (k : c.reg 0 = y) : p := absurd (h.symm.trans k) n
theorem real_is (a : Nat) (h : a < 2 ^ 64) : (F0.real a).toNat = a := by unfold Firm.real; rw [show F0.add = 0 from rfl, UInt64.add_zero, un _ h]
theorem low {a n} (w : canWrite a n) : a + n ≤ 2214592512 ∧ 2147483648 ≤ a := by have h1 := w.1; have h2 := w.2; rw [show Code.W = 2164260864 from rfl] at h1; rw [show LIMIT = 2214592512 from rfl] at h2; omega
theorem real_one {a b n m} (h : F0.real a = F0.real b) (w : canWrite a n) (w' : canWrite b m) : a = b := by have := low w; have := low w'; have := congrArg UInt64.toNat h; rwa [real_is _ (by omega), real_is _ (by omega)] at this
theorem size_one {a b n m} (h : UInt64.ofNat n = UInt64.ofNat m) (w : canWrite a n) (w' : canWrite b m) : n = m := by have := low w; have := low w'; exact small_eq h (by omega) (by omega)
theorem dots0 : F0.high * (4 * F0.step) = 25600 := by decide +kernel
theorem dot_is {x : Nat} (h : x ≤ 25600) : (F0.screen + UInt64.ofNat x).toNat = 1099511627776 + x := by rw [show F0.screen = 1099511627776 by decide +kernel, UInt64.toNat_add, un _ (by omega)]; exact Nat.mod_eq_of_lt (by show 1099511627776 + x < _; omega)
theorem far_off {a n x m} (w : canWrite a n) (hx : x + m ≤ F0.high * (4 * F0.step)) : F0.real a ≠ F0.screen + UInt64.ofNat x := fun h => by have := low w; rw [dots0] at hx; have := congrArg UInt64.toNat h; rw [real_is _ (by omega), dot_is (by omega)] at this; omega
theorem dot_one {x y n m} (h : F0.screen + UInt64.ofNat x = F0.screen + UInt64.ofNat y) (hx : x + n ≤ F0.high * (4 * F0.step)) (hy : y + m ≤ F0.high * (4 * F0.step)) : x = y := by rw [dots0] at hx hy; have := congrArg UInt64.toNat h; rw [dot_is (by omega), dot_is (by omega)] at this; omega
theorem but_word (m : Mem) (a : Nat) (x : UInt64) : But m (write m a (word x)) a 8 := fun i hi => write_off _ _ _ _ (by rw [word_len]; omega)
/-- **it answers everything that the base may ask** -/
theorem answers0 (c : Cpu) (s : Screen) (k : Nat) (q : Asks F0 c) : ∃ c' s', Reply F0 c s k c' s' := by
  cases q with
  | look a n r0 r1 r8 fx w => exact ⟨⟨fun _ => 0, none, write c.mem a (F0.rd (c.reg 2) n)⟩, s, {
      look := fun a' n' _ h1 h8 _ w' => by cases real_one (r1.symm.trans h1) w w'; cases size_one (r8.symm.trans h8) w w'; exact ⟨rfl, rfl⟩,
      draw := fun x a' n' _ h1 _ _ _ hx => absurd (r1.symm.trans h1) (far_off w hx),
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | draw x a n r0 r1 r2 r8 w hx => exact ⟨⟨fun _ => 0, none, c.mem⟩, write s x (slice c.mem a n), {
      look := fun a' n' _ h1 _ _ w' => absurd (h1.symm.trans r1) (far_off w' hx),
      draw := fun x' a' n' _ h1 h2 h8 w' hx' => by cases real_one (r2.symm.trans h2) w w'; cases size_one (r8.symm.trans h8) w w'; cases dot_one (r1.symm.trans h1) hx hx'; exact ⟨rfl, rfl⟩,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | dog r0 r1 r2 r8 r9 => exact ⟨⟨fun _ => 0, none, c.mem⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun _ _ _ _ _ => ⟨rfl, rfl⟩,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | devs a b r0 r1 r2 r3 r8 r9 r10 w e w2 => exact ⟨⟨fun _ => 0, none, write (write c.mem a (word 1)) (a + 8) (word F0.list)⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun a' b' _ _ _ _ _ h9 _ w' e' _ => by cases real_one (r9.symm.trans h9) w w'; subst e'; exact ⟨fun i hi => by show write (write c.mem a (word 1)) (a + 8) (word F0.list) i = _; rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)], rfl, fun _ => ⟨by rw [ld_other' _ _ _ _ (.inl (Nat.le_refl _)), ld_same]; rfl, by decide, ld_same ..⟩⟩,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | open' i a r0 hi r1 r2 r3 r8 w => exact ⟨⟨fun _ => 0, none, write c.mem a (word 0x3700)⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun i' a' _ _ _ _ _ h8 w' => by cases real_one (r8.symm.trans h8) w w'; exact ⟨but_word _ _ _, rfl, fun _ => ld_same ..⟩,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | shows a r0 r1 r3 r2 r8 w => exact ⟨⟨fun _ => 0, none, write c.mem a (word F0.gop)⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun a' _ _ _ _ h8 w' => by cases real_one (r8.symm.trans h8) w w'; exact ⟨but_word _ _ _, rfl, fun _ => ld_same ..⟩,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | read i n a hi r0 r1 r2 r9 small r10 w =>
    have r0 : c.reg 0 = F0.reads 0 := r0
    exact ⟨⟨fun _ => 0, none, write c.mem a (List.replicate n 0)⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun i' n' a' _ _ _ _ h9 small' h10 w' => by cases real_one (r10.symm.trans h10) w w'; cases size_one (r9.symm.trans h9) w w'; exact ⟨fun i hi => write_off _ _ _ _ (by rw [List.length_replicate]; omega), rfl, rfl, List.length_replicate, by have := slice_write c.mem a (List.replicate n 0); rwa [List.length_replicate] at this⟩,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | make a r0 r1 r2 r8 r9 r10 w => exact ⟨⟨fun _ => 0, none, write c.mem a (word F0.timer)⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun a' _ _ _ _ _ h10 w' => by cases real_one (r10.symm.trans h10) w w'; exact ⟨but_word _ _ _, rfl, fun _ => ld_same ..⟩,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | every r0 r1 r2 r8 => exact ⟨⟨fun _ => 0, none, c.mem⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun _ _ _ _ => ⟨rfl, rfl⟩,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | now a r0 r1 r2 w => exact ⟨⟨fun _ => 0, none, write c.mem a T0⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun a' _ h1 _ w' => by cases real_one (r1.symm.trans h1) w w'; exact ⟨fun i hi => write_off _ _ _ _ (by rw [show T0.length = 16 from rfl]; omega), rfl, rfl, slice_write c.mem a T0⟩,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | wait a b r0 r1 r2 w r3 r4 r8 w2 => exact ⟨⟨fun _ => 0, none, write c.mem b (word 1)⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun a' b' _ _ _ _ _ _ h8 w' => by cases real_one (r8.symm.trans h8) w2 w'; exact ⟨but_word _ _ _, rfl, fun _ => by show ld8 _ _ ≠ 0; rw [ld_same]; decide⟩,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | key a r0 r1 r2 w => exact ⟨⟨fun _ => 0, none, c.mem⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ _ _ _ _ => ⟨fun _ _ => rfl, rfl, trivial⟩,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
  | say r0 r1 r2 => exact ⟨⟨fun _ => 0, none, c.mem⟩, s, {
      look := fun _ _ h => no r0 (by decide +kernel) h,
      draw := fun _ _ _ h => no r0 (by decide +kernel) h,
      dog := fun h => no r0 (by decide +kernel) h,
      devs := fun _ _ h => no r0 (by decide +kernel) h,
      open' := fun _ _ h => no r0 (by decide +kernel) h,
      shows := fun _ h => no r0 (by decide +kernel) h,
      read := fun _ _ _ _ h => no (y := F0.reads 0) r0 (by decide +kernel) h,
      make := fun _ h => no r0 (by decide +kernel) h,
      every := fun h => no r0 (by decide +kernel) h,
      now := fun _ h => no r0 (by decide +kernel) h,
      wait := fun _ _ h => no r0 (by decide +kernel) h,
      key := fun _ h => no r0 (by decide +kernel) h,
      able := fun _ _ _ => rfl,
      ticks := fun _ _ _ => rfl }⟩
/-! ## Files, programs, and the memory at the start -/
def files0 : List UInt8 := [113, 2, 0, 0, 210, 2, 0, 0, 4, 0, 0, 0, 38, 3, 0, 0, 1, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 1, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 0, 0, 0, 0, 34, 3, 0, 0, 1, 0, 0, 0, 35, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 35, 3, 0, 0, 1, 0, 0, 0, 36, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 36, 3, 0, 0, 1, 0, 0, 0, 37, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 37, 3, 0, 0, 1, 0, 0, 0, 38, 3, 0, 0, 0, 0, 0, 0, 108, 99, 100, 101]
/-- three programs that do what our Lean functions say, and give up where they must -/
def P0 : Progs := ⟨fun k x => if k < 3 ∧ (Desk.program k x).length ≤ 2097152 then some (Desk.program k x) else none, fun k => UInt64.ofNat (2 + k)⟩
def m0 : Mem := write (write (write (write (write (write (write (fun _ => 0) TABLE (word 2)) (TABLE + 8) (word 3)) (TABLE + 16) (word 4)) (TABLE + 2040) (word 294)) BLOCKS BLOCK_IO) GRAPHICS GRAPHICS_OUTPUT) FONTS files0
def c0 : Cpu := ⟨fun i => if i = 6 then 0x2000 else if i = 14 then 1 else if i = 13 then 0x1000 else if i = 7 then 0x100 else 0, none, m0⟩
theorem env0 : Env F0 P0 files0 c0 where
  apart := by refine ⟨by decide +kernel, fun i _ => ?_⟩; show F0.fn 96 ≠ F0.reads 0; decide +kernel
  means := fun k hk x _ h => if_pos ⟨hk, h⟩
  ticks := fun _ t h => by cases h; rfl
  small := by decide +kernel
  handed := ⟨rfl, rfl, rfl, rfl, rfl, fun k hk => by have : k < 3 := hk; show ld8 m0 _ = _; match k, this with | 0, _ => decide +kernel | 1, _ => decide +kernel | 2, _ => decide +kernel, by show ld8 m0 _ = _; decide +kernel, by decide +kernel, by show slice m0 _ _ = _; decide +kernel, by show slice m0 _ _ = _; decide +kernel, by show slice m0 _ _ = _; decide +kernel⟩
  setup := Desk.setup_is _ _ _ (by decide +kernel)
  wide := by decide +kernel
theorem able0 : F0.Able := ⟨trivial, by decide, by decide +kernel, by decide +kernel⟩
theorem clear0 : Clear F0 P0 where
  gate := fun n h e => by obtain ⟨a, a1, a2⟩ := place_is h; have s := places_small _ a1; rw [a2] at e; have := small_eq (b := 1) e (Nat.lt_trans s.2 (by decide)) (by decide); have := s.1; have : START = 2147483648 := rfl; dsimp only at *; omega
  run := fun k hk => ⟨fun e => by have hk : k < 3 := hk; have := small_eq (a := 2 + k) (b := 1) e (by omega) (by decide); omega, fun n h e => by
    have hk : k < 3 := hk; obtain ⟨a, a1, a2⟩ := place_is h; have s := places_small _ a1; rw [a2] at e; have := small_eq (b := 2 + k) e (Nat.lt_trans s.2 (by decide)) (by omega); have := s.1; have : START = 2147483648 := rfl; dsimp only at *; omega⟩
  one := fun j hj k hk e => by have hj : j < 3 := hj; have hk : k < 3 := hk; have := small_eq (a := 2 + j) (b := 2 + k) e (by omega) (by omega); omega
  answers := answers0
  short := fun k x l h => by have h : (if _ then _ else none) = some l := h; split at h; cases h; exact (by assumption : _ ∧ _).2; cases h
/-- **the claim says something**: there is a machine for which all is so that it asks for -/
theorem claim_applies : (Env F0 P0 files0 c0 ∧ F0.Able) ∧ Clear F0 P0 := ⟨⟨env0, able0⟩, clear0⟩
end Asm
