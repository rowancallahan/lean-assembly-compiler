-- SPDX-License-Identifier: GPL-2.0-only
import Image
import Bites
/-! # The assumptions can be met
A theorem whose assumptions contradict each other says nothing. Here is a small firmware, as Lean definitions: one disk with any bytes on it, a screen of 640 times 480 points, any list of keys. It meets the contract. -/
namespace Bytes
open Proven.Top X86K NanoMain Code Asm Base
set_option autoImplicit false
/-- the memory of this firmware, 8 bytes at each of these addresses, zeros elsewhere: its tables as UEFI wants them. 0x31000 and so on are its functions -/
def cells : List (UInt64 × UInt64) := [
  (0x10000 + 96, 0x32000), (0x10000 + 152, 0x33000), (0x10000 + 256, 0x34000), (0x10000 + 312, 0x35000), (0x10000 + 320, 0x36000),
  (0x20000 + 48, 0x21000), (0x20000 + 64, 0x22000), (0x21000 + 8, 0x37000), (0x21000 + 16, 0x21100), (0x22000 + 8, 0x38000), (0x23000, 0x23100),
  (0x24000 + 24, 0x25000), (0x25000 + 8, 0x26000), (0x25000 + 24, 0xC0000000), (0x25000 + 32, 1228800), (0x26000, 2748779069440), (0x26000 + 8, 4294967776), (0x26000 + 32, 640),
  (0x27000 + 8, 0x28000), (0x27000 + 24, 0x39000), (0x27000 + 32, 0x3A000), (0x28000, 1099511627777), (0x28000 + 8, 2199023255552), (0x28000 + 24, 131071)]
/-- `disk`: the bytes of the disk; `keys`: what is typed; after them ReadKeyStroke fails -/
def toy (disk : Nat → UInt8) (keys : List UInt64) : Firm where
  add := 0x10000000
  gate := 0x30000
  boot := 0x10000
  system := 0x20000
  copy := 0x31000
  list := 0x23000
  gop := 0x24000
  byte := fun p => (((cells.lookup (p &&& 0xFFFFFFFFFFFFFFF8)).getD 0) >>> ((p &&& 7) <<< 3)).toUInt8
  read := fun d s n => if d = 0 then some ((List.range n).map fun i => disk (s * 512 + i)) else none
  key := fun k => keys[k]?
  devs := 1
  able := True
  block := fun _ => 0x27000
def sectors (disk : Nat → UInt8) (_ s : Nat) : List UInt8 := (List.range 512).map fun i => disk (s * 512 + i)
section
variable {disk : Nat → UInt8} {keys : List UInt64}
theorem toy_read (d s n : Nat) : (toy disk keys).read d s n = if d = 0 then some ((List.range n).map fun i => disk (s * 512 + i)) else none := rfl
theorem toy_disks : Disks (toy disk keys) (sectors disk) := by
  refine ⟨fun i h => .inr ?_, fun i s => by simp [sectors], fun d s n l h => ?_, fun i h l h1 h2 => ?_, fun i h h1 s n l h2 => ?_⟩
  · show (toy (fun _ => 0) []).byte ((toy (fun _ => 0) []).media 0 + 5) = 1; decide +kernel
  · rw [toy_read] at h; split at h <;> cases h; simp
  · have : i = 0 := by simpa [toy] using h
    subst this; simp only [toy_read, if_true, Option.some.injEq] at h2; subst h2
    rw [← List.map_take, List.take_range]; unfold sectors; rw [Nat.min_eq_left h1]
  · have : i = 0 := by simpa [toy] using h
    subst this; simp only [toy_read, if_true, Option.some.injEq] at h2; subst h2
    clear h h1; induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ, List.flatMap_cons, ← ih (s + 1), Nat.succ_mul, Nat.add_comm (n * 512), List.range_add, List.map_append, List.map_map]
      refine congrArg _ (List.map_congr_left fun i _ => ?_); simp only [Function.comp]; congr 1; omega
/-- its numbers, which do not depend on the disk and the keys -/
def T : Firm := toy (fun _ => 0) []
theorem numbers : T.fn 96 = 0x32000 ∧ T.fn 152 = 0x33000 ∧ T.fn 256 = 0x34000 ∧ T.fn 312 = 0x35000 ∧ T.fn 320 = 0x36000 ∧ T.w8 (T.input + 8) = 0x37000 ∧ T.w8 (T.output + 8) = 0x38000 ∧ T.reads 0 = 0x39000 ∧ T.screen = 0xC0000000 ∧ T.high = 480 ∧ T.step = 640 := by decide +kernel
theorem toy_apart : (toy disk keys).Apart := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, _⟩ := numbers
  refine ⟨show T.fn 96 ∉ [T.copy, T.fn 256, T.fn 312, T.fn 152, T.fn 320, T.w8 (T.input + 8), T.w8 (T.output + 8)] from ?_, fun i _ => show T.fn 96 ≠ T.reads 0 from ?_⟩
  · rw [n1, n2, n3, n4, n5, n6, n7]; decide
  · rw [n1, n8]; decide
theorem real_nat {a : Nat} (h : a ≤ LIMIT) : ((toy disk keys).real a).toNat = a + 0x10000000 := by
  show (UInt64.ofNat a + 0x10000000).toNat = _; simp only [LIMIT] at h; rw [UInt64.toNat_add, un a (by omega)]; simp; omega
theorem real_one {a b : Nat} (ha : a ≤ LIMIT) (hb : b ≤ LIMIT) (e : (toy disk keys).real a = (toy disk keys).real b) : a = b := by
  have := congrArg UInt64.toNat e; rw [real_nat ha, real_nat hb] at this; omega
theorem nat_one {a b : Nat} (ha : a ≤ LIMIT) (hb : b ≤ LIMIT) (e : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have := congrArg UInt64.toNat e; simp only [LIMIT] at *; rwa [un a (by omega), un b (by omega)] at this
theorem fits' {a n : Nat} (h : canWrite a n) : a ≤ LIMIT ∧ n ≤ LIMIT := by have := h.1; have := h.2; simp only [Code.W, LIMIT] at *; omega
/-- a line of the screen is not in our memory -/
theorem not_ours {a x n : Nat} (ha : a ≤ LIMIT) (hx : x + n ≤ 480 * (4 * 640)) : (toy disk keys).real a ≠ 0xC0000000 + UInt64.ofNat x := fun e => by
  have := congrArg UInt64.toNat e; rw [real_nat ha, UInt64.toNat_add, un x (by omega)] at this; simp only [LIMIT, UInt64.reduceToNat] at *; omega
/-- **whatever it is called with, this firmware has an answer that the contract allows**: `v` in rax, the bytes `l` at `x`, the screen `a'` -/
theorem answers (c : Cpu) (a : Asm.Screen) (k : Nat) : ∃ v x l a', canWrite x l.length ∧ ∀ c', c'.reg 0 = v → c'.mem = Base.write c.mem x l → Reply (toy disk keys) c a k c' a' := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := numbers
  have no : ∀ {x y : UInt64} {p : Prop}, c.reg 0 = x → x ≠ y → c.reg 0 = y → p := fun h n g => absurd (h.symm.trans g) n
  replace n1 : (toy disk keys).fn 96 = 0x32000 := n1; replace n2 : (toy disk keys).fn 152 = 0x33000 := n2; replace n3 : (toy disk keys).fn 256 = 0x34000 := n3; replace n4 : (toy disk keys).fn 312 = 0x35000 := n4; replace n5 : (toy disk keys).fn 320 = 0x36000 := n5
  replace n6 : (toy disk keys).w8 ((toy disk keys).input + 8) = 0x37000 := n6; replace n8 : ∀ i, (toy disk keys).reads i = 0x39000 := fun _ => n8; replace n9 : (toy disk keys).screen = 0xC0000000 := n9
  have sz : (toy disk keys).high * (4 * (toy disk keys).step) = 480 * (4 * 640) := by rw [show (toy disk keys).high = 480 from n10, show (toy disk keys).step = 640 from n11]
  have n0 : (toy disk keys).copy = 0x31000 := rfl
  have quiet : canWrite Code.W ([] : List UInt8).length := by decide
  by_cases e : c.reg 0 = 0x31000
  · by_cases L : ∃ x n, c.reg 1 = (toy disk keys).real x ∧ c.reg 8 = UInt64.ofNat n ∧ canWrite x n
    · obtain ⟨x, n, e1, e8, w⟩ := L
      refine ⟨0, x, (toy disk keys).rd (c.reg 2) n, a, by rw [rd_len]; exact w, fun c' r m => ⟨(fun y n' _ g1 g8 _ w' => by have := real_one (fits' w').1 (fits' w).1 (g1.symm.trans e1); subst this; have := nat_one (fits' w').2 (fits' w).2 (g8.symm.trans e8); subst this; exact ⟨m, rfl⟩), (fun y b n' _ g1 _ _ _ q => absurd (e1.symm.trans (g1.trans (by rw [n9]))) (not_ours (x := y) (n := n') (fits' w).1 (by rw [← sz]; exact q))), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
    · by_cases D : ∃ x b n, c.reg 1 = 0xC0000000 + UInt64.ofNat x ∧ c.reg 2 = (toy disk keys).real b ∧ c.reg 8 = UInt64.ofNat n ∧ canWrite b n ∧ x + n ≤ 480 * (4 * 640)
      · obtain ⟨x, b, n, e1, e2, e8, w, q⟩ := D
        refine ⟨0, Code.W, [], Base.write a x (Base.slice c.mem b n), quiet, fun c' r m => ⟨(fun y n' _ g1 g8 _ w' => absurd ⟨y, n', g1, g8, w'⟩ L), (fun y b' n' _ g1 g2 g8 w' q' => by rw [sz] at q'; rw [n9] at g1; have := real_one (fits' w').1 (fits' w).1 (g2.symm.trans e2); subst this; have := nat_one (fits' w').2 (fits' w).2 (g8.symm.trans e8); subst this; have : y = x := (by have := congrArg UInt64.toNat (g1.symm.trans e1); rw [UInt64.toNat_add, UInt64.toNat_add, un y (by omega), un x (by omega)] at this; simp only [UInt64.reduceToNat] at this; omega); subst this; exact ⟨m.trans (write_nil _ _), rfl⟩), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
      · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun y n' _ g1 g8 _ w' => absurd ⟨y, n', g1, g8, w'⟩ L), (fun y b' n' _ g1 g2 g8 w' q' => absurd ⟨y, b', n', by rw [← n9]; exact g1, g2, g8, w', by rw [← sz]; exact q'⟩ D), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
  by_cases e : c.reg 0 = 0x34000
  · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ _ _ => ⟨m.trans (write_nil _ _), rfl⟩), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
  by_cases e : c.reg 0 = 0x35000
  · by_cases L : ∃ x, c.reg 9 = (toy disk keys).real x ∧ canWrite x 8 ∧ canWrite (x + 8) 8
    · obtain ⟨x, e1, w1, w2⟩ := L
      refine ⟨0, x, word 1 ++ word 0x23000, a, ⟨w1.1, w2.2⟩, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun y b _ _ _ _ _ g _ w _ _ => by have := real_one (fits' w).1 (fits' w1).1 (g.symm.trans e1); subst this; subst_vars; rw [← write_append, word_len] at m; exact ⟨by rw [m, ← word_len 1, write_append]; exact write_but _ _ _ _ (by decide), rfl, fun _ => ⟨by rw [m, ld_other' _ _ _ _ (by omega), ld_same]; rfl, (by decide : (1 : Nat) < 2 ^ 64), by rw [m, ld_same]; rfl⟩⟩), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
    · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun y b _ _ _ _ _ g _ w q w' => absurd ⟨y, g, w, q ▸ w'⟩ L), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
  by_cases e : c.reg 0 = 0x33000
  · by_cases L : ∃ x, c.reg 8 = (toy disk keys).real x ∧ canWrite x 8
    · obtain ⟨x, e1, w1⟩ := L
      refine ⟨0, x, word 0x27000, a, w1, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun i y _ _ _ _ _ g w => by have := real_one (fits' w).1 (fits' w1).1 (g.symm.trans e1); subst this; exact ⟨by rw [m]; exact write_but _ _ _ _ (by decide), rfl, fun _ => by rw [m, ld_same]; rfl⟩), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
    · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun i y _ _ _ _ _ g w => absurd ⟨y, g, w⟩ L), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
  by_cases e : c.reg 0 = 0x36000
  · by_cases L : ∃ x, c.reg 8 = (toy disk keys).real x ∧ canWrite x 8
    · obtain ⟨x, e1, w1⟩ := L
      refine ⟨0, x, word 0x24000, a, w1, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun y _ _ _ _ g w => by have := real_one (fits' w).1 (fits' w1).1 (g.symm.trans e1); subst this; exact ⟨by rw [m]; exact write_but _ _ _ _ (by decide), rfl, fun _ => by rw [m, ld_same]; rfl⟩), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
    · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun y _ _ _ _ g w => absurd ⟨y, g, w⟩ L), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
  by_cases e : c.reg 0 = 0x39000
  · by_cases L : ∃ x n, c.reg 9 = UInt64.ofNat n ∧ c.reg 10 = (toy disk keys).real x ∧ canWrite x n
    · obtain ⟨x, n, e9, e1, w1⟩ := L
      refine ⟨0, x, (List.range n).map fun i => disk ((c.reg 8).toNat * 512 + i), a, by simpa using w1, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i n' y hi _ _ _ g9 _ g w => by obtain rfl : i = 0 := Nat.lt_one_iff.1 hi; have := real_one (fits' w).1 (fits' w1).1 (g.symm.trans e1); subst this; have := nat_one (fits' w).2 (fits' w1).2 (g9.symm.trans e9); subst this; refine ⟨by rw [m]; exact write_but _ _ _ _ (by simp), rfl, ?_⟩; rw [toy_read, if_pos rfl]; refine ⟨r, by simp, ?_⟩; rw [m]; have := slice_write c.mem y ((List.range n').map fun i => disk ((c.reg 8).toNat * 512 + i)); simpa using this), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
    · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i n' y _ _ _ _ g9 _ g w => absurd ⟨y, n', g9, g, w⟩ L), (fun _ _ h => no e (by decide) (h.trans n1)), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
  by_cases e : c.reg 0 = 0x32000
  · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => by rw [m, write_nil], rfl⟩), (fun _ h => no e (by decide) (h.trans n6)), (fun _ _ _ => r)⟩⟩
  by_cases e : c.reg 0 = 0x37000
  · by_cases L : ∃ x, c.reg 2 = (toy disk keys).real x ∧ canWrite x 4
    · obtain ⟨x, e1, w1⟩ := L
      cases q : keys[k - 1]? with
      | none => refine ⟨1, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun y _ _ _ _ => ⟨fun _ _ => by rw [m, write_nil], rfl, by rw [show (toy disk keys).key (k - 1) = none from q]; show c'.reg 0 ≠ 0; rw [r]; decide⟩), (fun _ _ h => h.elim (fun h => no e (by decide) (h.trans n4)) fun h => h.elim (fun h => no e (by decide) (h.trans n2)) fun h => no e (by decide) (h.trans n5))⟩⟩
      | some z => refine ⟨0, x, four z, a, w1, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun y _ _ g w => by have := real_one (fits' w).1 (fits' w1).1 (g.symm.trans e1); subst this; refine ⟨by rw [m]; exact write_but _ _ _ _ (by simp [Base.four]), rfl, ?_⟩; rw [show (toy disk keys).key (k - 1) = some z from q]; exact ⟨r, by rw [m]; exact slice_write c.mem y (four z)⟩), (fun _ _ _ => r)⟩⟩
    · refine ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => no e (by decide) (h.trans n0)), (fun _ _ _ h => no e (by decide) (h.trans n0)), (fun h => no e (by decide) (h.trans n3)), (fun _ _ h => no e (by decide) (h.trans n4)), (fun _ _ h => no e (by decide) (h.trans n2)), (fun _ h => no e (by decide) (h.trans n5)), (fun i _ _ hi h => no e (by decide) (h.trans (n8 i))), (fun _ _ h => no e (by decide) (h.trans n1)), (fun y _ _ g w => absurd ⟨y, g, w⟩ L), (fun _ _ _ => r)⟩⟩
  exact ⟨0, Code.W, [], a, quiet, fun c' r m => ⟨(fun _ _ h => absurd (h.trans n0) ‹¬ c.reg 0 = 0x31000›), (fun _ _ _ h => absurd (h.trans n0) ‹¬ c.reg 0 = 0x31000›), (fun h => absurd (h.trans n3) ‹¬ c.reg 0 = 0x34000›), (fun _ _ h => absurd (h.trans n4) ‹¬ c.reg 0 = 0x35000›), (fun _ _ h => absurd (h.trans n2) ‹¬ c.reg 0 = 0x33000›), (fun _ h => absurd (h.trans n5) ‹¬ c.reg 0 = 0x36000›), (fun i _ _ hi h => absurd (h.trans (n8 i)) ‹¬ c.reg 0 = 0x39000›), (fun _ _ h => absurd (h.trans n1) ‹¬ c.reg 0 = 0x32000›), (fun _ h => absurd (h.trans n6) ‹¬ c.reg 0 = 0x37000›), (fun _ _ _ => r)⟩⟩
/-- **the gate can be met**: from every state of Kraken with the base's code and memory, this firmware can come back as `Gate` says -/
theorem gate_met {s : X86KState} (R : Room s) (a : Asm.Screen) (t : List Asm.Screen) : ∃ s' a', Gate (toy disk keys) s a t s' a' := by
  obtain ⟨vl, x, l, a', w, h⟩ := answers (disk := disk) (keys := keys) (cpuOf s) a (if waits (toy disk keys) s then a :: t else t).length
  have lx := (fits' w).1; have ll := (fits' w).2; simp only [LIMIT] at lx ll
  let s' : X86KState := { s with core := { s.core with pc := ⟨⟨(rg s.core.data 15).toBitVec⟩⟩, data := { s.core.data with regs := s.core.data.regs.set64 .rax vl.toBitVec, dmem := s.core.data.dmem ∪ l.At (BitVec.ofNat 64 x) } } }
  have dm : ∀ y < 2 ^ 64, s'.core.data.dmem[BitVec.ofNat 64 y]? = if x ≤ y ∧ y < x + l.length then some (l.getD (y - x) 0) else s.core.data.dmem[BitVec.ofNat 64 y]? := fun y hy => by
    show (s.core.data.dmem ∪ l.At (BitVec.ofNat 64 x))[BitVec.ofNat 64 y]? = _
    rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by omega)]
    have e : (BitVec.ofNat 64 y - BitVec.ofNat 64 x).toNat = if x ≤ y then y - x else 2 ^ 64 + y - x := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
    rw [e]; by_cases q : x ≤ y
    · rw [if_pos q]; by_cases q2 : y < x + l.length
      · rw [if_pos ⟨q, q2⟩, List.getElem?_eq_getElem (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show y - x < l.length by omega)]
      · rw [if_neg (by omega), List.getElem?_eq_none (by omega)]; rfl
    · rw [if_neg q, if_neg (by omega), List.getElem?_eq_none (by omega)]; rfl
  refine ⟨s', a', rfl, rfl, fun y => ?_, h _ ?_ ?_⟩
  · have := dm y.toNat y.isLt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; rw [this]; split
    · rename_i q; have := (R.own y.toNat y.isLt).2 (.inl (.inr ⟨by have := w.1; omega, by have := w.2; omega⟩)); rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this; rw [this]; rfl
    · rfl
  · show UInt64.ofBitVec ((s.core.data.regs.set64 .rax vl.toBitVec).get64 .rax) = vl; rw [get64_set64]; rfl
  · show memOf s' = Base.write (memOf s) x l; funext y; unfold memOf Base.write
    by_cases hy : y < LIMIT
    · simp only [hy, if_true]; rw [dm y (by simp only [LIMIT] at hy; omega)]; split <;> rfl
    · simp only [hy, if_false]; rw [if_neg (by have := w.2; omega)]
end
/-! ## The start -/
section
variable (F : Firm) (font : List UInt8) (ps : List (List UInt8))
/-- the memory: the image, and behind it anything, here 0xA5 -/
def fresh0 : Mem := fun a => if a < Code.W then (image font ps).getD (a - START) 0 else 0xA5
def part (m : Mem) (a n : Nat) : DataMem := ((List.range n).map fun i => m (a + i)).At (BitVec.ofNat 64 a)
theorem part_get (m : Mem) (a n y : Nat) (h : a + n < 2 ^ 64) (hy : y < 2 ^ 64) : (part m a n)[BitVec.ofNat 64 y]? = if a ≤ y ∧ y < a + n then some (m y) else none := by
  unfold part; rw [get?_At _ _ _ (by simp; omega)]
  have e : (BitVec.ofNat 64 y - BitVec.ofNat 64 a).toNat = if a ≤ y then y - a else 2 ^ 64 + y - a := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; split <;> omega
  rw [e, List.getElem?_map]; by_cases q : a ≤ y
  · rw [if_pos q]; by_cases q2 : y < a + n
    · rw [if_pos ⟨q, q2⟩, List.getElem?_range (by omega)]; simp only [Option.map_some]; rw [show a + (y - a) = y by omega]
    · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
  · rw [if_neg q, if_neg (by omega), List.getElem?_eq_none (by simp; omega)]; rfl
open Classical in
/-- the start: the five numbers in their registers, and in the others whatever `s0` has -/
noncomputable def startOf (s0 : X86KState) : X86KState := { s0 with
  code := fun x => if InCode ps x.toNat then some ((image font ps).getD (x.toNat - START) 0) else none
  core := { s0.core with pc := ⟨⟨(UInt64.ofNat START).toBitVec⟩⟩, data := { s0.core.data with regs := ((((s0.core.data.regs.set64 .r12 F.add.toBitVec).set64 .rsi F.boot.toBitVec).set64 .r14 F.gate.toBitVec).set64 .r13 F.system.toBitVec).set64 .rdi F.copy.toBitVec, dmem := (part (fresh0 font ps) TABLE (PROGRAMS - TABLE) ∪ part (fresh0 font ps) Code.W (LIMIT - Code.W)) ∪ part (fresh0 font ps) WORK (TOP - WORK) } } }
open Classical in
theorem entered_met (s0 : X86KState) (h : Fits font ps) (g : F.gate.toNat < START) : Entered F font ps (startOf F font ps s0) := by
  have dm : ∀ y < 2 ^ 64, (startOf F font ps s0).core.data.dmem[BitVec.ofNat 64 y]? = if Own y then some (fresh0 font ps y) else none := fun y hy => by
    show (part _ _ _ ∪ part _ _ _ ∪ part _ _ _)[BitVec.ofNat 64 y]? = _
    rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union, part_get _ _ _ _ (by decide) hy, part_get _ _ _ _ (by decide) hy, part_get _ _ _ _ (by decide) hy]
    have ow : Own y ↔ (WORK ≤ y ∧ y < WORK + (TOP - WORK)) ∨ (Code.W ≤ y ∧ y < Code.W + (LIMIT - Code.W)) ∨ (TABLE ≤ y ∧ y < TABLE + (PROGRAMS - TABLE)) := by
      rw [g7]; simp only [Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP]; omega
    by_cases q3 : WORK ≤ y ∧ y < WORK + (TOP - WORK)
    · rw [if_pos q3, if_pos (ow.2 (.inl q3))]; rfl
    · rw [if_neg q3]; by_cases q2 : Code.W ≤ y ∧ y < Code.W + (LIMIT - Code.W)
      · rw [if_pos q2, if_pos (ow.2 (.inr (.inl q2)))]; rfl
      · rw [if_neg q2]; by_cases q1 : TABLE ≤ y ∧ y < TABLE + (PROGRAMS - TABLE)
        · rw [if_pos q1, if_pos (ow.2 (.inr (.inr q1)))]; rfl
        · rw [if_neg q1, if_neg fun o => (ow.1 o).elim q3 fun o => o.elim q2 q1]; rfl
  refine ⟨fun a ha hc => ?_, fun a a1 a2 => ?_, fun a ha => ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · show (if InCode ps (UInt64.ofNat a).toNat then _ else _) = _; rw [un a ha, if_pos hc]
  · have o : Own a := .inl (.inl ⟨a1, by rw [g7] at a2; simp only [FONTS]; omega⟩)
    have : a < Code.W := Nat.lt_trans a2 (by decide)
    rw [dm a (Nat.lt_trans this (by decide)), if_pos o]; unfold fresh0; rw [if_pos this]
  · rw [dm a ha]; split <;> simp [*]
  rotate_left 1
  · intro a h; by_cases q : InCode ps a.toNat; exact q; exact absurd (show (if InCode ps a.toNat then _ else _) = _ from if_neg q) h
  · show (if InCode ps F.gate.toNat then _ else _) = _; rw [if_neg]
    rintro (q | ⟨k, hk, q, _⟩)
    · omega
    · have := (in_program h hk).1; have := g7; have := g8; omega
end
/-! ## Runs -/
theorem Steps.last {F : Firm} {n : Nat} {a b c : Real} (h : Steps F n a b) (e : Next F b c) : Steps F (n + 1) a c := by
  induction h with
  | none => exact .more e .none
  | more x _ ih => exact .more x (ih e)
theorem next_room {F : Firm} {a b : Real} (e : Next F a b) (R : Room a.cpu) : Room b.cpu := by
  cases e with
  | @instr s s' _ _ e =>
    obtain ⟨_, _, _, c, _, d⟩ := (Part.Of.step (rest := fun _ => none) (S := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ => by simp⟩ e)
    exact ⟨fun x hx i hi => by rw [c]; exact R.base x hx i hi, fun y hy => by rw [d]; exact R.own y hy⟩
  | gate _ G => exact ⟨fun x hx i hi => by rw [G.code]; exact R.base x hx i hi, fun y hy => by rw [G.there]; exact R.own y hy⟩
/-- **the list `Assumed` can be met**, for every disk and all keys, by the firmware `toy`, whatever the registers hold. What stays open are `made`, `same` and `meant`: that nano's compiler, as a function in Lean, gives this code for these texts, and what the texts mean -/
theorem assumed_met (disk : Nat → UInt8) (keys : List UInt64) (s0 : X86KState) {w h font ps src comp} (letters : font.length = 95 * w.toNat * h.toNat) (fits : Fits (w :: h :: font) ps) (made : ∀ k < MANY, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (same : ∀ k (q : k < ps.length), ps[k] = (comp k).code) (meant : Meant src comp) :
    Assumed (toy disk keys) (sectors disk) w h font ps src comp (startOf (toy disk keys) (w :: h :: font) ps s0) :=
  ⟨toy_apart, toy_disks, letters, fits, made, same, meant, entered_met _ _ _ s0 fits (show (0x30000 : UInt64).toNat < START by decide)⟩
/-- **and it runs**: with this firmware there is a run of every length, so `trusted_screen` speaks of something. (Where it is after so many steps is not said) -/
theorem it_runs (disk : Nat → UInt8) (keys : List UInt64) (s0 : X86KState) {w h font ps src comp} (A : Assumed (toy disk keys) (sectors disk) w h font ps src comp (startOf (toy disk keys) (w :: h :: font) ps s0)) (a : Asm.Screen) :
    ∀ n ≤ 2 ^ 55, ∃ r, Steps (toy disk keys) n ⟨startOf (toy disk keys) (w :: h :: font) ps s0, a, []⟩ r ∧ Room r.cpu := by
  intro n; induction n with
  | zero => exact fun _ => ⟨_, .none, (begin_of A.fits A.made A.same A.entered).room⟩
  | succ n ih =>
    intro hn; obtain ⟨⟨s, a', t⟩, S, R⟩ := ih (by omega)
    rcases (trusted_screen A (by omega) S).2 with ⟨s', e⟩ | ⟨e, _⟩
    · exact ⟨_, S.last (.instr e), next_room (F := toy disk keys) (.instr e) R⟩
    · obtain ⟨s', a2, G⟩ := gate_met R a' t; exact ⟨_, S.last (.gate e G), next_room (.gate e G) R⟩
/-- **the two conditions of `goes_on` can be met too**: this firmware is `Able`, and its screen `Suits` letters of 8 times 16 points -/
theorem toy_goes (disk : Nat → UInt8) (keys : List UInt64) (font : List UInt8) : (toy disk keys).Able ∧ Suits (display (toy disk keys) 8 16 font) := by
  have x : (0 < T.devs ∧ T.devs ≤ 4000) ∧ T.high ≤ 65536 ∧ 4 * T.step ≤ 65536 := by decide +kernel
  have y : T.w4 (T.info + 12) ≤ 1 ∧ (4 * T.step ≤ 65536 ∧ T.high ≤ 65536) ∧ (T.high * (4 * T.step) ≤ min (T.w8 (T.mode + 32)).toNat 4294967295 ∧ T.w4 (T.info + 4) ≤ T.step) ∧ 47 ≤ T.w4 (T.info + 4) / (8 : UInt8).toNat ∧ 16 ≤ T.high / (16 : UInt8).toNat := by decide +kernel
  exact ⟨⟨trivial, x⟩, by show 0 < (8 : UInt8).toNat ∧ 0 < (16 : UInt8).toNat; decide, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩
/-- **so with this firmware there is a run to each wait**, up to number 2 ^ 44. With no keys left ReadKeyStroke fails, and that counts as a key too, one that means nothing -/
theorem it_comes (disk : Nat → UInt8) (keys : List UInt64) (s0 : X86KState) {font ps src comp} (A : Assumed (toy disk keys) (sectors disk) 8 16 font ps src comp (startOf (toy disk keys) (8 :: 16 :: font) ps s0)) (a : Asm.Screen) (n : Nat) (hn : n ≤ 2 ^ 44) :
    ∃ k r, Steps (toy disk keys) k ⟨startOf (toy disk keys) (8 :: 16 :: font) ps s0, a, []⟩ r ∧ r.seen.length = n := by
  obtain ⟨able, U⟩ := toy_goes disk keys font
  have B := begin_of A.fits A.made A.same A.entered
  have go : ∀ {r}, Goes (toy disk keys) (fun _ => True) (fun r => r.seen.length = n) r → Room r.cpu → ∃ k r', Steps (toy disk keys) k r r' ∧ r'.seen.length = n := by
    intro r g; induction g with
    | here q => exact fun _ => ⟨0, _, .none, q⟩
    | instr e _ ih => intro R; obtain ⟨k, r', S, q⟩ := ih (next_room (F := toy disk keys) (.instr e) R); exact ⟨_, r', .more (.instr e) S, q⟩
    | @gate s a t e _ _ _ ih => intro R; obtain ⟨s', a2, G⟩ := gate_met R a t; obtain ⟨k, r', S, q⟩ := ih _ _ G (next_room (.gate e G) R); exact ⟨_, r', .more (.gate e G) S, q⟩
  exact go (keys_come A.apart A.disks B A.meant A.letters A.fits.small able U hn) B.room
/-- **what `never_written` leaves open is so for this firmware**: its WriteBlocks is not one of the nine. (Its entry is 0x3A000) -/
theorem toy_writes (disk : Nat → UInt8) (keys : List UInt64) (i : Nat) : ¬ Nine (toy disk keys) (writes (toy disk keys) i) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, _⟩ := numbers
  have w : writes T i = 0x3A000 := by show T.w8 (0x27000 + 32) = _; decide +kernel
  show ¬ Nine T (writes T i); rw [w]
  rintro (q | q | q | q | q | q | q | q | ⟨j, _, q⟩)
  · exact absurd (q.trans (show T.copy = 0x31000 from rfl)) (by decide)
  · exact absurd (q.trans n3) (by decide)
  · exact absurd (q.trans n4) (by decide)
  · exact absurd (q.trans n2) (by decide)
  · exact absurd (q.trans n5) (by decide)
  · exact absurd (q.trans n1) (by decide)
  · exact absurd (q.trans n6) (by decide)
  · exact absurd (q.trans n7) (by decide)
  · exact absurd (q.trans (show T.reads j = T.reads 0 from rfl |>.trans n8)) (by decide)
/-- the letters and the programs can fit: programs of together up to 16 million bytes, each filled up to a multiple of 16, with any font of up to 65536 bytes -/
theorem fits_met {font : List UInt8} {ps : List (List UInt8)} (c : ps.length = MANY) (f : font.length ≤ 65536) (l : (ps.flatMap fun p => pad (up16 p.length) p).length ≤ 16000000) : Fits font ps := by
  refine ⟨c, f, ?_⟩
  have t : (tables font ps).length = BLOCKS - TABLE := tables_len' c
  rw [image_is, List.length_append, List.length_append, List.length_append, List.length_append, pad_len _ _ base_len, t, pad_len (FONTS - BLOCKS) phrases (by decide), pad_len 0x11000 font (by omega)]; gap
/-! ## The theorems can fail
As in `proofs/Bites.lean`: with all that is assumed, an outcome of which the conclusion is FALSE. -/
theorem toy_shows (disk : Nat → UInt8) (keys : List UInt64) (font : List UInt8) : display (toy disk keys) 8 16 font = Bites.seen16 font := by
  have h : T.w4 (T.info + 4) = 640 ∧ T.high = 480 ∧ T.step = 640 ∧ T.w4 (T.info + 12) = 1 ∧ min (T.w8 (T.mode + 32)).toNat 4294967295 = 1228800 := by decide +kernel
  show (⟨T.w4 (T.info + 4), T.high, T.step, T.w4 (T.info + 12), min (T.w8 (T.mode + 32)).toNat 4294967295, 8, 16, font⟩ : Display) = _
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; rfl
/-- **`trusted_screen`, the picture**: there is a run to the first wait; a screen that is black then is not what the theorem says -/
theorem black_bites (disk : Nat → UInt8) (keys : List UInt64) (s0 : X86KState) {font ps src comp} (A : Assumed (toy disk keys) (sectors disk) 8 16 font ps src comp (startOf (toy disk keys) (8 :: 16 :: font) ps s0)) (a : Asm.Screen) :
    (∃ k r, Steps (toy disk keys) k ⟨startOf (toy disk keys) (8 :: 16 :: font) ps s0, a, []⟩ r ∧ r.seen.length = 1) ∧
    ¬ Good' (toy disk keys) (progs src comp ps) (display (toy disk keys) 8 16 font) (devices (toy disk keys) (sectors disk)) [fun _ => 0] := by
  refine ⟨it_comes disk keys s0 A a 1 (by decide), fun h => ?_⟩
  have n : T.high = 480 ∧ T.step = 640 := by decide +kernel
  have := h.1 479 1 (show 479 < T.high by rw [n.1]; decide) (show 1 < 4 * T.step by rw [n.2]; decide)
  rw [toy_shows, show events ((toy disk keys).letters ([] : List Asm.Screen).length) = [] from rfl, Bites.bar16] at this
  exact absurd (show (0 : UInt8) = 220 from this) (by decide)
/-- **`trusted_screen`, the machine**: a machine that is where no code of ours is, and not at the gate, is not `Alive` -/
theorem lost_bites {F : Firm} {r : Real} (h : r.cpu.code (UInt64.ofBitVec r.cpu.core.pc.toBitVec) = none) (g : UInt64.ofBitVec r.cpu.core.pc.toBitVec ≠ F.gate) : ¬ Alive F r := by
  rintro (⟨s', e⟩ | ⟨e, _⟩)
  · rw [no_step h] at e; cases e
  · exact g e
/-- **`never_written`**: a machine that calls WriteBlocks through the gate is in neither of its two states -/
theorem write_bites (disk : Nat → UInt8) (keys : List UInt64) (ps : List (List UInt8)) {r : Real} (i : Nat) (h : r.cpu.code (UInt64.ofBitVec r.cpu.core.pc.toBitVec) = none) (w : rg r.cpu.core.data 0 = writes (toy disk keys) i) :
    ¬ (((∃ s', x86K.step r.cpu = some s') ∧ InCode ps (UInt64.ofBitVec r.cpu.core.pc.toBitVec).toNat) ∨
      (UInt64.ofBitVec r.cpu.core.pc.toBitVec = (toy disk keys).gate ∧ Asks (toy disk keys) (cpuOf r.cpu) ∧ Nine (toy disk keys) (rg r.cpu.core.data 0) ∧ ∀ i, ¬ Nine (toy disk keys) (writes (toy disk keys) i) → rg r.cpu.core.data 0 ≠ writes (toy disk keys) i)) := by
  rintro (⟨⟨s', e⟩, _⟩ | ⟨_, _, n, _⟩)
  · rw [no_step h] at e; cases e
  · rw [w] at n; exact toy_writes disk keys i n
/-- **`goes_on`**: of a machine at its STOP the conclusion is false. (`trusted_screen` alone is true of it: all its pictures were right, and it does nothing bad. So the two belong together.) -/
theorem stop_bites {F sector w h font ps src comp s a k r} (A : Assumed F sector w h font ps src comp s) (S : Steps F k ⟨s, a, []⟩ r) (c : Cpu) (at' : Is r.cpu (behind 215) c) :
    ¬ Goes F (fun _ => True) (fun r' => r'.seen.length = r.seen.length + 1) r := fun g => by
  have := stop_ends (begin_of A.fits A.made A.same A.entered).gate g c at' (code_stays S); omega
end Bytes
