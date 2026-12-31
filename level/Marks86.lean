-- SPDX-License-Identifier: GPL-2.0-only
import Slice
import Tool
/-! # The loop that sets the marks
`marks_flat`: our bytes at `marks` (way.S) set 0x60 in each of the 2048 entries of the page tables that is not 0, and bit 40 in the lines 1 to 4 of the segments; nothing else changes. With `tool_good` (Tool.lean): what nano's two programs have made is then `Good`: `marks_tables`, `marks_gates`. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice Fetch)
open Proven.Top X86K JT
attribute [local irreducible] rg read8
section
variable {W : Nat → Bool} {base : Nat} {m : Mem}
theorem off (n : Nat) (x : UInt64) (h : x.toNat + n < 2 ^ 64) (hn : n < 2 ^ 63) : (x + (Int64.ofNat n).toUInt64).toNat = x.toNat + n := by
  have e : (Int64.ofNat n).toUInt64.toNat = n := by show (Int64.ofNat n).toBitVec.toNat = n; rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  rw [UInt64.toNat_add, e]; exact Nat.mod_eq_of_lt h
theorem word_put (m : Mem) (a : Nat) (x : UInt64) : word (put8 m a x) a = x.toNat := by rw [← read8_nat, read_put]
theorem word_far {m : Mem} {a b : Nat} {x : UInt64} (h : b + 8 ≤ a ∨ a + 8 ≤ b) : word (put8 m a x) b = word m b := word_congr fun i hi => by unfold put8; rw [if_neg (by omega)]
theorem Lies.put (A : Lies W base m) {a : Nat} {x : UInt64} (h : a + 8 ≤ base ∨ base + 0x1180 ≤ a) : Lies W base (put8 m a x) := A.keep fun q h1 h2 => by unfold put8; rw [if_neg (by omega)]
theorem line_at {o : Nat} {l : List UInt8} (h : 0x1080 ≤ o) (e : inRow 0x1080 marksCode o = some l) : wayLines o = some l := by unfold wayLines; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact e
theorem or_nat (x : UInt64) (k : UInt64) : (x ||| k).toNat = x.toNat ||| k.toNat := UInt64.toNat_or x k
theorem back42 : x86Imm32 (.ofNat (4294967296 - 42)) (.ofNat ((4294967296 - 42) / 256)) (.ofNat ((4294967296 - 42) / 65536)) (.ofNat ((4294967296 - 42) / 16777216)) = -42 := by decide +kernel
theorem dec_back (pc : Int64) : decode pc ([0x0F, 0x85] ++ le4 (4294967296 - 42)) = some ⟨.regular .W64 .W64 (.jcc .nz "t"), 6, pc + 6 + -42⟩ := by rw [← back42]; rfl
theorem dec_on (pc : Int64) : decode pc ([0x0F, 0x84] ++ le4 10) = some ⟨.regular .W64 .W64 (.jcc .z "t"), 6, pc + 6 + Int64.ofNat 10⟩ := by rw [← num_small 10 (by decide)]; rfl
/-- one entry: from the head of the loop to the head, or behind the loop -/
theorem turn {d : MachineData} (A : Lies W base m) {a : Nat} (ha : (rg d 7).toNat = a) (big : a + 16 < 2 ^ 63) (w : Has W a) (far : a + 8 ≤ base ∨ base + 0x1180 ≤ a) (d2 : rg d 2 = 0x60) (d1 : rg d 1 = 0) :
    Goes W (ours' base) d 0x109B m fun d' o' m' => (o' = if a + 8 = (rg d 8).toNat then 0x10C5 else 0x109B) ∧ ((rg d' 7).toNat = a + 8) ∧ (∀ (k : Nat), k < 16 → k ≠ 0 → k ≠ 7 → rg d' k = rg d k) ∧ (word m' a = marks (word m a)) ∧ (∀ (q : Nat), (q < a ∨ a + 8 ≤ q) → m' q = m q) := by
  have z0 : rg d 7 + (0 : Int64).toUInt64 = rg d 7 := UInt64.add_zero _
  -- the end of a turn: at 0x10B5
  have tail : ∀ {e : MachineData} {m1 : Mem}, Lies W base m1 → (∀ (k : Nat), k < 16 → k ≠ 0 → rg e k = rg d k) → (word m1 a = marks (word m a)) → (∀ (q : Nat), (q < a ∨ a + 8 ≤ q) → m1 q = m q) →
      Goes W (ours' base) e 0x10B5 m1 fun d' o' m' => (o' = if a + 8 = (rg d 8).toNat then 0x10C5 else 0x109B) ∧ ((rg d' 7).toNat = a + 8) ∧ (∀ (k : Nat), k < 16 → k ≠ 0 → k ≠ 7 → rg d' k = rg d k) ∧ (word m' a = marks (word m a)) ∧ (∀ (q : Nat), (q < a ∨ a + 8 ≤ q) → m' q = m q) := by
    intro e m1 A1 r w1 w2
    refine .gives (fun c => f_lea (a := 7) (b := 7) (x := 8) (A1.next (line_at (l := [0x48, 0x8D, 0xBF] ++ le4 8) (by decide) (by decide +kernel))) rfl (by decide)) fun e1 g1 _ => ?_
    have s7 : (rg e1 7).toNat = a + 8 := by rw [g1 7 (by decide)]; unfold set; rw [if_pos rfl, r 7 (by decide) (by decide)]; exact (off 8 (rg d 7) (by omega) (by decide)).trans (by rw [ha])
    refine .step (P := fun d' x y => (∀ (k : Nat), k < 16 → rg d' k = rg e1 k) ∧ (d'.status.zf = (rg e1 7 == rg e1 8)) ∧ (x = 0x10BF) ∧ (y = m1)) (fun c => by obtain ⟨d', h1, h2, h3, h4⟩ := f_cmp (c := c) (a := 7) (b := 8) (A1.next (o := 0x10BC) (line_at (l := [0x4C, 0x39, 0xC7]) (by decide) (by decide +kernel))) rfl; exact ⟨d', 0x10BF, m1, h1, h2, h4, rfl, rfl⟩) fun e2 _ _ ⟨g2, g3, x, y⟩ => ?_
    rw [x, y]
    refine .gives (fun c => f_jne (o' := 0x109B) (A1.next (line_at (l := [0x0F, 0x85] ++ le4 (4294967296 - 42)) (by decide) (by decide +kernel))) ?_) fun e3 g4 _ => .here ?_
    · exact (dec_back _).trans (by rw [show Int64.ofNat ((ours' base).base + 0x10BF) = Int64.ofNat ((ours' base).base + 0x109B) + Int64.ofNat 36 from Int64.ofNat_add (base + 0x109B) 36, Int64.add_assoc, Int64.add_assoc, show (Int64.ofNat 36 + (6 + -42) : Int64) = 0 by decide, Int64.add_zero]; rfl)
    have e8 : rg e1 8 = rg d 8 := by rw [g1 8 (by decide)]; unfold set; rw [if_neg (by decide)]; exact r 8 (by decide) (by decide)
    refine ⟨?_, by rw [g4 7 (by decide), g2 7 (by decide)]; exact s7, fun k h1 h2 h3 => ?_, w1, w2⟩
    · rw [g3, e8]; by_cases q : a + 8 = (rg d 8).toNat
      · rw [if_pos q, if_pos (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 (s7.trans q))]; rfl
      · rw [if_neg q, if_neg (by rw [beq_iff_eq]; exact fun z => q (s7.symm.trans (congrArg _ z)))]
    · rw [g4 k h1, g2 k h1, g1 k h1]; unfold set; rw [if_neg h3]; exact r k h1 h2
  refine .gives (fun c => f_load (a := 0) (b := 7) (x := 0) (A.next (line_at (l := [0x48, 0x8B, 0x87] ++ le4 0) (by decide) (by decide +kernel))) rfl (by decide) (by rw [z0, ha]; exact w)) fun e1 g1 _ => ?_
  rw [z0, ha] at g1
  refine .step (P := fun d' x y => (∀ (k : Nat), k < 16 → rg d' k = rg e1 k) ∧ (d'.status.zf = (rg e1 0 == rg e1 1)) ∧ (x = 0x10A5) ∧ (y = m)) (fun c => by obtain ⟨d', h1, h2, h3, h4⟩ := f_cmp (c := c) (a := 0) (b := 1) (A.next (o := 0x10A2) (line_at (l := [0x48, 0x39, 0xC8]) (by decide) (by decide +kernel))) rfl; exact ⟨d', 0x10A5, m, h1, h2, h4, rfl, rfl⟩) fun e2 _ _ ⟨g2, g3, x, y⟩ => ?_
  rw [x, y]
  have r0 : rg e1 0 = read8 m a := by rw [g1 0 (by decide)]; unfold set; rw [if_pos rfl]
  have r1 : rg e1 1 = 0 := by rw [g1 1 (by decide)]; unfold set; rw [if_neg (by decide)]; exact d1
  refine .gives (fun c => f_je (o' := 0x10B5) (A.next (line_at (l := [0x0F, 0x84] ++ le4 10) (by decide) (by decide +kernel))) ?_) fun e3 g4 _ => ?_
  · exact (dec_on _).trans (by rw [show Int64.ofNat ((ours' base).base + 0x10B5) = Int64.ofNat ((ours' base).base + 0x10A5) + Int64.ofNat 16 from Int64.ofNat_add (base + 0x10A5) 16, Int64.add_assoc]; rfl)
  have same : ∀ (k : Nat), k < 16 → k ≠ 0 → rg e3 k = rg d k := fun k h1 h2 => by rw [g4 k h1, g2 k h1, g1 k h1]; unfold set; rw [if_neg h2]
  have v0 : rg e3 0 = read8 m a := by rw [g4 0 (by decide), g2 0 (by decide)]; exact r0
  rw [g3, r0, r1]; by_cases q : read8 m a = 0
  · rw [if_pos (by rw [beq_iff_eq]; exact q)]
    have z : word m a = 0 := by rw [← read8_nat, q]; rfl
    exact tail A same (by rw [z]; rfl) fun _ _ => rfl
  · rw [if_neg (by rw [beq_iff_eq]; exact q)]
    have z : word m a ≠ 0 := fun z => q (UInt64.toNat_inj.1 (by rw [read8_nat, z]; rfl))
    refine .gives (fun c => f_or (a := 0) (b := 2) (A.next (o := 0x10AB) (line_at (l := [0x48, 0x09, 0xD0]) (by decide) (by decide +kernel))) rfl (by decide)) fun e4 g5 _ => ?_
    have f7 : (rg e4 7 + (0 : Int64).toUInt64).toNat = a := by rw [show ∀ x : UInt64, x + (0 : Int64).toUInt64 = x from UInt64.add_zero, g5 7 (by decide)]; unfold set; rw [if_neg (by decide), same 7 (by decide) (by decide)]; exact ha
    have f0 : rg e4 0 = read8 m a ||| 0x60 := by rw [g5 0 (by decide)]; unfold set; rw [if_pos rfl, v0, same 2 (by decide) (by decide), d2]
    refine .gives (fun c => f_store (a := 0) (b := 7) (x := 0) (A.next (o := 0x10AE) (line_at (l := [0x48, 0x89, 0x87] ++ le4 0) (by decide) (by decide +kernel))) rfl (by rw [f7]; exact w)) fun e5 g6 _ => ?_
    rw [f7, f0]
    refine tail (A.put far) (fun k h1 h2 => by rw [g6 k h1, g5 k h1]; unfold set; rw [if_neg h2]; exact same k h1 h2) ?_ fun q h => by unfold put8; rw [if_neg (by omega)]
    rw [word_put, or_nat, read8_nat]; unfold marks; rw [if_neg z]; rfl
/-- the loop, with `k + 1` entries to go -/
theorem loop_flat {T : Nat} (big : T + 16400 < 2 ^ 63) (w : ∀ (q : Nat), T ≤ q → q < T + 16384 → W q = true) (far : T + 16384 ≤ base ∨ base + 0x1180 ≤ T) : ∀ (k : Nat) {d : MachineData} {m : Mem}, k < 2048 → Lies W base m →
    (rg d 7).toNat = T + 8 * (2047 - k) → rg d 2 = 0x60 → rg d 1 = 0 → (rg d 8).toNat = T + 16384 →
    Goes W (ours' base) d 0x109B m fun d' o' m' => (o' = 0x10C5) ∧ (rg d' 6 = rg d 6) ∧ (∀ (i : Nat), 2047 - k ≤ i → i < 2048 → word m' (T + i * 8) = marks (word m (T + i * 8))) ∧ (∀ (q : Nat), (q < T + 8 * (2047 - k) ∨ T + 16384 ≤ q) → m' q = m q) := by
  intro k; induction k with
  | zero =>
    intro d m _ A d7 d2 d1 d8
    refine (turn A d7 (by omega) ⟨by omega, fun j hj => w _ (by omega) (by omega)⟩ (by omega) d2 d1).after fun e o' m' ⟨q1, q2, q3, q4, q5⟩ => .here ?_
    refine ⟨by rw [q1, d8, if_pos (by omega)], q3 6 (by decide) (by decide) (by decide), fun i h1 h2 => ?_, fun q h => q5 q (by omega)⟩
    have e : T + i * 8 = T + 8 * (2047 - 0) := by omega
    rw [e]; exact q4
  | succ k ih =>
    intro d m hk A d7 d2 d1 d8
    refine (turn A d7 (by omega) ⟨by omega, fun j hj => w _ (by omega) (by omega)⟩ (by omega) d2 d1).after fun e o' m' ⟨q1, q2, q3, q4, q5⟩ => ?_
    rw [d8, if_neg (by omega)] at q1; subst q1
    have A' : Lies W base m' := A.keep fun q h1 h2 => q5 q (by omega)
    refine (ih (by omega) A' (by rw [q2]; omega) ((q3 2 (by decide) (by decide) (by decide)).trans d2) ((q3 1 (by decide) (by decide) (by decide)).trans d1) (by rw [q3 8 (by decide) (by decide) (by decide)]; exact d8)).after fun e' o'' m'' ⟨p1, p2, p3, p4⟩ => .here ?_
    refine ⟨p1, p2.trans (q3 6 (by decide) (by decide) (by decide)), fun i h1 h2 => ?_, fun q h => (p4 q (by omega)).trans (q5 q (by omega))⟩
    by_cases c : 2047 - k ≤ i
    · exact (p3 i c h2).trans (congrArg marks (word_congr fun j hj => q5 _ (by omega)))
    · have e : T + i * 8 = T + 8 * (2047 - (k + 1)) := by omega
      rw [e]; exact (word_congr fun j hj => p4 _ (by omega)).trans q4
/-- one line of the segments: `mov`, `or`, `mov` -/
theorem line_flat {d : MachineData} {m : Mem} (A : Lies W base m) {b i a : Nat} (hi : i < 4097) (ha : (rg d 6).toNat + i = a) (big : a + 8 < 2 ^ 63) (w : Has W a) (far : a + 8 ≤ base ∨ base + 0x1180 ≤ a) (d2 : (rg d 2).toNat = 2 ^ 40)
    (l1 : wayLines b = some ([0x48, 0x8B, 0x86] ++ le4 i)) (l2 : wayLines (b + 7) = some [0x48, 0x09, 0xD0]) (l3 : wayLines (b + 10) = some ([0x48, 0x89, 0x86] ++ le4 i)) :
    Goes W (ours' base) d b m fun d' o' m' => (o' = b + 17) ∧ (rg d' 6 = rg d 6) ∧ (rg d' 2 = rg d 2) ∧ (word m' a = used (word m a)) ∧ (∀ (q : Nat), (q < a ∨ a + 8 ≤ q) → m' q = m q) := by
  have e : ∀ (x : UInt64), x = rg d 6 → (x + (Int64.ofNat i).toUInt64).toNat = a := fun x hx => by rw [hx, off i _ (by omega) (by omega)]; exact ha
  refine .gives (fun c => f_load (a := 0) (b := 6) (x := Int64.ofNat i) (A.next l1) (by rw [← num_small i hi]; rfl) (by decide) (by rw [e _ rfl]; exact w)) fun e1 g1 _ => ?_
  rw [e _ rfl] at g1
  refine .gives (fun c => f_or (a := 0) (b := 2) (A.next l2) rfl (by decide)) fun e2 g2 _ => ?_
  have s : ∀ (k : Nat), k < 16 → k ≠ 0 → rg e2 k = rg d k := fun k h1 h2 => by rw [g2 k h1]; unfold set; rw [if_neg h2, g1 k h1]; unfold set; rw [if_neg h2]
  have v : (rg e2 0).toNat = used (word m a) := by
    rw [g2 0 (by decide)]; unfold set; rw [if_pos rfl, or_nat, g1 0 (by decide), g1 2 (by decide)]; unfold set; rw [if_pos rfl, if_neg (by decide), read8_nat, d2]; rfl
  refine .gives (fun c => f_store (a := 0) (b := 6) (x := Int64.ofNat i) (A.next l3) (by rw [← num_small i hi]; rfl) (by rw [e _ (s 6 (by decide) (by decide))]; exact w)) fun e3 g3 _ => .here ?_
  rw [e _ (s 6 (by decide) (by decide))]
  exact ⟨rfl, by rw [g3 6 (by decide)]; exact s 6 (by decide) (by decide), by rw [g3 2 (by decide)]; exact s 2 (by decide) (by decide), (word_put _ _ _).trans v, fun q h => by unfold put8; rw [if_neg (by omega)]⟩
/-- **the whole of `marks`**: rdi leads to the page tables `T`, rsi to the segments `D` -/
theorem marks_flat {d : MachineData} {m : Mem} (A : Lies W base m) {T D : Nat} (hT : (rg d 7).toNat = T) (hD : (rg d 6).toNat = D) (big : (T + 16400 < 2 ^ 63) ∧ (D + 40 < 2 ^ 63)) (w1 : ∀ (q : Nat), T ≤ q → q < T + 16384 → W q = true) (w2 : ∀ (q : Nat), D + 8 ≤ q → q < D + 40 → W q = true)
    (far1 : T + 16384 ≤ base ∨ base + 0x1180 ≤ T) (far2 : D + 40 ≤ base ∨ base + 0x1180 ≤ D + 8) (apart : D + 40 ≤ T ∨ T + 16384 ≤ D + 8) :
    Goes W (ours' base) d 0x1080 m fun _ o' m' => (o' = 0x1113) ∧ (∀ (i : Nat), i < 2048 → word m' (T + i * 8) = marks (word m (T + i * 8))) ∧ (∀ (i : Nat), 1 ≤ i → i < 5 → word m' (D + i * 8) = used (word m (D + i * 8))) ∧
      (∀ (q : Nat), (q < T ∨ T + 16384 ≤ q) → (q < D + 8 ∨ D + 40 ≤ q) → m' q = m q) := by
  obtain ⟨b1, b2⟩ := big
  refine .gives (fun c => f_num (a := 2) (x := 0x60) (A.next (line_at (l := [0x48, 0xBA] ++ le8 0x60) (by decide) (by decide +kernel))) rfl (by decide)) fun e1 g1 _ => ?_
  refine .gives (fun c => f_num (a := 1) (x := 0) (A.next (o := 0x108A) (line_at (l := [0x48, 0xB9] ++ le8 0) (by decide) (by decide +kernel))) rfl (by decide)) fun e2 g2 _ => ?_
  refine .gives (fun c => f_lea (a := 8) (b := 7) (x := 0x4000) (A.next (o := 0x1094) (line_at (l := [0x4C, 0x8D, 0x87] ++ le4 0x4000) (by decide) (by decide +kernel))) rfl (by decide)) fun e3 g3 _ => ?_
  have s : ∀ (k : Nat), k < 16 → k ≠ 1 → k ≠ 2 → rg e2 k = rg d k := fun k h1 h2 h3 => by rw [g2 k h1]; unfold set; rw [if_neg h2, g1 k h1]; unfold set; rw [if_neg h3]
  have r7 : (rg e3 7).toNat = T := by rw [g3 7 (by decide)]; unfold set; rw [if_neg (by decide), s 7 (by decide) (by decide) (by decide)]; exact hT
  have r6 : rg e3 6 = rg d 6 := by rw [g3 6 (by decide)]; unfold set; rw [if_neg (by decide)]; exact s 6 (by decide) (by decide) (by decide)
  have r8 : (rg e3 8).toNat = T + 16384 := by rw [g3 8 (by decide)]; unfold set; rw [if_pos rfl, s 7 (by decide) (by decide) (by decide)]; exact (off 16384 _ (by omega) (by decide)).trans (by rw [hT])
  have r2 : rg e3 2 = 0x60 := by rw [g3 2 (by decide)]; unfold set; rw [if_neg (by decide), g2 2 (by decide)]; unfold set; rw [if_neg (by decide), g1 2 (by decide)]; unfold set; rw [if_pos rfl]; rfl
  have r1 : rg e3 1 = 0 := by rw [g3 1 (by decide)]; unfold set; rw [if_neg (by decide), g2 1 (by decide)]; unfold set; rw [if_pos rfl]; rfl
  refine (loop_flat b1 w1 far1 2047 (by decide) A (by rw [r7]; omega) r2 r1 r8).after fun e4 o4 m4 ⟨p1, p2, p3, p4⟩ => ?_
  subst p1
  have A4 : Lies W base m4 := A.keep fun q h1 h2 => p4 q (by omega)
  refine .gives (fun c => f_num (a := 2) (x := 0x10000000000) (A4.next (line_at (l := [0x48, 0xBA] ++ le8 (2 ^ 40)) (by decide) (by decide +kernel))) rfl (by decide)) fun e5 g5 _ => ?_
  have h6 : (rg e5 6).toNat = D := by rw [g5 6 (by decide)]; unfold set; rw [if_neg (by decide), p2, r6]; exact hD
  have h2 : (rg e5 2).toNat = 2 ^ 40 := by rw [g5 2 (by decide)]; unfold set; rw [if_pos rfl]; decide
  have hw : ∀ (i : Nat), 1 ≤ i → i < 5 → Has W (D + i * 8) := fun i h1 h2 => ⟨by omega, fun j hj => w2 _ (by omega) (by omega)⟩
  refine (line_flat (b := 0x10CF) (i := 8) (a := D + 1 * 8) A4 (by decide) (by rw [h6]) (by omega) (hw 1 (by decide) (by decide)) (by omega) h2 (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel))).after fun e6 o6 m6 ⟨x1, x2, x3, x4, x5⟩ => ?_
  subst x1; have A6 := A4.keep (m' := m6) fun q h1 h2 => x5 q (by omega)
  refine (line_flat (b := 0x10E0) (i := 16) (a := D + 2 * 8) A6 (by decide) (by rw [x2, h6]) (by omega) (hw 2 (by decide) (by decide)) (by omega) (by rw [x3]; exact h2) (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel))).after fun e7 o7 m7 ⟨y1, y2, y3, y4, y5⟩ => ?_
  subst y1; have A7 := A6.keep (m' := m7) fun q h1 h2 => y5 q (by omega)
  refine (line_flat (b := 0x10F1) (i := 24) (a := D + 3 * 8) A7 (by decide) (by rw [y2, x2, h6]) (by omega) (hw 3 (by decide) (by decide)) (by omega) (by rw [y3, x3]; exact h2) (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel))).after fun e8 o8 m8 ⟨u1, u2, u3, u4, u5⟩ => ?_
  subst u1; have A8 := A7.keep (m' := m8) fun q h1 h2 => u5 q (by omega)
  refine (line_flat (b := 0x1102) (i := 32) (a := D + 4 * 8) A8 (by decide) (by rw [u2, y2, x2, h6]) (by omega) (hw 4 (by decide) (by decide)) (by omega) (by rw [u3, y3, x3]; exact h2) (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel)) (line_at (by decide) (by decide +kernel))).after fun e9 o9 m9 ⟨v1, v2, v3, v4, v5⟩ => .here ?_
  -- a line that a later step does not touch
  have c4 : ∀ {q : Nat}, (q < D + 8 ∨ D + 40 ≤ q) → m9 q = m4 q := fun h => (v5 _ (by omega)).trans ((u5 _ (by omega)).trans ((y5 _ (by omega)).trans (x5 _ (by omega))))
  have o4 : ∀ (i : Nat), 1 ≤ i → i < 5 → word m4 (D + i * 8) = word m (D + i * 8) := fun i h1 h2 => word_congr fun j hj => p4 _ (by omega)
  refine ⟨v1, fun i hi => ?_, fun i h1 h2 => ?_, fun q h1 h2 => (c4 h2).trans (p4 q (by omega))⟩
  · exact (word_congr fun j hj => c4 (by omega)).trans (p3 i (by omega) hi)
  · have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [← o4 1 (by decide) (by decide), ← x4]; exact word_congr fun j hj => (v5 _ (by omega)).trans ((u5 _ (by omega)).trans (y5 _ (by omega)))
    · rw [← o4 2 (by decide) (by decide), show word m4 (D + 2 * 8) = word m6 (D + 2 * 8) from word_congr fun j hj => (x5 _ (by omega)).symm, ← y4]; exact word_congr fun j hj => (v5 _ (by omega)).trans (u5 _ (by omega))
    · rw [← o4 3 (by decide) (by decide), show word m4 (D + 3 * 8) = word m7 (D + 3 * 8) from word_congr fun j hj => ((y5 _ (by omega)).trans (x5 _ (by omega))).symm, ← u4]; exact word_congr fun j hj => v5 _ (by omega)
    · rw [← o4 4 (by decide) (by decide), show word m4 (D + 4 * 8) = word m8 (D + 4 * 8) from word_congr fun j hj => ((u5 _ (by omega)).trans ((y5 _ (by omega)).trans (x5 _ (by omega)))).symm, ← v4]
/-- **after it the tables are as `tool_good` wants them**: nano's two programs have put theirs there before -/
theorem marks_tables {d : MachineData} {m : Mem} (A : Lies W base m) {phys : Nat} {p : Box.Places} {w : Gat.Ways} (F : Fits phys p w) (l1 : Box.Loaded p m) (l2 : Gat.Loaded w m) (hT : (rg d 7).toNat = p.tables) (hD : (rg d 6).toNat = w.gdt)
    (w1 : ∀ (q : Nat), p.tables ≤ q → q < p.tables + 16384 → W q = true) (w2 : ∀ (q : Nat), w.gdt + 8 ≤ q → q < w.gdt + 40 → W q = true)
    (far1 : p.tables + 16384 ≤ base ∨ base + 0x1180 ≤ p.tables) (far2 : w.gdt + 40 ≤ base ∨ base + 0x1180 ≤ w.gdt + 8) (apart : p.boss + 2097152 ≤ p.tables ∨ p.tables + 16384 ≤ p.boss) (apart2 : (w.tss + 104 ≤ w.gdt + 8 ∨ w.gdt + 40 ≤ w.tss) ∧ (w.idt + 4096 ≤ w.gdt + 8 ∨ w.gdt + 40 ≤ w.idt)) :
    Goes W (ours' base) d 0x1080 m fun _ o' m' => (o' = 0x1113) ∧ (Tables p m') ∧ (Gates w m') := by
  have l := F.places.low.1; have b := F.places.low.2.1; have i := F.inside
  refine (marks_flat A hT hD (by omega) w1 w2 far1 far2 (by omega)).after fun e o' m' ⟨q1, q2, q3, q4⟩ => .here ⟨q1, ⟨m, l1, q2⟩, m, l2, q3, fun k hk => q4 _ (by omega) (by omega), fun k hk => q4 _ (by omega) (by omega)⟩
end
end Level
