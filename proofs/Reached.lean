-- SPDX-License-Identifier: GPL-2.0-only
import Booted
import Starts
/-! # The state in which the line `r:2 w:2 S a x` is typed, and Enter is pressed
The rounds of Booted.lean one after the other: a state that `Rounds` reaches from a `Start`, and what `enter_machine` asks of it. The disks `d` may be any that have the mark and the limits. -/
set_option autoImplicit false
deriving instance DecidableEq for Sandbox.Space, Sandbox.Rights, Sandbox.Meaning
namespace Sys
theorem step {key : Nat} {d : Nat → Nat → List UInt8} {M M' : Mem} {x x' : List UInt8} {r : List Rec} (a : m x = r.flatMap enc) (b : (acts key D0 r (M, x)).2 = x') (e : M' = (acts key D0 r (M, x)).1) (c : Cans key D0 d r (M, x)) : Round ⟨M, d, x⟩ ⟨M', d, x'⟩ := by
  have h := @round_acts key D0 d (M, x) r a c; generalize acts key D0 r (M, x) = q at *; rw [b, ← e] at h; exact h
def R0 : Nat := 0x100000000
def B0 : Nat := 0x10000000
/-- `boxtables` says yes to these places -/
theorem places0 (j : Nat) (hj : j < 4) : (pl R0 B0 j).Small ∧ (pl R0 B0 j).Good := by
  refine ⟨by unfold Box.Places.Small pl MEM TAB R0 B0; dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold pl MEM TAB R0 B0 <;> dsimp only <;> (try unfold Box.Apart) <;> omega
theorem gates0 : (ways B0).Small := by unfold Gat.Ways.Small ways B0; dsimp only; omega
section
variable {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q)
include same
theorem tables_1 : Cans 0 D0 d r1 (M1, x1) := cans_tables (l1 := r1.take 7) (l2 := r1.drop 8) same (by decide +kernel) (by decide +kernel) (by decide +kernel) (places0 0 (by decide)).1 (places0 0 (by decide)).2 (by decide +kernel)
theorem tables_2 : Cans 0 D0 d r2 (M2, x2) := cans_tables (l1 := r2.take 8) (l2 := r2.drop 9) same (by decide +kernel) (by decide +kernel) (by decide +kernel) (places0 1 (by decide)).1 (places0 1 (by decide)).2 (by decide +kernel)
theorem tables_3 : Cans 0 D0 d r3 (M3, x3) := cans_tables (l1 := r3.take 8) (l2 := r3.drop 9) same (by decide +kernel) (by decide +kernel) (by decide +kernel) (places0 2 (by decide)).1 (places0 2 (by decide)).2 (by decide +kernel)
theorem tables_4 : Cans 0 D0 d r4 (M4, x4) := cans_tables (l1 := r4.take 8) (l2 := r4.drop 9) same (by decide +kernel) (by decide +kernel) (by decide +kernel) (places0 3 (by decide)).1 (places0 3 (by decide)).2 (by decide +kernel)
theorem gates_5 : Cans 0 D0 d r5 (M5, x5) := cans_gates (l1 := r5.take 4) (l2 := r5.drop 5) same (by decide +kernel) (by decide +kernel) (by decide +kernel) gates0 (by decide +kernel)
/-- **the state at Enter is reached** -/
theorem reached : Rounds ⟨M0, d, x0⟩ ⟨M25, d, x25⟩ := by
  have e : ∀ {key : Nat} {l : List Rec} {s : Mem × List UInt8}, l.all easy = true → Cans key D0 d l s := cans_easy same
  refine .more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.more (.none _) (step out_0 in_0 rfl (e (by decide +kernel)))) (step out_1 in_1 rfl (tables_1 same))) (step out_2 in_2 rfl (tables_2 same))) (step out_3 in_3 rfl (tables_3 same))) (step out_4 in_4 rfl (tables_4 same))) (step out_5 in_5 rfl (gates_5 same))) (step out_6 in_6 rfl (e (by decide +kernel)))) (step out_7 in_7 rfl (e (by decide +kernel)))) (step out_8 in_8 rfl (e (by decide +kernel)))) (step out_9 in_9 rfl (e (by decide +kernel)))) (step out_10 in_10 rfl (e (by decide +kernel)))) (step out_11 in_11 rfl (e (by decide +kernel)))) (step out_12 in_12 rfl (e (by decide +kernel)))) (step out_13 in_13 rfl (e (by decide +kernel)))) (step out_14 in_14 rfl (e (by decide +kernel)))) (step out_15 in_15 rfl (e (by decide +kernel)))) (step out_16 in_16 rfl (e (by decide +kernel)))) (step out_17 in_17 rfl (e (by decide +kernel)))) (step out_18 in_18 rfl (e (by decide +kernel)))) (step out_19 in_19 rfl (e (by decide +kernel)))) (step out_20 in_20 rfl (e (by decide +kernel)))) (step out_21 in_21 rfl (e (by decide +kernel)))) (step out_22 in_22 rfl (e (by decide +kernel)))) (step out_23 in_23 rfl (e (by decide +kernel)))) (step out_24 in_24 rfl (e (by decide +kernel)))
omit same in
theorem start0 : Start ⟨M0, d, x0⟩ := by
  have c : CEL = 0x1200000 := rfl
  refine ⟨fun i h => ?_, fun i => rfl, (by show n8 M0 0x1300018 + 0x12000000 < _; decide +kernel), (by show n8 M0 0x1300010 + 0x200000 < _; decide +kernel)⟩
  show M0 i = 0; unfold M0; rw [patch_out i (by unfold Extra at h; omega)]
/-! ## What stands there -/
omit same in
theorem at_phase : phase ⟨M25, d, x25⟩ = 3 := by show n8 M25 (CEL + 32) = 3; decide +kernel
omit same in
theorem at_key : n8 M25 (CEL + 16) = 13 := by decide +kernel
omit same in
theorem at_long : n8 M25 (CEL + 96) = 13 := by decide +kernel
omit same in
theorem at_disk : n8 M25 (CEL + 72) = 0 := by decide +kernel
omit same in
theorem at_last : n8 M25 (CEL + 80) = 2999 := by decide +kernel
omit same in
/-- what is typed -/
theorem at_line : lineOf ⟨M25, d, x25⟩ = "r:2 w:2 S a x".toUTF8.toList := by show slice M25 LIN (n8 M25 (CEL + 96)) = _; decide +kernel
/-- it means: the program `S` runs with the words `a` and `x`, and may read and write partition 2 -/
theorem at_means : Sandbox.line (layoutOf ⟨M25, d, x25⟩) (lineOf ⟨M25, d, x25⟩) = .runs ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩ [83] [[97], [120]] := by
  rw [at_line]; unfold layoutOf; dsimp only; rw [at_disk, at_last, show d (0 % 4294967296) 0 = mark0 from same 0 (by decide)]; decide +kernel
theorem at_part (q : Nat) : part1 ⟨M25, d, x25⟩ q = d 0 (8 + q) := by
  unfold part1; dsimp only; rw [at_disk, show d (0 % 4294967296) 0 = mark0 from same 0 (by decide), show begin1 mark0 = 8 by decide +kernel]
theorem at_blocks : blocks1 ⟨M25, d, x25⟩ = 2560 := by
  unfold blocks1; dsimp only; rw [at_disk, show d (0 % 4294967296) 0 = mark0 from same 0 (by decide)]; decide +kernel
end
end Sys
