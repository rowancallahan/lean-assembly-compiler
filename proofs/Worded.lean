-- SPDX-License-Identifier: GPL-2.0-only
import Pressing
/-! # The round after Enter
Reached.lean ends where Enter is pressed. Here nano's `words` cuts the line into words. Computed by the kernel, as there. Reread.lean and Given.lean go on; in one file the rounds would need too much memory. -/
set_option autoImplicit false
namespace Sys
/-- Enter: up to the record that runs `words` -/
def r25 : List Rec := recs% m x25
theorem out_25 : m x25 = List.flatMap enc r25 := by decide +kernel
def s25 : Mem × List UInt8 := acts 0 D0 (r25.take 6) (M25, x25)
/-- what `words` says of the 13 letters: the four words with a 0 behind each, and a 0 -/
def wordsOut : List UInt8 := bytes% Words.m (slice s25.1 0 13)
theorem words_said : Words.m (slice s25.1 0 13) = wordsOut := by decide +kernel
def after25 : Mem := patch (CEL + 8) 8 (digit8 wordsOut.length) (patch 0x200000 wordsOut.length (fun j => wordsOut.getD j 0) s25.1)
def M26 : Mem := (acts 0 D0 (r25.drop 7) (after25, s25.2)).1
def x26 : List UInt8 := bytes% (acts 0 D0 (r25.drop 7) (after25, s25.2)).2
theorem in_25 : (acts 0 D0 (r25.drop 7) (after25, s25.2)).2 = x26 := by decide +kernel
section
variable {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q)
/-- the record that runs `words` -/
theorem words_obeys {s : Mem} {x : List UInt8} (h : Words.m (slice s 0 13) = wordsOut) : Obey 3 2 13 0 ⟨s, d, x⟩ ⟨patch (CEL + 8) 8 (digit8 wordsOut.length) (patch 0x200000 wordsOut.length (fun j => wordsOut.getD j 0) s), d, x⟩ := by
  have c1 : CEL = 0x1200000 := rfl
  have l : wordsOut.length = 15 := by decide +kernel
  refine .inr (.inr (.inr (.inl ⟨rfl, by decide, rfl, rfl, ⟨wordsOut, by omega, fun e => by omega, fun e => by omega, fun _ => h.symm, fun e => by omega, fun i hi => ?_, fun i hi => ?_, fun i h1 h2 => ?_⟩, fun i h1 h2 => ?_⟩)))
  · dsimp only; rw [patch_out _ (by omega), patch_in _ (by omega)]
  · dsimp only; rw [patch_in _ hi, digit8]
  · dsimp only; rw [patch_out _ (by omega), patch_out _ (by omega)]
  · dsimp only; rw [patch_out _ (by omega), patch_out _ (by omega)]
include same
theorem round_25 : Round ⟨M25, d, x25⟩ ⟨M26, d, x26⟩ := by
  have e1 := acts_exec (key := 0) (r25.take 6) (s := (M25, x25)) (o := []) (b := ⟨M25, d, x25⟩) (cans_easy same (by decide +kernel)) (.nil _)
  have e2 : Exec ([] ++ (r25.take 6).flatMap enc ++ enc (3, 2, 13, 0)) ⟨M25, d, x25⟩ ⟨after25, d, s25.2⟩ :=
    .snoc e1 (enc_length _) (by obtain ⟨f1, f2, f3, f4⟩ := field_enc 3 2 13 0; rw [f1, f2, f3, f4]; exact words_obeys words_said)
  have e3 := acts_exec (key := 0) (r25.drop 7) (s := (after25, s25.2)) (cans_easy same (by decide +kernel)) e2
  rw [in_25] at e3
  have w : m x25 = [] ++ (r25.take 6).flatMap enc ++ enc (3, 2, 13, 0) ++ (r25.drop 7).flatMap enc := out_25.trans (by decide +kernel)
  show Exec (m x25) _ _; rw [w]; exact e3
end
end Sys
