-- SPDX-License-Identifier: GPL-2.0-only
import ProgramHelp
import Session
/-! # nano/help.lean shows the list of the specification: the same table that says which tools there are -/
namespace Tool.help
/-- the text does not depend on the input -/
theorem lit_any (x : List UInt8) (n : Nat) : ∀ s o, lit n x s o = lit n [] s o := by
  induction n with
  | zero => intro s o; rfl
  | succ n ih => intro s o; rw [lit, lit, ih]
theorem words_text (x : List UInt8) : words x (put [] 0) = 0 :: helpText := by
  have : words x (put [] 0) = words [] (put [] 0) := by simp only [words0, words1, words2, words3, words4, words5, words6, words7, words8, words9, words10, words11, words12, words13, words14, words, lit_any x]
  rw [this]; decide +kernel
/-- **`help` is right**: it is made from the table from which the command line takes its tools -/
theorem help_correct : Correct m (fun args _ _ => if args = [] then (0, helpText) else (1, [])) 0 := by
  intro args fs inp hf h
  have hb := block_at h
  rw [List.length_eq_zero_iff.1 hf] at h hb ⊢
  obtain ⟨_, _, h3⟩ := hb
  generalize block args [] inp = x at *
  rw [m]
  cases args with
  | nil => have hr : rd x 0 = 0 := UInt64.toNat_inj.1 h3
           rw [if_neg (by simp [hr])]; exact words_text x
  | cons a as => have hr : ¬ rd x 0 = 0 := fun q => by rw [q] at h3; simp at h3
                 rw [if_pos (by simpa using hr)]; rfl
end Tool.help
