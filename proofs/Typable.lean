-- SPDX-License-Identifier: GPL-2.0-only
import Becomes
import Path
/-! # The names of the library and the names that can be typed (`fine` in spec/Files.lean, `name` in spec/Volumes.lean) -/
namespace Files
/-- each fine name can be typed, as `ls` shows it -/
theorem fine_typed {a : Name} (h : fine a) : ∃ s : Text, Volumes.name s = some a :=
  ⟨_, by rw [Path.shown_means (a ++ List.replicate 21 0) (by simp [h.1]), List.take_left' h.1]⟩
/-- but this can be typed, and is not fine: as an entry it would be a deleted one -/
theorem typed_not_fine : Volumes.name (txt "\\xe5") = some (0xE5 :: List.replicate 10 32) ∧ ¬ fine (0xE5 :: List.replicate 10 32) := by
  refine ⟨by decide +kernel, fun h => ?_⟩; have := (h.2.2.1 0xE5 (by decide)).2.1; exact absurd this (by decide)
end Files
