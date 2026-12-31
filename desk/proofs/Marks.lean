-- SPDX-License-Identifier: GPL-2.0-only
import Alike
/-! # Two promises more, each with a mistake for which it is false -/
namespace Desk
/-! ## A line of letters that is cut says so -/
/-- a way to draw letters `a` to `b - 1` of the input into `e` pixels: if more of them are there than fit, the last cell that fits is a red `>`, whatever letter stands there. `w`: the width of a letter -/
def Marked (line : List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Colour) : Prop := ∀ (x : List UInt8) (a b s e i : Nat) (c : UInt64), let w := at' x 528
  (a < 2 ^ 32 ∧ b < 2 ^ 32) ∧ (e < 65536 ∧ i < 65536) → a + e / w < b → i / w + 1 = e / w → line x (u a) (u b) (u s) c (u e) (u i) = Paint.ink x 528 62 (u (i % w)) (u s) * 65536
theorem cut_is_marked : Marked (Paint.pix · 1) := by
  intro x a b s e i c w ⟨⟨ha, hb⟩, he, hi⟩ more last
  have hw := at_lt x 528; have d1 : e / w ≤ e := Nat.div_le_self ..; have d2 : i / w ≤ i := Nat.div_le_self ..
  unfold Paint.pix; simp only [show ((1 : UInt64) == 1) = true from rfl, Bool.true_or, show ((1 : UInt64) == 5) = false from rfl, if_true, Bool.false_and, Bool.false_eq_true, if_false]
  rw [show rd x 528 = u w from rd_u x (p := 528) (by decide), u_div (sb (by omega)) (sb (by omega)), u_div (sb (by omega)) (sb (by omega)), u_mod (sb (by omega)) (sb (by omega)), show (1 : UInt64) = u 1 from rfl, u_add, u_add, u_add]
  generalize e / w = p at *; generalize i / w = q at *
  simp only [u_lt (sb (show a + p < 2 ^ 62 by omega)) (sb (show b < 2 ^ 62 by omega)), u_le (sb (show p < 2 ^ 62 by omega)) (sb (show q + 1 < 2 ^ 62 by omega)), u_beq (sb (show q + 1 < 2 ^ 62 by omega)) (sb (show p < 2 ^ 62 by omega)), Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [if_pos ⟨more, by omega⟩, if_pos (.inl last)]
/-- a font of one pixel for each letter, all covered but the space; then two letters -/
def tiny : List UInt8 := List.replicate 528 0 ++ [1, 1, 0] ++ List.replicate 94 255 ++ [65, 66]
/-- a mistake, and how the first version was: the line just ends -/
theorem cut_silently_is_not_marked : ¬ Marked fun x a b s c _ i => if a + i / rd x 528 < b then Paint.ink x 528 (rd x (a + i / rd x 528)) (i % rd x 528) s * c else 0 := fun h =>
  absurd (h tiny 625 627 0 1 0 65793 (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ## After a tick only some lines are drawn -/
/-- a clock keeps to its lines: `first` to `first + n - 1` of `h`, where `n` is three times the height of the font, or what is there. In all others it draws the same for every time; so they need not be drawn again (`quiet`) -/
def KeepsLines (draw : Font → List UInt8 → Drawing) : Prop := ∀ (f : Font) (t t' : List UInt8) (w h a b : Nat), ¬(middle (3 * f.high) h ≤ b ∧ b < middle (3 * f.high) h + min (3 * f.high) h) → b < h → draw f t w h a b = draw f t' w h a b
theorem clock_keeps_lines : KeepsLines clock := by
  intro f t t' w h a b out hb; have : middle (3 * f.high) h = 0 ∨ 3 * f.high ≤ h := by unfold middle; omega
  unfold clock; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
/-- a mistake: a clock whose text reaches one line further down -/
theorem grown_does_not : ¬ KeepsLines fun f t w h a b => clock f t w h a (b - 1) := fun h =>
  absurd (h ⟨1, 1, fun c _ _ => c⟩ (List.replicate 16 1) (List.replicate 16 2) 16 9 4 6 (by decide) (by decide)) (by decide +kernel)
end Desk
