-- SPDX-License-Identifier: GPL-2.0-only
import ProgramShow
import Shown
/-! # nano/next/step.lean draws as nano/step.lean does: these functions have the same text, so the theorems of Cells.lean, Output.lean and Pages.lean hold for it, too -/
namespace Show
theorem cel_is : @cel = @Step.cel := rfl
theorem pad_is : @pad = @Step.pad := rfl
theorem hgt_is : @hgt = @Step.hgt := rfl
theorem byt_is : @byt = @Step.byt := rfl
theorem wid_is : @wid = @Step.wid := rfl
theorem wide_is : ∀ n x i e p, wide n x i e p = Step.wide n x i e p
  | 0, _, _, _, _ => rfl
  | n + 1, x, i, e, p => by rw [wide, Step.wide, wide_is n]; rfl
theorem solid_is : ∀ n x i e t, solid n x i e t = Step.solid n x i e t
  | 0, _, _, _, _ => rfl
  | n + 1, x, i, e, t => by rw [solid, Step.solid, solid_is n]
theorem drw_is : ∀ n x c w i e t p o, drw n x c w i e t p o = Step.drw n x c w i e t p o
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, x, c, w, i, e, t, p, o => by rw [drw, Step.drw, drw_is n]; rfl
theorem row_is (x c w i e k o) : row x c w i e k o = Step.row x c w i e k o := by unfold row Step.row; simp only [wide_is, solid_is, drw_is]; rfl
theorem lit_is : ∀ n x c w p s o, lit n x c w p s o = Step.lit n x c w p s o
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, x, c, w, p, s, o => by rw [lit, Step.lit, lit_is n]; rfl
theorem num_is : ∀ n x a o, num n x a o = Step.num n x a o
  | 0, _, _, _ => rfl
  | n + 1, x, a, o => by rw [num, Step.num, num_is n]
theorem count_is : ∀ n x i e a, count n x i e a = Step.count n x i e a
  | 0, _, _, _, _ => rfl
  | n + 1, x, i, e, a => by rw [count, Step.count, count_is n]
theorem tally_is (x c i e a b t z o) : tally x c i e a b t z o = Step.tally x c i e a b t z o := by unfold tally Step.tally; simp only [lit_is, num_is, count_is]; rfl
theorem more_is (x c i e o) : more x c i e o = Step.more x c i e o := tally_is ..
theorem early_is (x c i e o) : early x c i e o = Step.early x c i e o := tally_is ..
theorem out_is : ∀ n x c i e k o, out n x c i e k o = Step.out n x c i e k o
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, x, c, i, e, k, o => by rw [out, Step.out]; simp only [out_is n, row_is, more_is, wide_is]; rfl
theorem stop_is : ∀ n x c i e k f, stop n x c i e k f = Step.stop n x c i e k f
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, x, c, i, e, k, f => by rw [stop, Step.stop]; simp only [stop_is n, wide_is]; rfl
theorem prior_is : ∀ n x c i t e k, prior n x c i t e k = Step.prior n x c i t e k
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, x, c, i, t, e, k => by rw [prior, Step.prior]; simp only [prior_is n, stop_is]
end Show
