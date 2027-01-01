-- SPDX-License-Identifier: GPL-2.0-only
import Runs
/-! # Loops of the model, one round at a time -/
set_option autoImplicit false
open Sail
namespace Runs
variable {m : Type → Type} [Monad m] {β : Type}
/-- the loop `[a:b]i` from `i` on, counted -/
def round (b : Int) (f : Int → β → m (ForInStep β)) : Nat → Int → β → m β
  | 0, _, x => pure x
  | n + 1, i, x => do match ← f i x with | .done y => pure y | .yield y => round b f n (i + 1) y
theorem loop_eq (a b : Int) (h0 : (1 : Int) ≠ 0) (f : Int → β → m (ForInStep β)) (n : Nat) : ∀ (i : Int) (x : β) (hs : (i - a) % 1 = 0), a ≤ i → (b + 1 - i).toNat = n →
    IntRange.forIn'.loop ⟨a, b, 1, h0⟩ (fun i _ y => f i y) x i hs = round b f n i x := by
  induction n with
  | zero =>
    intro i x hs h1 h2; rw [IntRange.forIn'.loop, dite_eq_right]; rfl
    simp only [Membership.mem]; simp; omega
  | succ n ih =>
    intro i x hs h1 h2; rw [IntRange.forIn'.loop, dite_eq_left]
    · rw [round]; congr 1; funext y; cases y <;> simp; exact ih _ _ _ (by omega) (by omega)
    · simp only [Membership.mem]; simp; omega
theorem forIn_eq (a b : Int) (f : Int → β → m (ForInStep β)) (x : β) (h) : forIn (⟨a, b, 1, h⟩ : IntRange) x f = round b f (b + 1 - a).toNat a x := by
  exact loop_eq a b h f _ a x _ (by omega) rfl
end Runs
