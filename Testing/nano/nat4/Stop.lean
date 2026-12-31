/- Stop.lean: what the trial's operations on `Nat` say (Sem in nat4.patch): Lean's exact result, or the stop `.big` EXACTLY when that result is 2^64 or more; and the tests that the machine code can use.
`lake env lean Stop.lean` in the package of build.sh. -/
import Nano.Main.SemCore
namespace Nat4
open NanoMain

/-- the exact operation behind each built-in function -/
def exact : Nat → Nat → Nat → Nat
  | 11, a, b => a + b | 12, a, b => a - b | 13, a, b => a * b | 14, a, b => a / b | _, a, b => a % b

/-- **right or a stop, two-sided**: for every operation and all words -/
theorem prim_exact (cx : Ctx) (p : Nat) (h : 11 ≤ p ∧ p ≤ 15) (a b : UInt64) :
    ((exact p a.toNat b.toNat < 2 ^ 64) ∧ (∃ c : UInt64, prim cx p [.w a, .w b] = .ok [.w c] ∧ c.toNat = exact p a.toNat b.toNat)) ∨
    ((2 ^ 64 ≤ exact p a.toNat b.toNat) ∧ (prim cx p [.w a, .w b] = .error .big)) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  obtain ⟨h1, h2⟩ := h
  have hp : p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [exact, prim]
  · by_cases hc : a.toNat + b.toNat < 2 ^ 64
    · left; refine ⟨hc, a + b, by simp only [hc, ite_true], ?_⟩; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hc
    · right; exact ⟨Nat.le_of_not_lt hc, by simp only [hc, ite_false]⟩
  · left; refine ⟨by omega, _, rfl, ?_⟩
    split
    · rename_i hc; rw [UInt64.lt_iff_toNat_lt] at hc; simp only [UInt64.toNat_zero]; omega
    · rename_i hc; rw [UInt64.lt_iff_toNat_lt] at hc
      exact UInt64.toNat_sub_of_le a b (by rw [UInt64.le_iff_toNat_le]; omega)
  · by_cases hc : a.toNat * b.toNat < 2 ^ 64
    · left; refine ⟨hc, a * b, by simp only [hc, ite_true], ?_⟩; rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt hc
    · right; exact ⟨Nat.le_of_not_lt hc, by simp only [hc, ite_false]⟩
  · left; exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha, _, rfl, UInt64.toNat_div a b⟩
  · left; exact ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha, _, rfl, UInt64.toNat_mod a b⟩

/-- the code's test for `+`: the wrapped sum is below an operand -/
theorem add_test (a b : UInt64) : (a + b < a) ↔ (2 ^ 64 ≤ a.toNat + b.toNat) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; omega

/-- the code's test for `*`: dividing the wrapped product by `a` does not give `b` back -/
theorem mul_test (a b : UInt64) : (a ≠ 0 ∧ (a * b) / a ≠ b) ↔ (2 ^ 64 ≤ a.toNat * b.toNat) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  constructor
  · intro ⟨h0, h1⟩
    refine Nat.le_of_not_lt fun hc => h1 ?_
    apply UInt64.toNat_inj.mp
    have hz : 0 < a.toNat := Nat.pos_of_ne_zero fun e => h0 (UInt64.toNat_inj.mp e)
    rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt hc, Nat.mul_div_cancel_left _ hz]
  · intro hc
    have h0 : a ≠ 0 := by intro e; subst e; simp at hc
    refine ⟨h0, fun e => ?_⟩
    have e' := congrArg UInt64.toNat e
    rw [UInt64.toNat_div, UInt64.toNat_mul] at e'
    have h1 : b.toNat * a.toNat ≤ (a.toNat * b.toNat) % 2 ^ 64 := by
      have := Nat.div_mul_le_self ((a.toNat * b.toNat) % 2 ^ 64) a.toNat
      rwa [e'] at this
    have h2 := Nat.mod_lt (a.toNat * b.toNat) (show 0 < 2 ^ 64 by decide)
    rw [Nat.mul_comm] at h1; omega

#print axioms prim_exact
#print axioms add_test
#print axioms mul_test
end Nat4
