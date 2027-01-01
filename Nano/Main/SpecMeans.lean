/- What some words of Spec/ must mean, said a second time and in other words.  The compiler's proofs would still hold if one of these
definitions promised LESS (a register missing in `kept`, `RunsTo` also for a later arrival); these theorems would not. -/
import Spec.Alloc
set_option autoImplicit false
namespace Proven.Top

/-- RISC-V: what a callee must keep by the psABI (sp, s0, s1, s2 to s11), and gp and tp -/
theorem kept_rv (r : Nat) : r ∈ riscvMapping.kept ↔ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 9 ∨ (18 ≤ r ∧ r ≤ 27) := by
  simp only [riscvMapping, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- ARM: what a callee must keep by the AAPCS64 (x19 to x29, and sp, which `observe` shows as 31) -/
theorem kept_arm (r : Nat) : r ∈ armMapping.kept ↔ (19 ≤ r ∧ r ≤ 29) ∨ r = 31 := by
  simp only [armMapping, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- `Outside` leaves out the bytes of the block and no others -/
theorem outside_iff (a b : UInt64) (n : Nat) : Outside a (b, n) ↔ ¬ (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) := by
  unfold Outside; dsimp only; omega

/-- the state after `n` steps, if the machine gets so far -/
def after (machine : Machine) (s : machine.State) : Nat → Option machine.State
  | 0 => some s
  | n + 1 => (after machine s n).bind machine.step

theorem after_succ (machine : Machine) (s : machine.State) (n : Nat) : after machine s (n + 1) = (machine.step s).bind fun y => after machine y n := by
  induction n with
  | zero => simp only [after, Option.bind_some]; cases machine.step s <;> rfl
  | succ n ih => rw [after, ih]; cases machine.step s <;> rfl

/-- a run ends in `t` after a number of steps, each a step of the machine -/
theorem runs_iff (machine : Machine) (s t : machine.State) : Runs machine s t ↔ ∃ n, after machine s n = some t := by
  constructor
  · intro h
    induction h with
    | stop => exact ⟨0, rfl⟩
    | step h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by rw [after_succ, h]; exact hn⟩
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => cases h; exact .stop
    | succ n ih =>
      rw [after_succ] at h
      cases q : machine.step s with
      | none => rw [q] at h; cases h
      | some y => rw [q] at h; exact .step q (ih y h)

/-- `RunsTo`: after some number of steps the machine is at `address`, and it was not there after any smaller number -/
theorem runsTo_iff (machine : Machine) (address : UInt64) (s t : machine.State) : RunsTo machine address s t ↔
    ∃ n, after machine s n = some t ∧ (machine.observe t).programCounter = address ∧
      ∀ k < n, ∀ u, after machine s k = some u → (machine.observe u).programCounter ≠ address := by
  constructor
  · intro h
    induction h with
    | stop h => exact ⟨0, rfl, h, fun k hk => absurd hk (by omega)⟩
    | step h0 h _ ih =>
      obtain ⟨n, hn, ht, hb⟩ := ih
      refine ⟨n + 1, by rw [after_succ, h]; exact hn, ht, fun k hk u hu => ?_⟩
      cases k with
      | zero => cases hu; exact h0
      | succ k => rw [after_succ, h] at hu; exact hb k (by omega) u hu
  · rintro ⟨n, h, ht, hb⟩
    induction n generalizing s with
    | zero => cases h; exact .stop ht
    | succ n ih =>
      rw [after_succ] at h
      cases q : machine.step s with
      | none => rw [q] at h; cases h
      | some y =>
        rw [q] at h
        exact .step (hb 0 (by omega) s rfl) q (ih y h fun k hk u hu => hb (k + 1) (by omega) u (by rw [after_succ, q]; exact hu))

end Proven.Top
