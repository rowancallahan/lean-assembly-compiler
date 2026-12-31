/- What some words of Spec/ must mean, said a second time and in other words.  The compiler's proofs would still hold if one of these
definitions promised LESS (a register missing in `kept`, `Halted` always true); these theorems would not. -/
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

/-- a halted state has no step to any other -/
theorem halted_iff (machine : Machine) (s : machine.State) : Halted machine s ↔ ∀ t, machine.step s ≠ some t := by
  unfold Halted; cases machine.step s <;> simp

/-- a run ends in `t` after a number of steps, each a step of the machine -/
theorem runs_iff (machine : Machine) (s t : machine.State) :
    Runs machine s t ↔ ∃ n : Nat, Nat.rec (some s) (fun _ q => q.bind machine.step) n = some t := by
  have more : ∀ n (x : machine.State), Nat.rec (some x) (fun _ q => q.bind machine.step) (n + 1) =
      (machine.step x).bind fun y => (Nat.rec (some y) (fun _ q => q.bind machine.step) n : Option machine.State) := by
    intro n x
    induction n with
    | zero => show machine.step x = _; cases machine.step x <;> rfl
    | succ n ih =>
      show Option.bind (Nat.rec (some x) (fun _ q => q.bind machine.step) (n + 1)) machine.step = _
      rw [ih]; cases machine.step x <;> rfl
  constructor
  · intro h
    induction h with
    | stop => exact ⟨0, rfl⟩
    | step h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, by rw [more, h]; exact hn⟩
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => cases h; exact .stop
    | succ n ih =>
      rw [more] at h
      cases q : machine.step s with
      | none => rw [q] at h; cases h
      | some y => rw [q] at h; exact .step q (ih y h)

end Proven.Top
