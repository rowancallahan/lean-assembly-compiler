/- STATEMENT 3 over many steps: from the start until the first trap, that trap step included. -/
import Restricted.Confined
import Restricted.Many
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- Memory outside `[lo, hi)` is the same in `s` and `t`. -/
def Outside (lo hi : Nat) (s t : St) : Prop := ∀ x, x < lo ∨ hi ≤ x → t.mem[x]? = s.mem[x]?

/-- MPRV is off. -/
def NoMPRV (s : St) : Prop := ∀ m, s.regs.get? .mstatus = some m → _get_Mstatus_MPRV m = 0#1

/-- A step from User, trap or not, keeps the two hypotheses of `user_step_confined`. -/
theorem step_keeps [QuietHooks] {lo hi : Nat} {s t : St} (u : User s) (one : StepTo s t)
    (noMPRV : NoMPRV s) (region : Confined lo hi s) : NoMPRV t ∧ Confined lo hi t := by
  obtain ⟨n, w, b, e⟩ := one
  obtain ⟨regs, ms, _⟩ := user_step_rights n w b s t u e
  refine ⟨fun m hm => ?_, region.move (regs _ (by simp [rightsRegs]))
    (regs _ (by simp [rightsRegs]))⟩
  rw [hm] at ms
  cases hs : s.regs.get? .mstatus with
  | none => rw [hs] at ms; cases ms
  | some m0 =>
    rw [hs] at ms
    rw [(fields_always (Option.some.inj ms)).1]
    exact noMPRV m0 hs

theorem UserRun.last {n : Nat} {s t : St} (run : UserRun n s t) : User t := by
  induction run with
  | nil u => exact u
  | cons _ _ _ ih => exact ih

/-- While the machine stays in User mode: nothing outside the region changes, and the hypotheses
still hold at the end. -/
theorem UserRun.confined [QuietHooks] [QuietMemory] {lo hi n : Nat} {s t : St}
    (run : UserRun n s t) (noMPRV : NoMPRV s) (region : Confined lo hi s) :
    Outside lo hi s t ∧ NoMPRV t ∧ Confined lo hi t := by
  induction run with
  | nil _ => exact ⟨fun _ _ => rfl, noMPRV, region⟩
  | cons u one _ ih =>
    obtain ⟨m1, r1⟩ := step_keeps u one noMPRV region
    obtain ⟨out, m2, r2⟩ := ih m1 r1
    obtain ⟨n, w, b, e⟩ := one
    exact ⟨fun x hx => (out x hx).trans (user_step_confined lo hi n w b _ _ u noMPRV region e x hx),
      m2, r2⟩

/-- Either all `n` steps stay in User mode and nothing outside the region has changed, or there is
a first step that leaves User mode, and up to and including that step nothing outside has. What
happens after it (the kernel's code) is not restricted. -/
theorem many_steps_confined [QuietHooks] [QuietMemory] {lo hi n : Nat} {s s' : St} (u : User s)
    (noMPRV : NoMPRV s) (region : Confined lo hi s) (h : Steps n s s') :
    (UserRun n s s' ∧ Outside lo hi s s') ∨ ∃ k j t v, k + 1 + j = n ∧ UserRun k s t ∧
      StepTo t v ∧ TrapOf s v ∧ Outside lo hi s v ∧ Steps j v s' := by
  rcases many_steps u h with ⟨run, _⟩ | ⟨k, j, t, v, len, run, _, one, trap, after⟩
  · exact Or.inl ⟨run, (run.confined noMPRV region).1⟩
  · obtain ⟨out, m, r⟩ := run.confined noMPRV region
    have ut : User t := run.last
    refine Or.inr ⟨k, j, t, v, len, run, one, trap, fun x hx => ?_, after⟩
    obtain ⟨n, w, b, e⟩ := one
    exact (user_step_confined lo hi n w b _ _ ut m r e x hx).trans (out x hx)

end Restricted
