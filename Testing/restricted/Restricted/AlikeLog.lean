/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The log of AlikeStatement.lean loses no execution of `Step`, and adds none. -/
import Restricted.AlikeStatement
import Restricted.AlikeUser
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- the log loses no execution, and adds none -/
theorem reach_iff_ran (I : Image) (v : Driver) (blocks : UInt64) (x y : Mc) :
    Reach I v blocks x y ↔ ∃ l, Ran (Step I v blocks) x l y := by
  constructor
  · intro r
    induction r with
    | here => exact ⟨[], .here⟩
    | more y z _ st ih =>
      obtain ⟨l, run⟩ := ih
      by_cases u : User y.s
      case neg => exact ⟨l, .system run u st⟩
      have notM : ∀ a, ¬ atM y.s a := fun a h => by
        have e := h.2
        rw [show y.s.regs.get? .cur_privilege = some .User from u] at e
        cases e
      cases st with
      | cpu s' h _ round _ keeps =>
        rw [keeps (notM _)]
        have h' := h
        obtain ⟨n, ww, b, e⟩ := h'
        rcases step_cases e with c | ⟨i, rfl, _⟩
        · exact ⟨_, .instr run u c⟩
        · exact ⟨l, .wait run u h⟩
      | init _ at_ => exact absurd at_ (notM _)
      | io _ at_ => exact absurd at_ (notM _)
      | put _ at_ => exact absurd at_ (notM _)
      | time _ a b c => exact ⟨_, .time (a, b, c) run u⟩
  · rintro ⟨l, run⟩
    have cpu : ∀ (y : Mc) (s' : St), User y.s → StepTo y.s s' →
        Step I v blocks y { y with s := s' } := fun y s' u h => by
      have notM : ∀ a, ¬ atM y.s a := fun a h => by
        have e := h.2
        rw [show y.s.regs.get? .cur_privilege = some .User from u] at e
        cases e
      exact .cpu y s' h (fun d _ => notM d) y.round (fun a => absurd a (notM _)) (fun _ => rfl)
    induction run with
    | here => exact .here
    | instr _ u h ih => exact .more _ _ ih (cpu _ _ u ⟨0, true, _, h⟩)
    | wait _ u h ih => exact .more _ _ ih (cpu _ _ u h)
    | time k _ u ih => exact .more _ _ ih (.time _ u k.1 k.2.1 k.2.2)
    | system _ _ st ih => exact .more _ _ ih st

end Restricted.Kernel
