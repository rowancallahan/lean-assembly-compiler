/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE PROGRAM LEARNS NOTHING, as a statement about two executions. No adapter and no box in it.
In words:

1. Take two executions of the same image and program with the same rights, from the same reset
   registers, on disks that agree on every block the program may read. The rest of the disks and
   of the memory may differ. If time passed at the same places in the program's run and brought
   the same clock values (the same log), the printed bytes of one are the start of those of the
   other.
2. If both are where a round ends (top of the loop, `stop`, `killed`), they are at the same place,
   after as many rounds, with the same printed bytes, saved registers and window.
3. For each such execution from one start there is one from the other with the same log.

NOT covered: how long the system takes. The log counts the program's instructions, not ours; in
the model the clock stands still while our code runs. -/
import Restricted.AlikeTime
import Restricted.KernelSafe
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- `Ran mstep x l y`: an execution from `x` to `y` whose log is `l`. What the processor does in
User mode is the model's; `none` is an instruction of the program, `some k` is the clock, and a
waiting hart's idle step is not written. All other steps are `mstep` and are not written. -/
inductive Ran (mstep : Mc → Mc → Prop) (x : Mc) : List (Option Tick) → Mc → Prop
  | here : Ran mstep x [] x
  | instr {l y s'} : Ran mstep x l y → User y.s → StepTo y.s s' → (∀ v, s' ≠ idle y.s v) →
      Ran mstep x (l ++ [none]) { y with s := s' }
  | wait {l y v} : Ran mstep x l y → User y.s → StepTo y.s (idle y.s v) →
      Ran mstep x l { y with s := idle y.s v }
  | time {l y} (k : Tick) : Ran mstep x l y → User y.s →
      Ran mstep x (l ++ [some k]) { y with s := tick y.s k }
  | system {l y z} : Ran mstep x l y → ¬ User y.s → mstep y z → Ran mstep x l z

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
        by_cases w : ∃ b, s' = idle y.s b
        · obtain ⟨b, rfl⟩ := w
          exact ⟨l, .wait run u h⟩
        · exact ⟨_, .instr run u h (fun b e => w ⟨b, e⟩)⟩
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
    | instr _ u h _ ih => exact .more _ _ ih (cpu _ _ u h)
    | wait _ u h ih => exact .more _ _ ih (cpu _ _ u h)
    | time k _ u ih => exact .more _ _ ih (.time _ u k.1 k.2.1 k.2.2)
    | system _ _ st ih => exact .more _ _ ih st

/-- where a round ends -/
inductive Place where | run | stop | killed

def Place.addr (I : Image) : Place → BitVec 64
  | .run => I.run
  | .stop => I.stop
  | .killed => I.killed

/-- two machines at place `p` show the program the same: rounds, output, saved registers (400
bytes at `P`), window, and the blocks it may read -/
structure SameEnd (I : Image) (u : Setup) (p : Place) (y y' : Mc) : Prop where
  there : atM y'.s (p.addr I)
  rounds : y.round = y'.round
  out : y.out = y'.out
  saved : ∀ i < 400, y.s.mem[I.P.toNat + i]? = y'.s.mem[I.P.toNat + i]?
  window : ∀ i < winSize, y.s.mem[Kernel.window + i]? = y'.s.mem[Kernel.window + i]?
  disk : ∀ b, may u.read b → y.disk b = y'.disk b

/-- two starts that a program with the rights `u` must not be able to tell apart -/
structure TwoStarts (I : Image) (u : Setup) (program : List UInt8) (x x' : Mc) : Prop where
  boot : Boot I u program x
  boot' : Boot I u program x'
  regs : x.s.regs = x'.s.regs
  disk : ∀ b, may u.read b → x.disk b = x'.disk b

/-- THE PROGRAM LEARNS NOTHING. `sys v blocks` is the system's step; for the kernel it is
`Step I v blocks`. -/
structure LearnsNothing (I : Image) (sys : Driver → UInt64 → Mc → Mc → Prop) : Prop where
  printed : ∀ (v : Driver), v.Good → ∀ u program x x' l y y', Fits I u →
    TwoStarts I u program x x' → Ran (sys v u.blocks) x l y → Ran (sys v u.blocks) x' l y' →
    y.out <+: y'.out ∨ y'.out <+: y.out
  ends : ∀ (v : Driver), v.Good → ∀ u program x x' l y y' (p p' : Place), Fits I u →
    TwoStarts I u program x x' → Ran (sys v u.blocks) x l y → Ran (sys v u.blocks) x' l y' →
    atM y.s (p.addr I) → atM y'.s (p'.addr I) → p = p' ∧ SameEnd I u p y y'
  both : ∀ (v : Driver), v.Good → ∀ u program x x' l y (p : Place), Fits I u →
    TwoStarts I u program x x' → Ran (sys v u.blocks) x l y → atM y.s (p.addr I) →
    ∃ y', Ran (sys v u.blocks) x' l y' ∧ atM y'.s (p.addr I)

/-- WHAT IS TO BE PROVED about the linked kernel. Not proved yet. `NanoDoes` is the link to nano's
theorem; the hook classes are assumptions on functions that the model leaves open. -/
def Goal : Prop :=
  ∀ [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    [LocalHooks Kernel.window (Kernel.window + winSize)],
    NanoDoes image → LearnsNothing image (Step image)

end Restricted.Kernel
