/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `Alike` (Kernel.lean) asks for too much. Its adapter is fixed before the run and may not depend
on the system, so it would force any two executions from one start to hold the same saved registers
after the same number of rounds. The timer may stop a program after any number of its
instructions, so they do not. Proved here: what `Alike` forces. NOT proved in Lean: that two such
executions of a looping program exist. -/
import Restricted.KernelSafe
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

theorem play_sys {R S} (a : Adapter R S) (good : a.Good) (v : Driver) (dec : Decide) (u : Setup)
    (sys sys' : Nat → S) (w : World R) (n : Nat) :
    play a v dec u sys w n = play a v dec u sys' w n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [play, ih, good.alike (sys n) (sys' n)]

theorem old_alike_forces [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (h : Alike image) (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8)
    (x y y' : Mc) (ended ended' : Bool) (fit : Fits image u) (nano : NanoDoes image)
    (b : Boot image u program x) (r : Reach image v u.blocks x y) (r' : Reach image v u.blocks x y')
    (at_ : (ended = false ∧ atM y.s image.run) ∨
      (ended = true ∧ (atM y.s image.stop ∨ atM y.s image.killed)))
    (at' : (ended' = false ∧ atM y'.s image.run) ∨
      (ended' = true ∧ (atM y'.s image.stop ∨ atM y'.s image.killed)))
    (rounds : y.round = y'.round)
    (q q' : List UInt64) (hq : q.length = 50) (hq' : q'.length = 50)
    (regs : Holds y.s image.P.toNat (words q)) (regs' : Holds y'.s image.P.toNat (words q')) :
    q = q' ∧ y.out = y'.out ∧ ended = ended' := by
  obtain ⟨a, agood, box⟩ := h.is_the_box
  obtain ⟨sys, k⟩ := box v good u program x y ended fit nano b r at_
  obtain ⟨sys', k'⟩ := box v good u program x y' ended' fit nano b r' at'
  obtain ⟨_, _, _, e⟩ := k q hq regs
  obtain ⟨_, _, _, e'⟩ := k' q' hq' regs'
  rw [rounds, play_sys _ (agood _) v decideCall u sys sys', e'] at e
  injection e with e1 _ _ e4 e5
  exact ⟨e1.symm, e4.symm, e5.symm⟩

end Restricted.Kernel
