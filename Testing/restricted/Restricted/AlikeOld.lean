/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `Alike`, the first statement that the program learns nothing, asks for too much. Its adapter is fixed before the run and may not depend
on the system, so it would force any two executions from one start to hold the same saved registers
after the same number of rounds. The timer may stop a program after any number of its
instructions, so they do not. Proved here: what `Alike` forces. NOT proved in Lean: that two such
executions of a looping program exist. -/
import Restricted.KernelSafe
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/- The old statement, as it stood in Kernel.lean. -/

/-- it does what the abstract box does, and so two runs that differ only in what the program may
not read look alike -/
structure Alike [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (I : Image) : Prop where
  /-- it is the abstract box: every arrival at the top of the loop (`run`), and the arrival at
  `stop` or `killed` where a run ends, is `Box.play` after as many rounds. (After that the kernel
  only leaves QEMU.) The adapter depends only on the registers at reset (they hold the
  clocks), not on memory or disk. So `Box.Promise` applies to two starts with the same registers. -/
  is_the_box : ∃ a : (∀ r : Register, Option (RegisterType r)) → Adapter (List UInt64) St,
    (∀ g, (a g).Good) ∧
    ∀ (v : Driver), v.Good → ∀ u program x y (ended : Bool), Fits I u → NanoDoes I →
    Boot I u program x → Reach I v u.blocks x y →
    (ended = false ∧ atM y.s I.run) ∨
      (ended = true ∧ (atM y.s I.stop ∨ atM y.s I.killed)) →
    ∃ sys : Nat → St, ∀ regs : List UInt64, regs.length = 50 →
      Holds y.s I.P.toNat (words regs) →
      ∃ memory, memory.length = winSize ∧ Holds y.s window memory ∧
        play (a x.s.regs.get?) v decideCall u sys ⟨regs0, program, x.disk, [], false⟩ y.round =
          ⟨regs, memory, y.disk, y.out, ended⟩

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
