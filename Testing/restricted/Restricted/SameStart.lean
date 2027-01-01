/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- BETWEEN A STOP AND THE NEXT START the system leaves every register it does not set (`Kept`,
WayRun.lean: all but x1..x31, pc and the control registers listed there). So what the program left
in the float, vector and other such registers is what it finds again, and nothing of the system's.
Two theorems: from the program's trap, and from reset, to the program's next instruction.

NOT here: the values of the registers that the system does set (ALIKE_PLAN.md row 3). -/
import Restricted.KernelSafe
import Restricted.KernelOneRound
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box
open Proven (xval)

/-- float, vector, rounding and other registers are among them; `x1` and `pc` are not -/
example : (∀ r ∈ [Register.f0, .f31, .vr0, .vr31, .fcsr, .vl, .vtype, .vstart, .ssp, .mhartid,
    .menvcfg, .mseccfg, .scounteren, .stvec, .sscratch], Kept r) ∧
    ¬ Kept .x1 ∧ ¬ Kept .PC := by
  unfold Kept written
  decide

/-- From the moment the box has given the processor back, every run gets to the program again (or
to the end), and there the registers that the system never writes are what they were. -/
theorem trap_to_start [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (good : v.Good) (u : Setup) (program : List UInt8) (x y : Mc)
    (fit : Fits image u) (nano : NanoDoes image) (b : Boot image u program x)
    (r : Reach image v u.blocks x y) (at_ : atM y.s afterDown) :
    Until image v u.blocks (Good image v u.blocks u x.disk)
      (fun z => (InUser u x.disk z ∨ atM z.s image.stop ∨ atM z.s image.killed) ∧
        ∀ q, Kept q → z.s.regs.get? q = y.s.regs.get? q) y := by
  have g := good_for_ever v good u program x y fit nano b r
  have e27 : afterDown = ip 27 := by decide +kernel
  have t : Trapped u y.s := g.2.2.2 (e27 ▸ at_)
  obtain ⟨p, hp, input, even⟩ := t.input
  refine after_trap (G := Until image v u.blocks (Good image v u.blocks u x.disk) _)
    (fun c g _ _ n => .step c g n) (ad := answers) (fun _ _ => rfl) good rfl fit nano y.s y t g.1
    p hp input even (windowOf y.s.mem) (by simp [windowOf]) (windowOf_holds t.ram)
    (fun z done => ?_)
  rcases done.phase with ⟨_, top⟩ | ⟨_, e⟩
  · exact to_down top fun s' d =>
      (into_box top fit d { z with round := z.round + 1 } top.disk).then_ fun c h =>
        .here _ ⟨.inl h.1, fun q kq => (h.2 q kq).trans (done.kept q kq)⟩
  · refine .here _ ⟨.inr ?_, done.kept⟩
    obtain ⟨z0, xs, m, h, _⟩ := e.at_
    obtain ⟨m', mh⟩ := h.own.mach
    have ends : image.stop = ip 117 ∧ image.killed = ip 119 := by decide +kernel
    rcases e.which with w | w <;> rw [w] at h
    · exact .inl ⟨by rw [ends.1]; exact h.here, mh.priv⟩
    · exact .inr ⟨by rw [ends.2]; exact h.here, mh.priv⟩

/-- From reset, every run gets to the program, and there the registers that the system never writes
are as at reset. -/
theorem boot_to_start [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    (v : Driver) (u : Setup) (program : List UInt8) (x : Mc) (fit : Fits image u)
    (b : Boot image u program x) :
    Until image v u.blocks (Good image v u.blocks u x.disk)
      (fun z => InUser u x.disk z ∧ ∀ q, Kept q → z.s.regs.get? q = x.s.regs.get? q) x := by
  refine (start_run b).then_ fun c h => ?_
  obtain ⟨⟨at_, bl⟩, dk, _, _⟩ := h
  have top := top_of_start b fit at_ bl dk
  have same : ∀ q, Kept q → c.s.regs.get? q = x.s.regs.get? q := fun q kq =>
    at_.frame q kq.not_x (kq.ne .PC (by decide)) (kq.ne .nextPC (by decide))
      (kq.ne .minstret (by decide)) (kq.ne .minstret_increment (by decide))
      (kq.ne .mtvec (by decide))
  exact to_down top fun s' d =>
    (into_box top fit d { c with round := c.round + 1 } top.disk).then_ fun z h =>
      .here _ ⟨h.1, fun q kq => (h.2 q kq).trans (same q kq)⟩

end Restricted.Kernel
