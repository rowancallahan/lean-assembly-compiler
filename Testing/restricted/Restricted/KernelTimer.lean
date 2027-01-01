/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE TIMER ENDS A RUN, whatever the program does: `down` leaves the alarm at `mtime + slice`;
the model's tick that brings `mtime` there sets the timer bit; with that bit a running program
traps at its next step, and box.S brings the processor back to the caller.
Not covered: a program that is waiting (`wrs`). It is woken first; not proved here. -/
import Restricted.KernelTrip
import Restricted.KernelTick
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box

/-- the registers after a tick that reaches the alarm -/
def ticked (regs : Std.ExtDHashMap Register RegisterType) (cy m ip : BitVec 64) :
    Std.ExtDHashMap Register RegisterType :=
  ((regs.insert .mcycle (BitVec.addInt cy 1)).insert .mtime (BitVec.addInt m 1)).insert .mip
    (Sail.BitVec.updateSubrange ip 7 7 1#1)

/-- The model's `tick_clock`, run from a state whose alarm is reached by this tick. -/
theorem tick_alarm (s : St) (m c ip cy : BitVec 64)
    (priv : s.regs.get? .cur_privilege = some .User)
    (inh : s.regs.get? .mcountinhibit = some 0#32) (ccfg : s.regs.get? .mcyclecfg = some 0#64)
    (hcy : s.regs.get? .mcycle = some cy)
    (time : s.regs.get? .mtime = some m) (cmp : s.regs.get? .mtimecmp = some c)
    (pend : s.regs.get? .mip = some ip) (menv : s.regs.get? .menvcfg = some 0#64)
    (meip : ∃ b, s.regs.get? .sig_meip = some b) (seip : ∃ b, s.regs.get? .sig_seip = some b)
    (misa : HasMisa s)
    (due : c.toNat ≤ (m + 1#64).toNat) :
    tick_clock () s = .ok () { s with regs := ticked s.regs cy m ip } := by
  obtain ⟨a, ha⟩ := meip; obtain ⟨b, hb⟩ := seip
  obtain ⟨_, misaIs, misaC, misaM, misaS, misaU, misaX⟩ := misa
  have rings : zopz0zIzJ_u c (m + 1#64) = true := by
    unfold zopz0zIzJ_u
    rw [Proven.toNatInt_eq, Proven.toNatInt_eq]
    exact decide_eq_true (Int.ofNat_le.2 due)
  have bit : bool_to_bit (zopz0zIzJ_u c (m + 1#64)) = 1#1 := by rw [rings]; rfl
  unfold ticked tick_clock should_inc_mcycle clint_dispatch read_mip external_interrupts_pending
  simp only [name_write, sstc]
  by_cases same : Sail.BitVec.updateSubrange ip 7 7 1#1 = ip
  · sail_eval [*, hartSupports]
    rw [same]
  · have differ : ip ≠ Sail.BitVec.updateSubrange ip 7 7 1#1 := fun h => same h.symm
    clear same
    sail_eval [*, hartSupports]

theorem ticked_mip (regs : Std.ExtDHashMap Register RegisterType) (cy m ip : BitVec 64) :
    ∃ ip', (ticked regs cy m ip).get? .mip = some ip' ∧ ip'.getLsbD 7 = true := by
  refine ⟨Sail.BitVec.updateSubrange ip 7 7 1#1, by simp [ticked], ?_⟩
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

/-- after `down` the alarm is set, and from then on the timer stops the program -/
theorem timer_fires [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {s : St} {a : A}
    {B : Nat} {P lo hi pc0 : BitVec 64} {v : Fin 32 → BitVec 64} (m : MStart s a B P lo hi pc0 v)
    (ra : (a.x 1).toNat % 4 = 0) :
    ∃ t, Steps 78 s t ∧ t.regs.get? .mtimecmp = some (a.mtime + a.x 13) ∧
      /- any state the program has got to, time passing or not, that is not waiting -/
      ∀ u, Ran lo.toNat hi.toNat t u → u.regs.get? .hart_state = some (.HART_ACTIVE ()) →
        ∀ ip, u.regs.get? .mip = some ip → ip.getLsbD 7 = true →
        ∃ w, StepTo u w ∧ w.regs.get? .cur_privilege = some .Machine ∧
          (∃ c, w.regs.get? .mcause = some c ∧ c.getLsbD 63 = true) ∧
          ∃ z, Steps 58 w z ∧ z.regs.get? .PC = some (a.x 1) ∧
            z.regs.get? .cur_privilege = some .Machine := by
  obtain ⟨t, down, box, pc, regs, e, _, next⟩ := box_trip_via m ra
  refine ⟨t, down.steps, e.timecmp, fun u r hart ip hip due => ?_⟩
  obtain ⟨mi, hmi, mtie, _⟩ := e.mie
  obtain ⟨ms0, mstat, _⟩ := e.mstatus
  have get : ∀ q ∈ rightsRegs, ∀ x, t.regs.get? q = some x → u.regs.get? q = some x :=
    fun q h x ex => (r.rights.regs q h).trans ex
  have has : ∀ q, (∃ x, t.regs.get? q = some x) → ∃ x, u.regs.get? q = some x := fun q h => by
    obtain ⟨x, ex⟩ := h
    exact Option.ne_none_iff_exists'.1 (r.present q (by rw [ex]; simp))
  have ms : ∃ x, u.regs.get? .mstatus = some x := has _ ⟨_, mstat⟩
  obtain ⟨mu, hmu⟩ := ms
  obtain ⟨pcu, hpcu⟩ := has .PC ⟨_, e.pc⟩
  have al := m.base.align
  have top := m.base.top
  have len := length_box
  obtain ⟨w, step, mach, cause⟩ := timer_step u ip mi mu pcu (BitVec.ofNat 64 (B + 4 * 78)) due
    (bit7 mi mtie) r.user hart (by obtain ⟨v, is, ok⟩ := e.misa; exact ⟨v, get _ (by simp [rightsRegs]) _ is, ok⟩) hmu
    (get _ (by simp [rightsRegs]) _ e.mideleg) hip (get _ (by simp [rightsRegs]) _ hmi)
    (has _ (e.held _ (by simp))) (has _ (e.held _ (by simp)))
    (get _ (by simp [rightsRegs]) _ e.mcountinhibit)
    (get _ (by simp [rightsRegs]) _ e.minstretcfg) (has _ (e.held _ (by simp))) (has _ ⟨_, e.elp⟩)
    (has _ e.mcause) (has _ (e.held _ (by simp))) (has _ (e.held _ (by simp)))
    (has _ (e.held _ (by simp))) hpcu (get _ (by simp [rightsRegs]) _ e.mtvec)
    (fun c => tvec_direct c (by omega) (by omega))
  have one : StepTo u w := ⟨0, false, false, step⟩
  obtain ⟨z, a', _, up, rz, zpc, _, _, _, _, priv, _⟩ :=
    next u w r one (by rw [mach]; simp)
  exact ⟨w, one, mach, cause, z, up.steps, by rw [rz.2, zpc], priv⟩

end Restricted.Kernel
