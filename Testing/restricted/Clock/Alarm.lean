/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- What one step does to `mtimecmp` (the alarm): nothing, unless the instruction stores to the
timer's address, and then `mtimecmp` is the stored register. -/
import Clock.Sim
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockSteps
open Restricted
open Proven (xval)

/-- the register that `i` writes to the timer at `u`, if it does -/
def timerReg (u : St) : instruction → Option (Fin 32)
  | .Make_instruction_S (.STORE (imm, .Regidx r2, .Regidx r1, 8)) =>
    if xval u.regs r1.toFin + imm.signExtend 64 = 0x2004000#64 then some r2.toFin else none
  | _ => none

/-- `mtimecmp` of `t` after `i` ran at `u` -/
def Alarm (i : instruction) (u t : St) : Prop :=
  t.regs.get? .mtimecmp = match timerReg u i with
    | none => u.regs.get? .mtimecmp
    | some r => some (xval u.regs r)

/-- from what `Both` says of the two results, and `Ready`: `execute` at the second state -/
theorem ready_alarm {E E' u u' m i} (r : Ready E u m i E') (a : Agree E u u') (sub : E ⊆ loose)
    (h : Mach u m) {t'} (e' : execute i u' = .ok (.Retire_Success ()) t')
    (still : (∀ imm r2 r1, i = .Make_instruction_S (.STORE (imm, reg r2, reg r1, 8)) →
        xval u'.regs r1.toFin + imm.signExtend 64 ≠ 0x2004000#64) →
      t'.regs.get? .mtimecmp = u'.regs.get? .mtimecmp) : Alarm i u' t' := by
  unfold Alarm
  cases hr : timerReg u' i with
  | none =>
    refine still (fun imm r2 r1 ei addr => ?_)
    subst ei
    simp only [timerReg, reg] at hr
    rw [if_pos addr] at hr
    cases hr
  | some r2' =>
    have shape : ∃ imm r2 r1, i = .Make_instruction_S (.STORE (imm, reg r2, reg r1, 8)) ∧
        xval u'.regs r1.toFin + imm.signExtend 64 = 0x2004000#64 ∧ r2' = r2.toFin := by
      unfold timerReg at hr
      split at hr
      · rename_i imm r2 r1
        split at hr
        · rename_i c
          exact ⟨imm, r2, r1, rfl, c, (Option.some.inj hr).symm⟩
        · cases hr
      · cases hr
    obtain ⟨imm, r2, r1, rfl, addr, rfl⟩ := shape
    cases r
    case sd =>
      rename_i x d o2 o1 hx
      rw [a.x sub _ o1, hx] at addr
      have := d.low
      rw [addr] at this
      exact absurd this (by decide)
    case sd_mtimecmp =>
      have pm : PmpFree u 0x2004000#64 8 (.Store .Data) := by assumption
      have old : ∃ v, u.regs.get? .mtimecmp = some v := by assumption
      have now : ∃ v, u.regs.get? .mtime = some v := by assumption
      have menv : u.regs.get? .menvcfg = some 0#64 := by assumption
      have has : ∀ q : Register, q ∉ loose → ∀ v, u.regs.get? q = some v → u'.regs.get? q = some v :=
        fun q hq v e => (a.fixed sub q hq).trans e
      have there : ∀ q : Register, (∃ v, u.regs.get? q = some v) → ∃ v, u'.regs.get? q = some v :=
        fun q ⟨v, e⟩ => by
          have c : u.regs.contains q = true := by
            rw [Std.ExtDHashMap.contains_eq_isSome_get?, e]; rfl
          have c' := a.regs.there q c
          rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c'
          exact Option.isSome_iff_exists.1 c'
      obtain ⟨x, ex, -⟩ := exec_sd_mtimecmp (a.mach sub h) imm r2 r1 addr
        (a.pmpFree sub pm) (there _ old) (there _ now) (has _ (by decide) _ menv)
      have same := e'.symm.trans ex
      injection same with _ same
      subst same
      show ((u'.regs.insert .mtimecmp _).insert .mip _).get? .mtimecmp = _
      rw [get_put _ _ _ _ (by decide)]
      simp

/-- `ready_step`, with what it does to the alarm of the second state -/
theorem alarm_step {E E' s s' m pc w i}
    (ra : ∀ t', execute i (next s' pc) = .ok (.Retire_Success ()) t' →
      ((∀ imm r2 r1, i = .Make_instruction_S (.STORE (imm, reg r2, reg r1, 8)) →
          xval (next s' pc).regs r1.toFin + imm.signExtend 64 ≠ 0x2004000#64) →
        t'.regs.get? .mtimecmp = (next s' pc).regs.get? .mtimecmp) → Alarm i (next s' pc) t')
    (a : Agree E s s') (sub : E ⊆ loose) (sub' : E' ⊆ loose) (h : Mach s m) (code : Code s pc w)
    (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (b : Both E' i (next s pc) (next s' pc)) (minstret : ∃ r, s.regs.get? .minstret = some r) :
    ∃ t t', try_step 0 false s = .ok false t ∧ try_step 0 false s' = .ok false t' ∧
      Agree E' t t' ∧ Alarm i s' t' := by
  obtain ⟨t, t', e, e', after, k, np, still⟩ := b
  obtain ⟨c, hc⟩ := minstret
  have n := Restricted.Kernel.mach_next h pc
  have hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()) := (k _ (by simp)).trans n.hart
  have hm : t.regs.get? .minstret = some c := by
    rw [k _ (by simp)]; unfold Restricted.next; simp [Std.ExtDHashMap.get?_insert, hc]
  have hi : t.regs.get? .minstret_increment = some true := by
    rw [k _ (by simp)]; unfold Restricted.next; simp [Std.ExtDHashMap.get?_insert]
  have np' := np .nextPC (by unfold Restricted.next; simp)
  rw [Std.ExtDHashMap.contains_eq_isSome_get?] at np'
  obtain ⟨v, hn⟩ := Option.isSome_iff_exists.1 np'
  have same : ∀ q, q ∉ loose → t'.regs.get? q = t.regs.get? q := fun q hq => after.fixed sub' q hq
  have st := step_way h code hpc decode plain e hh hn hm hi
  have st' := step_way (a.mach sub h) (a.code sub code) ((a.fixed sub _ (by decide)).trans hpc) decode
    plain e' ((same _ (by decide)).trans hh) ((same _ (by decide)).trans hn)
    ((same _ (by decide)).trans hm) ((same _ (by decide)).trans hi)
  refine ⟨_, _, st, st', ⟨(after.regs.insert _ _).insert _ _, after.mem, after.rest⟩, ?_⟩
  have al := ra t' e' still
  have eq_r : timerReg (Restricted.next s' pc) i = timerReg s' i := by
    unfold timerReg Restricted.next
    split <;> simp (discharger := decide) [Proven.xval_insert_other]
  have eq_x : ∀ q, xval (Restricted.next s' pc).regs q = xval s'.regs q := fun q => by
    unfold Restricted.next
    simp (discharger := decide) [Proven.xval_insert_other]
  have eq_c : (Restricted.next s' pc).regs.get? .mtimecmp = s'.regs.get? .mtimecmp := by
    unfold Restricted.next
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
  unfold Alarm at al ⊢
  rw [eq_r, eq_c] at al
  simp only [eq_x] at al
  show ((t'.regs.insert .PC _).insert .minstret _).get? .mtimecmp = _
  rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]
  exact al

end ClockSteps
