/- THE STATEMENT of ReadStatement.lean, proved. -/
import Restricted.Par
import Restricted.Run
import Restricted.ReadStatement
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/- The rest of the step: waking from a wait, the handler, the end. None touches memory. -/

section
variable [Scope]

theorem p0_wake (u : Unit) : P0 (shouldWakeForInterrupt u) := by
  unfold shouldWakeForInterrupt
  p0
  all_goals first
    | exact p0_ext_S
    | exact P0_pure _

theorem p0_waiting (n : Nat) (wr : WaitReason) (bits : BitVec 32) (ex : Bool) :
    P0 (run_hart_waiting n wr bits ex) := by
  unfold run_hart_waiting
  p0
  all_goals first
    | exact p0_wake _
    | exact p0_ext_S
    | exact P0_pure _

set_option maxHeartbeats 0 in
theorem p0_handler (sv : Step) : P0 (handler sv) := by
  unfold handler
  p0
  all_goals first
    | exact p0_handle_interrupt _ _
    | exact p0_handle_exception _ _
    | exact p0_exception _ _ _
    | exact p0_next _
    | exact p0_ext_S
    | exact P0_pure _

theorem p0_tail (sv : Step) : P0 (tail sv) := by
  unfold tail tick_pc
  p0
  all_goals exact P0_pure _

/- Runs from one state and from the states that agree with it. -/

def From {α} (x : SailM α) (s : St) : Prop :=
  ∀ t, Agree Scope.lo Scope.hi s t → Alike Scope.lo Scope.hi (x s) (x t)

theorem From.of0 {α} {x : SailM α} (h : P0 x) (s : St) : From x s := fun t ag => h s t ag

theorem From.ofK {α} [Post α] {x : SailM α} {s : St} (h : K s x) (on : Scope.par = true) :
    From x s := fun t ag => h.2 on s t (.rfl' s) ag

theorem From.bind {α β} {x : SailM α} {f : α → SailM β} {s : St} (hx : From x s)
    (hf : ∀ a s1, x s = .ok a s1 → From (f a) s1) : From (x >>= f) s := by
  intro t ag
  have p := hx t ag
  change Alike _ _ (EStateM.bind x f s) (EStateM.bind x f t)
  unfold EStateM.bind
  cases e1 : x s with
  | error er s1 =>
    rw [e1] at p
    cases e2 : x t with
    | error er2 t1 => rw [e2] at p; exact p
    | ok b t1 => rw [e2] at p; exact p.elim
  | ok a s1 =>
    rw [e1] at p
    cases e2 : x t with
    | error er2 t1 => rw [e2] at p; exact p.elim
    | ok b t1 =>
      rw [e2] at p
      obtain ⟨rfl, ag1⟩ := p
      exact hf a s1 e1 t1 ag1

end

/-- One step begun in User mode, with MPRV off and every granting PMP entry inside `[lo, hi)`,
reads nothing outside `[lo, hi)` that can be seen: from two states equal in all registers and on
that window, the step ends alike. Same value or same model error; a trap is a value, with cause,
value and target in the registers. So a fault tells nothing about a byte outside.

`LocalHooks` is the third assumption about the hooks. -/
theorem same_step [QuietHooks] [QuietMemory] (lo hi : Nat) [LocalHooks lo hi] (s t : St)
    (hu : s.regs.get? .cur_privilege = some .User)
    (noMPRV : ∀ m, s.regs.get? .mstatus = some m → _get_Mstatus_MPRV m = 0#1)
    (region : Confined lo hi s) (noSSE : ∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1)
    (ag : Agree lo hi s t) : SameStep lo hi s t := by
  intro n w
  let sc : Scope := ⟨true, lo, hi, true, fun _ => rfl, false, fun h => by cases h⟩
  have hooks : @HooksOk sc :=
    @HooksOk.of sc _ (fun _ => inferInstance) (fun _ => inferInstanceAs (LocalHooks lo hi)) (fun h => by cases h)
  have start : @Start sc s :=
    @Start.mk sc s hu (fun _ => noMPRV) (fun _ _ c a => region.move c a) (fun _ => noSSE) (fun h => by cases h)
  have whole : From (try_step n w) s := by
    rw [try_step_eq]
    refine From.bind (.of0 (P0_readReg _) _) (fun p s0 e => ?_)
    obtain ⟨rfl, hp⟩ := readReg_ok e
    cases start.user.symm.trans hp
    refine From.bind (.ofK (keeps.LeanRV64D.Functions.should_inc_minstret start _) rfl)
      (fun inc s1 e1 => ?_)
    have same := (same_of_K (keeps.LeanRV64D.Functions.should_inc_minstret start _)
      (Same.rfl' _) e1).1
    refine From.bind (.of0 (P0_writeReg _ _) _) (fun _ s2 e2 => ?_)
    rw [writeReg_ok e2]
    have user : User (set s1 .minstret_increment inc) := by
      unfold User
      rw [get_set_ne (by decide)]
      exact (same.regs _ (by simp [fixedRegs])).trans start.user
    have start2 : Start (set s1 .minstret_increment inc) := by
      refine start.move user ?_ ?_ ?_ ?_ ?_
      · rw [get_set_ne (by decide)]; exact same.mstatus
      · rw [get_set_ne (by decide)]; exact same.regs _ (by simp [fixedRegs])
      · rw [get_set_ne (by decide)]; exact same.regs _ (by simp [fixedRegs])
      · rw [get_set_ne (by decide)]; exact same.regs _ (by simp [fixedRegs])
      · rw [get_set_ne (by decide)]; exact same.regs _ (by simp [fixedRegs])
    refine From.bind ?_ (fun sv _ _ =>
      .of0 (P0_bind (p0_handler sv) (fun _ => p0_tail sv)) _)
    unfold first
    refine From.bind (.of0 (P0_readReg _) _) (fun hs s3 e3 => ?_)
    obtain ⟨rfl, _⟩ := readReg_ok e3
    cases hs with
    | HART_WAITING a => exact .of0 (p0_waiting _ _ _ _) _
    | HART_ACTIVE a =>
      exact .ofK (keeps.LeanRV64D.Functions.run_hart_active start2 _) rfl
  exact whole t ag

/-- While the machine stays in User mode: the other state makes the same number of User steps and
still agrees. The step that then traps is covered by `same_step` at the states reached. -/
theorem same_run [QuietHooks] [QuietMemory] {lo hi n : Nat} [LocalHooks lo hi] {s s' : St}
    (run : UserRun n s s') : ∀ t, NoMPRV s → Confined lo hi s →
    (∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1) → Agree lo hi s t →
    ∃ t', UserRun n t t' ∧ Agree lo hi s' t' := by
  induction run with
  | nil u => exact fun t _ _ _ ag => ⟨t, .nil (show User t by unfold User; rw [← ag.regs]; exact u), ag⟩
  | @cons k s s1 s' u one _ ih =>
    intro t noMPRV region noSSE ag
    have keep := step_keeps u one noMPRV region
    obtain ⟨n, w, b, e⟩ := one
    have regs := (user_step_rights n w b _ _ u e).1
    have h := same_step lo hi _ t u noMPRV region noSSE ag n w
    rw [e] at h
    cases et : try_step n w t with
    | error er t1 => rw [et] at h; exact h.elim
    | ok b1 t1 =>
      rw [et] at h
      obtain ⟨rfl, ag1⟩ := h
      obtain ⟨t', run', ag'⟩ := ih t1 keep.1 keep.2
        (fun v hv => noSSE v ((regs _ (by simp [rightsRegs])).symm.trans hv)) ag1
      have ut : User t := by unfold User; rw [← ag.regs]; exact u
      exact ⟨t', .cons ut ⟨n, w, b, et⟩ run', ag'⟩

/-- The hypotheses of `same_step` are met, by two states that differ outside the window. -/
theorem same_step_witness [QuietHooks] [QuietMemory] [LocalHooks 0x80000000 0x80001000] :
    SameStep 0x80000000 0x80001000 (pageState closedCfg 0xFF813183#32)
      (otherState closedCfg 0xFF813183#32) := by
  have r := (page_ready closedCfg 0xFF813183#32).1
  refine same_step _ _ _ _ r.cur_privilege (fun m e => ?_)
    (closed_confined _ r.pmpcfg_n r.pmpaddr_n) (fun v e => ?_) (agree_page _ _)
  all_goals
    first | rw [r.mstatus] at e | rw [r.senvcfg] at e
    cases e
    decide

end Restricted
