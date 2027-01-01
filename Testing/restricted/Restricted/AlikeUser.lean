/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `UserSame` (AlikePlan.lean), proved. A run with any choice of `try_step`'s arguments is the run
with `try_step 0 true`, with idle steps of a waiting hart put in. -/
import Restricted.AlikePlan
import Restricted.KernelPath
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 100000

namespace Restricted

/-- the state after an idle step: only the "count this one" flag is written -/
def idle (s : St) (v : Bool) : St := { s with regs := s.regs.insert .minstret_increment v }

theorem idle_get (s : St) (v : Bool) (r : Register) (h : r ≠ .minstret_increment) :
    (idle s v).regs.get? r = s.regs.get? r := by
  show (s.regs.insert .minstret_increment v).get? r = _
  rw [Std.ExtDHashMap.get?_insert, dif_neg]
  simpa using Ne.symm h

theorem idle_idle (s : St) (v w : Bool) : idle (idle s v) w = idle s w := by
  unfold idle
  congr 1
  refine Std.ExtDHashMap.ext_get? (fun k => ?_)
  simp only [Std.ExtDHashMap.get?_insert]
  split <;> rfl

theorem bind_err {α β : Type} (x : SailM α) (f : α → SailM β) (s s' : St) e
    (h : x s = .error e s') : (x >>= f) s = .error e s' := by
  show EStateM.bind x f s = _
  unfold EStateM.bind
  rw [h]

theorem frozen_and {x y : SailM Bool} (hx : Frozen x) (hy : Frozen y) : Frozen (andM x y) := by
  unfold andM
  refine frozen_bind hx (fun b => ?_)
  cases b
  · exact frozen_pure _
  · exact hy

theorem inc_frozen (p : Privilege) : Frozen (should_inc_minstret p) := by
  unfold should_inc_minstret
  exact frozen_bind (frozen_read .mcountinhibit) (fun _ => frozen_and (frozen_pure _)
    (frozen_bind (frozen_read .minstretcfg) (fun _ => frozen_pure _)))

theorem ext_frozen : Frozen (currentlyEnabled extension.Ext_S) := by
  have z : Frozen (currentlyEnabled extension.Ext_Zicsr) := by
    unfold currentlyEnabled
    exact frozen_pure _
  unfold currentlyEnabled
  exact frozen_and (frozen_pure _)
    (frozen_bind (frozen_read .misa) (fun _ => frozen_and (frozen_pure _) z))

theorem frozen_ite {α} {c : Prop} [Decidable c] {x y : SailM α} (hx : Frozen x) (hy : Frozen y) :
    Frozen (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx
  · rw [if_neg h]; exact hy

theorem wake_frozen : Frozen (shouldWakeForInterrupt ()) := by
  unfold shouldWakeForInterrupt read_mip external_interrupts_pending
  repeat' first
    | exact frozen_pure _
    | exact frozen_read _
    | exact ext_frozen
    | refine frozen_bind ?_ (fun _ => ?_)
    | refine frozen_ite ?_ ?_

/-- whether an instruction counts does not depend on the flag -/
theorem inc_idle (p : Privilege) (s : St) (v i : Bool)
    (h : should_inc_minstret p s = .ok i s) : should_inc_minstret p (idle s v) = .ok i (idle s v) := by
  have a := idle_get s v .mcountinhibit (by decide)
  have b := idle_get s v .minstretcfg (by decide)
  have read : ∀ (u : St) (r : Register), (readReg r : SailM (RegisterType r)) u =
      (match u.regs.get? r with | some x => .ok x u | none => .error .Unreachable u) := fun u r => by
    unfold readReg PreSail.readReg
    cases e : u.regs.get? r <;>
      simp [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, e, throw, throwThe,
        MonadExceptOf.throw, EStateM.throw, pure, EStateM.pure]
  unfold should_inc_minstret andM at h ⊢
  simp only [bind, EStateM.bind, read, a, b, ToBool.toBool, pure, EStateM.pure] at h ⊢
  cases c : s.regs.get? .mcountinhibit with
  | none => simp [c] at h
  | some ci =>
    simp only [c] at h ⊢
    cases e : (_get_Counterin_IR ci == 0#1) with
    | false =>
      simp only [e, EStateM.pure] at h ⊢
      cases h; rfl
    | true =>
      simp only [e, EStateM.bind, read, b] at h ⊢
      cases d : s.regs.get? .minstretcfg with
      | none => simp [d] at h
      | some cf =>
        simp only [d, EStateM.pure] at h ⊢
        cases h; rfl

/-- a waiting hart: the same as with `exit_wait` true, or nothing happens -/
theorem waiting_cases (n : Nat) (w : Bool) (wr : WaitReason) (bits : BitVec 32) (s : St) :
    run_hart_waiting n wr bits w s = run_hart_waiting 0 wr bits true s ∨
      run_hart_waiting n wr bits w s = .ok (.Step_Waiting wr) s := by
  cases w
  case true => exact .inl rfl
  cases e : shouldWakeForInterrupt () s with
  | error er t =>
    refine .inl ?_
    unfold run_hart_waiting
    rw [bind_err _ _ _ _ _ e, bind_err _ _ _ _ _ e]
  | ok b t =>
    have q : t = s := wake_frozen _ _ _ e
    rw [q] at e
    unfold run_hart_waiting
    rw [Kernel.bind_ok _ _ _ _ _ e, Kernel.bind_ok _ _ _ _ _ e]
    cases b
    case true => exact .inl rfl
    simp only [Bool.false_eq_true, ite_false]
    cases wr <;> cases valid_reservation () <;>
      first
        | exact .inl rfl
        | (refine .inr ?_
           simp [get_config_print_instr, pure, EStateM.pure, bind, EStateM.bind])

/-- the step that `try_step 0 true` takes, or an idle step that it does not notice -/
theorem step_cases {s t : St} {n : Nat} {w b : Bool} (h : try_step n w s = .ok b t) :
    try_step 0 true s = .ok b t ∨ ∃ v, t = idle s v ∧ try_step 0 true t = try_step 0 true s := by
  rw [try_step_eq] at h ⊢
  cases hp : s.regs.get? .cur_privilege with
  | none =>
    have e : (readReg .cur_privilege : SailM Privilege) s = .error .Unreachable s := by
      simp [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        hp, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
    rw [bind_err _ _ _ _ _ e] at h
    cases h
  | some p =>
    have rp : ∀ u : St, u.regs.get? .cur_privilege = some p →
        (readReg .cur_privilege : SailM Privilege) u = .ok p u := fun u q => by
      simp [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        q, pure, EStateM.pure]
    rw [Kernel.bind_ok _ _ _ _ _ (rp s hp)] at h ⊢
    cases ei : should_inc_minstret p s with
    | error er u => rw [bind_err _ _ _ _ _ ei] at h; cases h
    | ok i u =>
      have q : u = s := inc_frozen p _ _ _ ei
      rw [q] at ei
      have wr : (writeReg .minstret_increment i : SailM Unit) s = .ok () (idle s i) := rfl
      rw [Kernel.bind_ok _ _ _ _ _ ei, Kernel.bind_ok _ _ _ _ _ wr] at h ⊢
      cases hh : (idle s i).regs.get? .hart_state with
      | none =>
        have e : (readReg .hart_state : SailM HartState) (idle s i) =
            .error .Unreachable (idle s i) := by
          simp [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
            EStateM.get, hh, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
        have f : first n w (idle s i) = .error .Unreachable (idle s i) := by
          unfold first; exact bind_err _ _ _ _ _ e
        rw [bind_err _ _ _ _ _ f] at h
        cases h
      | some hs =>
        have rh : (readReg .hart_state : SailM HartState) (idle s i) = .ok hs (idle s i) := by
          simp [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
            EStateM.get, hh, pure, EStateM.pure]
        cases hs with
        | HART_ACTIVE a =>
          have f : first n w (idle s i) = first 0 true (idle s i) := by
            unfold first
            rw [Kernel.bind_ok _ _ _ _ _ rh, Kernel.bind_ok _ _ _ _ _ rh]
            show run_hart_active n _ = run_hart_active 0 _
            unfold run_hart_active
            rfl
          refine .inl (Eq.trans ?_ h)
          show EStateM.bind _ _ _ = EStateM.bind _ _ _
          unfold EStateM.bind
          rw [f]
        | HART_WAITING a =>
          obtain ⟨reason, bits⟩ := a
          have f : ∀ m x, first m x (idle s i) = run_hart_waiting m reason bits x (idle s i) :=
            fun m x => by unfold first; rw [Kernel.bind_ok _ _ _ _ _ rh]
          rcases waiting_cases n w reason bits (idle s i) with same | stays
          · refine .inl (Eq.trans ?_ h)
            show EStateM.bind _ _ _ = EStateM.bind _ _ _
            unfold EStateM.bind
            rw [f, f, same]
          · refine .inr ⟨i, ?_⟩
            have g : first n w (idle s i) = .ok (.Step_Waiting reason) (idle s i) :=
              (f n w).trans stays
            have a1 : (handler (.Step_Waiting reason)) (idle s i) = .ok () (idle s i) := by
              unfold handler
              simp only
              rw [Kernel.bind_ok _ _ _ _ _ rh]
              rfl
            have a2 : tail (.Step_Waiting reason) (idle s i) = .ok true (idle s i) := by
              unfold tail
              rw [Kernel.bind_ok _ _ _ _ _ rh]
              rfl
            rw [Kernel.bind_ok _ _ _ _ _ g, Kernel.bind_ok _ _ _ _ _ a1, a2] at h
            cases h
            refine ⟨rfl, ?_⟩
            have p2 : (idle s i).regs.get? .cur_privilege = some p :=
              (idle_get s i _ (by decide)).trans hp
            have wr2 : (writeReg .minstret_increment i : SailM Unit) (idle s i) =
                .ok () (idle (idle s i) i) := rfl
            rw [Kernel.bind_ok _ _ _ _ _ (rp _ p2), Kernel.bind_ok _ _ _ _ _ (inc_idle p s i i ei),
              Kernel.bind_ok _ _ _ _ _ wr2, idle_idle]

/-- the run with `try_step 0 true`, until it leaves User mode at `w` -/
inductive Leaves : St → St → Prop
  | now {s w b} : try_step 0 true s = .ok b w → ¬ User w → Leaves s w
  | later {s t w b} : try_step 0 true s = .ok b t → User t → Leaves t w → Leaves s w

theorem UserRun.start {n : Nat} {s t : St} (r : UserRun n s t) : User s := by
  cases r with
  | nil u => exact u
  | cons u _ _ => exact u

/-- every run that leaves User mode, whatever was chosen, leaves where `Leaves` says -/
theorem leaves_of_run {k : Nat} {s u w : St} (run : UserRun k s u) (last : StepTo u w)
    (out : ¬ User w) : Leaves s w := by
  induction run with
  | nil us =>
    obtain ⟨n, x, b, e⟩ := last
    rcases step_cases e with c | ⟨v, rfl, _⟩
    · exact .now c out
    · exact absurd ((idle_get _ v _ (by decide)).trans us) out
  | @cons k s s1 u us one _ ih =>
    have tail := ih last
    obtain ⟨n, x, b, e⟩ := one
    rcases step_cases e with c | ⟨v, e1, same⟩
    · have us1 : User s1 := by
        cases tail with
        | now h _ => exact UserRun.start ‹UserRun k s1 u›
        | later h _ _ => exact UserRun.start ‹UserRun k s1 u›
      exact .later c us1 tail
    · cases tail with
      | now h o => exact .now (same ▸ h) o
      | later h u1 l => exact .later (same ▸ h) u1 l

/-- `Leaves` is a function of what the program can see -/
theorem leaves_same [QuietHooks] [QuietMemory] (lo hi : Nat) [LocalHooks lo hi] {s w : St}
    (l : Leaves s w) : ∀ t w', User s → NoMPRV s → Confined lo hi s →
    (∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1) → Agree lo hi s t →
    Leaves t w' → Agree lo hi w w' := by
  induction l with
  | @now s w b e out =>
    intro t w' us mprv region sse ag l'
    have h := same_step lo hi s t us mprv region sse ag 0 true
    rw [e] at h
    cases l' with
    | @now _ _ b' e' _ => rw [e'] at h; exact h.2
    | @later _ t1 _ b' e' u1 _ =>
      rw [e'] at h
      exact absurd (show User w by unfold User; rw [h.2.regs]; exact u1) out
  | @later s s1 w b e u1 _ ih =>
    intro t w' us mprv region sse ag l'
    have h := same_step lo hi s t us mprv region sse ag 0 true
    rw [e] at h
    have one : StepTo s s1 := ⟨0, true, b, e⟩
    have keep := step_keeps us one mprv region
    have regs := (user_step_rights 0 true b _ _ us e).1
    cases l' with
    | @now _ _ b' e' out' =>
      rw [e'] at h
      exact absurd (show User w' by unfold User; rw [← h.2.regs]; exact u1) out'
    | @later _ t1 _ b' e' _ l1 =>
      rw [e'] at h
      exact ih t1 w' u1 keep.1 keep.2
        (fun v hv => sse v ((regs _ (by simp [rightsRegs])).symm.trans hv)) h.2 l1

/-- THE LEMMA of AlikePlan.lean -/
theorem userSame : UserSame := by
  intro _ _ lo hi _ s t us _ mprv region sse ag k k' u w u' w' run last out run' last' out'
  exact leaves_same lo hi (leaves_of_run run last out) t w' us mprv region sse ag
    (leaves_of_run run' last' out')

end Restricted
