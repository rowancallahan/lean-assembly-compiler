/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: the statement follows sendIPC_corres of proof/refine/Ipc_R.thy
-/
import Proofs.Enqueue
import SEL4.Object.Endpoint

/-! The port's `sendIPC` refines the abstract `send_ipc`, where that is defined here (see Abstract/Ipc.lean). -/

namespace Refine
open SEL4 Abstract

def st_of (a : state) (t : obj_ref) : Option thread_state :=
  match a.kheap t with
  | some (.TCB x) => some x.tcb_state
  | _ => none

theorem st_of_some (a : state) (t : obj_ref) (s : thread_state) (h : st_of a t = some s) :
    ∃ x, a.kheap t = some (.TCB x) ∧ x.tcb_state = s := by
  unfold st_of at h; split at h <;> cases h
  exact ⟨_, by assumption, rfl⟩

/-- States related, and nothing changed that the scheduler looks at: `a0` is the abstract state before. -/
def Same_sched (a0 : state) {α β : Type} (_ : α) (a : state) (_ : β) (c : KernelState) : Prop :=
  state_relation a c ∧ a.scheduler_action = a0.scheduler_action ∧ ∀ t, st_of a t = st_of a0 t

theorem get_tcb_some (t : obj_ref) (a : state) (x : tcb) (a1 : state) (h : get_tcb t a = some (x, a1)) :
    a.kheap t = some (.TCB x) ∧ a = a1 := by
  unfold get_tcb at h; split at h <;> cases h
  exact ⟨by assumption, rfl⟩

theorem get_endpoint_some (p : obj_ref) (a : state) (e : endpoint) (a1 : state) (h : get_endpoint p a = some (e, a1)) :
    a.kheap p = some (.Endpoint e) ∧ a = a1 := by
  unfold get_endpoint at h; split at h <;> cases h
  exact ⟨by assumption, rfl⟩

theorem as_user_corres {α : Type} (a : state) (c : KernelState) (h : state_relation a c) (t : obj_ref) (f : UserMonad α) :
    Sim (as_user t f a) (asUser ⟨t⟩ f c) fun r a' r' c' => r = r' ∧ Same_sched a r a' r' c' := by
  apply Sim.left
  intro x a1 hget
  obtain ⟨hx, rfl⟩ := get_tcb_some _ _ _ _ hget
  obtain ⟨y, hy, hr⟩ := h.tcb t x hx
  intro r a' ha
  cases ha
  rw [asUser, run_step _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy), hr.ctx]
  refine ⟨_, _, run_step _ _ _ _ _ (threadSet_run _ c ⟨t⟩ y hy), rfl, state_relation_setTcb a c h t _ y _ hy ⟨hr.st, hr.prio, hr.dom, rfl, hr.fault⟩ (by simp [hx])
    ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  intro u
  by_cases hut : u = t
  · subst hut; simp [st_of, hx]
  · simp [st_of, hut]

theorem Same_sched.trans {α β γ δ : Type} (a : state) (r : α) (a1 : state) (r' : β) (c1 : KernelState) (q : γ) (a2 : state)
    (q' : δ) (c2 : KernelState) (h1 : Same_sched a r a1 r' c1) (h2 : Same_sched a1 q a2 q' c2) : Same_sched a q a2 q' c2 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun t => (h2.2.2 t).trans (h1.2.2 t)⟩

theorem Same_sched.refl {α β : Type} (a : state) (c : KernelState) (r : α) (r' : β) (h : state_relation a c) :
    Same_sched a r a r' c := ⟨h, rfl, fun _ => rfl⟩

theorem do_ipc_transfer_corres (a : state) (c : KernelState) (h : state_relation a c) (s : obj_ref) (b : Word) (r : obj_ref) :
    Sim (do_ipc_transfer s b r a) (doIPCTransfer ⟨s⟩ b ⟨r⟩ c) (Same_sched a) := by
  have step : ∀ {α : Type} (a1 : state) (c1 : KernelState) (t : obj_ref) (f : UserMonad α), state_relation a1 c1 →
      Sim (as_user t f a1) (asUser ⟨t⟩ f c1) fun r a' r' c' => r = r' ∧ Same_sched a1 r a' r' c' :=
    fun a1 c1 t f h1 => as_user_corres a1 c1 h1 t f
  apply Sim.left
  intro fault a1 hf
  obtain ⟨x, hx, rfl, rfl⟩ := thread_get_some _ _ _ _ _ hf
  obtain ⟨y, hy, hr⟩ := h.tcb s x hx
  rw [doIPCTransfer]
  apply Sim.right _ _ _ _ _ _ _ (threadGet_run _ c ⟨s⟩ y hy)
  rw [hr.fault]
  cases x.tcb_fault with
  | some _ => exact Sim.fail _ _ _
  | none =>
    dsimp only
    -- get_message_info
    refine Sim.bind _ _ _ _ _ _ (fun r a1 r' c1 => r = r' ∧ Same_sched a r a1 r' c1) _ ?_ ?_
    · refine Sim.bind _ _ _ _ _ _ _ _ (step a c s _ h) ?_
      rintro w a1 w' c1 ⟨rfl, h1⟩
      exact Sim.pure _ _ _ _ _ ⟨rfl, h1⟩
    rintro mi a1 _ c1 ⟨rfl, h1⟩
    -- copy_mrs
    refine Sim.bind _ _ _ _ _ _ (fun r a2 r' c2 => r = r' ∧ Same_sched a r a2 r' c2) _ ?_ ?_
    · refine Sim.bind _ _ _ _ _ _ (Same_sched a) _ ?_ ?_
      · generalize msgRegisters.take mi.msgLength.toNat = l
        replace h1 : Same_sched a () a1 () c1 := h1
        clear hf hx hy hr step
        induction l generalizing a1 c1 with
        | nil => exact Sim.pure _ _ _ _ _ h1
        | cons i l ih =>
          refine Sim.bind _ _ _ _ _ _ (Same_sched a) _ ?_ (fun _ a2 _ c2 h2 => ih a2 c2 h2)
          refine Sim.bind _ _ _ _ _ _ _ _ (as_user_corres a1 c1 h1.1 s _) ?_
          rintro w a2 _ c2 ⟨rfl, h2⟩
          intro _ _ hw
          obtain ⟨r', c', h3, _, h4⟩ := as_user_corres a2 c2 h2.1 r _ _ _ hw
          exact ⟨r', c', h3, (h1.trans _ _ _ _ _ _ _ _ _ h2).trans _ _ _ _ _ _ _ _ _ h4⟩
      · intro _ a2 _ c2 h2
        exact Sim.pure _ _ _ _ _ ⟨rfl, h2⟩
    rintro n a2 _ c2 ⟨rfl, h2⟩
    -- set_message_info, badge
    refine Sim.bind _ _ _ _ _ _ _ _ (step a2 c2 r _ h2.1) ?_
    rintro _ a3 _ c3 ⟨_, h3⟩
    intro _ _ hw
    obtain ⟨r', c', h5, _, h6⟩ := step a3 c3 r _ h3.1 _ _ hw
    exact ⟨r', c', h5, ((h2.trans _ _ _ _ _ _ _ _ _ h3).trans _ _ _ _ _ _ _ _ _ h6)⟩

/-- The thread that is to run next can run (l4v: `weak_sch_act_wf`). -/
def act_ok (a : state) : Prop := ∀ t, a.scheduler_action = .switch_thread t → ∃ x, a.kheap t = some (.TCB x) ∧ runnable x.tcb_state = true

theorem runnable_map (x : thread_state) : isRunnableState (state_map x) = runnable x := by cases x <;> rfl

theorem set_thread_state_corres (a : state) (c : KernelState) (h : state_relation a c) (t : obj_ref) (x : thread_state) :
    Sim (set_thread_state t x a) (setThreadState (state_map x) ⟨t⟩ c) fun _ a' _ c' => state_relation a' c' ∧
      (∃ z, a'.kheap t = some (.TCB z) ∧ z.tcb_state = x) ∧ (∀ u, u ≠ t → a'.kheap u = a.kheap u) ∧
      ∀ u, a'.scheduler_action = .switch_thread u → a.scheduler_action = .switch_thread u := by
  apply Sim.left
  intro z a1 hget
  obtain ⟨hz, rfl⟩ := get_tcb_some _ _ _ _ hget
  obtain ⟨y, hy, hr⟩ := h.tcb t z hz
  let a1 : state := { a with kheap := fun q => if q = t then some (.TCB { z with tcb_state := x }) else a.kheap q }
  let y1 : TCB := { y with tcbState := state_map x }
  let c1 := setTcb c t y1
  have h1 : state_relation a1 c1 := state_relation_setTcb a c h t _ y y1 hy ⟨rfl, hr.prio, hr.dom, hr.ctx, hr.fault⟩
    (by simp [hz]) ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hy1 : tcbOf c1 t = some y1 := by rw [tcbOf_setTcb _ _ _ _ hy]; simp
  have hz1 : a1.kheap t = some (.TCB { z with tcb_state := x }) := by simp [a1]
  apply Sim.right _ _ _ _ _ _ _ (threadSet_run _ c ⟨t⟩ y hy)
  apply Sim.right _ _ _ _ _ _ _ (show isRunnable ⟨t⟩ c1 = .ok (isRunnableState y1.tcbState, c1) by
    rw [isRunnable, getThreadState, run_step _ _ _ _ _ (threadGet_run _ c1 ⟨t⟩ y1 hy1)]; rfl)
  apply Sim.right _ _ _ _ _ _ _ (show getCurThread c1 = .ok (c1.ksCurThread, c1) from rfl)
  apply Sim.right _ _ _ _ _ _ _ (show getSchedulerAction c1 = .ok (c1.ksSchedulerAction, c1) from rfl)
  have hrun : isRunnableState y1.tcbState = runnable x := runnable_map x
  have hcond : (!isRunnableState y1.tcbState && c1.ksCurThread == ⟨t⟩ && c1.ksSchedulerAction == .ResumeCurrentThread) = true ↔
      (t = a.cur_thread ∧ a.scheduler_action = .resume_cur_thread ∧ ¬ runnable x = true) := by
    rw [hrun, h1.cur, h1.act]
    show (!runnable x && (⟨a.cur_thread⟩ : PPtr .TCB) == ⟨t⟩ && act_map a.scheduler_action == .ResumeCurrentThread) = true ↔ _
    have : act_map a.scheduler_action = .ResumeCurrentThread ↔ a.scheduler_action = .resume_cur_thread := by
      cases a.scheduler_action <;> simp [act_map]
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, PPtr.mk.injEq, this, Bool.not_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2.symm, h3, h1⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h3, h1.symm⟩, h2⟩
  have hrest : (∃ z, a1.kheap t = some (.TCB z) ∧ z.tcb_state = x) ∧ (∀ u, u ≠ t → a1.kheap u = a.kheap u) :=
    ⟨⟨_, hz1, rfl⟩, fun u hu => by simp [a1, hu]⟩
  show Sim (set_thread_state_act t a1) _ _
  intro r a' ha
  have ha : (if t = a.cur_thread ∧ a.scheduler_action = .resume_cur_thread ∧ ¬ runnable x = true then
      set_scheduler_action .choose_new_thread else pure ()) a1 = some (r, a') := by
    simpa [set_thread_state_act, get_thread_state, thread_get, get_tcb, hz1, Abstract.gets, bind, StateT.bind, pure, StateT.pure] using ha
  by_cases hc : t = a.cur_thread ∧ a.scheduler_action = .resume_cur_thread ∧ ¬ runnable x = true
  · rw [ite_eq_left hc] at ha
    cases ha
    rw [ite_eq_left (hcond.mpr hc)]
    exact ⟨(), { c1 with ksSchedulerAction := .ChooseNewThread }, rfl, ⟨h1.tcb, h1.ep, h1.cur, h1.dom, rfl, h1.queues⟩,
      hrest.1, hrest.2, fun u hu => by cases hu⟩
  · rw [ite_eq_right hc] at ha
    cases ha
    rw [ite_eq_right (fun h => hc (hcond.mp h))]
    exact ⟨(), c1, rfl, h1, hrest.1, hrest.2, fun u hu => hu⟩

theorem set_endpoint_corres (a : state) (c : KernelState) (h : state_relation a c) (p : obj_ref) (e : endpoint) :
    Sim (set_endpoint p e a) (setEndpoint ⟨p⟩ (ep_map e) c) (Same_sched a) := by
  apply Sim.left
  intro e0 a1 hget
  obtain ⟨he, rfl⟩ := get_endpoint_some _ _ _ _ hget
  have hc := h.ep p e0 he
  obtain ⟨h1, h2⟩ := lookupEndpoint_some _ _ _ hc
  intro r a' ha
  cases ha
  have ht : ∀ u, tcbOf { c with ksPSpace := c.ksPSpace.insert p (.KOEndpoint (ep_map e)) } u = tcbOf c u := by
    intro u
    simp only [tcbOf, lookupTCB_insert]
    split
    · rename_i hu; rw [hu]; unfold lookupTCB; rw [h1]
    · rfl
  refine ⟨(), { c with ksPSpace := c.ksPSpace.insert p (.KOEndpoint (ep_map e)) }, ?_, ⟨?_, ?_, h.cur, h.dom, h.act, ?_⟩, rfl, ?_⟩
  · simp [setEndpoint, setObject, updateObject, show lookupEndpoint p c.ksPSpace = some _ from hc]
  · intro t x hx
    rw [ht]
    by_cases hp : t = p
    · simp [hp] at hx
    · simp only [hp, ite_false] at hx; exact h.tcb t x hx
  · intro q e' hq
    simp only [epOf, lookupEndpoint_insert, h2, ite_true]
    by_cases hp : q = p
    · simp only [hp, ite_true] at hq ⊢; cases hq; rfl
    · simp only [hp, ite_false] at hq ⊢; exact h.ep q e' hq
  · rw [show tcbOf _ = tcbOf c from funext ht]; exact h.queues
  · intro t
    by_cases hp : t = p
    · subst hp; simp [st_of, he]
    · simp [st_of, hp]

theorem possible_switch_to_corres (a : state) (c : KernelState) (h : state_relation a c) (ha : act_ok a) (t : obj_ref)
    (ht : ∃ x, a.kheap t = some (.TCB x) ∧ runnable x.tcb_state = true) :
    Sim (possible_switch_to t a) (possibleSwitchTo ⟨t⟩ c) fun _ a' _ c' => state_relation a' c' := by
  obtain ⟨x, hx, hrun⟩ := ht
  obtain ⟨y, hy, hr⟩ := h.tcb t x hx
  have enq : ∀ (a1 : state) (c1 : KernelState), state_relation a1 c1 → ∀ u z, a1.kheap u = some (.TCB z) → runnable z.tcb_state = true →
      Sim (tcb_sched_action tcb_sched_enqueue u a1) (tcbSchedEnqueue ⟨u⟩ c1) fun _ a' _ c' =>
        state_relation a' c' ∧ a'.kheap = a1.kheap ∧ a'.scheduler_action = a1.scheduler_action := by
    intro a1 c1 h1 u z hz hzr
    obtain ⟨w, hw, hwr⟩ := h1.tcb u z hz
    exact tcbSchedEnqueue_corres a1 c1 h1 u w hw (by rw [hwr.st, runnable_map]; exact hzr)
  have hact : act_map a.scheduler_action = .ResumeCurrentThread ↔ a.scheduler_action = .resume_cur_thread := by
    cases a.scheduler_action <;> simp [act_map]
  apply Sim.left; intro cd a1 hcd; cases hcd
  apply Sim.left; intro td a1 htd
  obtain ⟨x', hx', rfl, rfl⟩ := thread_get_some _ _ _ _ _ htd
  rw [hx] at hx'; cases hx'
  apply Sim.left; intro act a1 hac; cases hac
  apply Sim.right _ _ _ _ _ _ _ (show curDomain c = .ok (c.ksCurDomain, c) from rfl)
  apply Sim.right _ _ _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy)
  apply Sim.right _ _ _ _ _ _ _ (show getSchedulerAction c = .ok (c.ksSchedulerAction, c) from rfl)
  rw [hr.dom, h.dom, h.act]
  dsimp only
  by_cases hd : x.tcb_domain ≠ a.cur_domain
  · rw [ite_eq_left hd, ite_eq_left hd]
    intro r a' ha'
    obtain ⟨r', c', h1, h2, _⟩ := enq a c h t x hx hrun r a' ha'
    exact ⟨r', c', h1, h2⟩
  rw [ite_eq_right hd, ite_eq_right hd]
  by_cases hs : a.scheduler_action ≠ .resume_cur_thread
  · rw [ite_eq_left hs, ite_eq_left (fun h => hs (hact.mp h))]
    refine Sim.bind _ _ _ _ _ _ (fun _ a' _ c' => state_relation a' c' ∧ a'.kheap = a.kheap) _ ?_ ?_
    · -- reschedule_required
      apply Sim.left; intro act a1 hac; cases hac
      apply Sim.right _ _ _ _ _ _ _ (show getSchedulerAction c = .ok (c.ksSchedulerAction, c) from rfl)
      rw [h.act]
      dsimp only
      have last : ∀ (a1 : state) (c1 : KernelState), state_relation a1 c1 → a1.kheap = a.kheap →
          Sim (set_scheduler_action .choose_new_thread a1) (setSchedulerAction .ChooseNewThread c1)
            fun _ a' _ c' => state_relation a' c' ∧ a'.kheap = a.kheap := by
        intro a1 c1 h1 h2 r a' ha'
        cases ha'
        exact ⟨(), { c1 with ksSchedulerAction := .ChooseNewThread }, rfl, ⟨h1.tcb, h1.ep, h1.cur, h1.dom, rfl, h1.queues⟩, h2⟩
      cases hsa : a.scheduler_action with
      | switch_thread u =>
        obtain ⟨z, hz, hzr⟩ := ha u hsa
        exact Sim.bind _ _ _ _ _ _ _ _ (enq a c h u z hz hzr) fun _ a1 _ c1 h1 => last a1 c1 h1.1 h1.2.1
      | _ => exact last a c h rfl
    · rintro _ a1 _ c1 ⟨h1, h2⟩ r a' ha'
      obtain ⟨r', c', h3, h4, _⟩ := enq a1 c1 h1 t x (h2 ▸ hx) hrun r a' ha'
      exact ⟨r', c', h3, h4⟩
  · rw [ite_eq_right hs, ite_eq_right (fun hn => hs (fun h => hn (hact.mpr h)))]
    intro r a' ha'
    cases ha'
    exact ⟨(), { c with ksSchedulerAction := .SwitchToThread ⟨t⟩ }, rfl, h.tcb, h.ep, h.cur, h.dom, rfl, h.queues⟩

theorem send_ipc_corres (a : state) (c : KernelState) (h : state_relation a c) (ha : act_ok a) (block : Bool) (call : Bool)
    (badge : Word) (g : Bool) (gr : Bool) (t : obj_ref) (p : obj_ref) :
    Sim (send_ipc block call badge g gr t p a) (sendIPC block call badge g gr ⟨t⟩ ⟨p⟩ c) fun _ a' _ c' => state_relation a' c' := by
  have block_on : ∀ (q : List obj_ref), Sim
      ((do set_thread_state t (.BlockedOnSend p badge g gr call); set_endpoint p (.SendEP (q ++ [t])) : s_monad Unit) a)
      ((do setThreadState (.BlockedOnSend ⟨p⟩ badge g gr call) ⟨t⟩
           setEndpoint ⟨p⟩ (.SendEP (q.map (⟨·⟩) ++ [⟨t⟩])) : Kernel Unit) c) fun _ a' _ c' => state_relation a' c' := by
    intro q
    refine Sim.bind _ _ _ _ _ _ _ _ (set_thread_state_corres a c h t (.BlockedOnSend p badge g gr call)) ?_
    rintro _ a1 _ c1 ⟨h1, _⟩ r a' ha'
    obtain ⟨r', c', h2, h3⟩ := set_endpoint_corres a1 c1 h1 p (.SendEP (q ++ [t])) r a' ha'
    refine ⟨r', c', ?_, h3.1⟩
    simpa [ep_map] using h2
  apply Sim.left
  intro e a1 hget
  obtain ⟨he, rfl⟩ := get_endpoint_some _ _ _ _ hget
  apply Sim.right _ _ _ _ (ep_map e) c _ (by
    rw [getEndpoint, getObject_run, show loadObject .Endpoint p c.ksPSpace = some (ep_map e) from h.ep p e he])
  cases e with
  | IdleEP =>
    cases block with
    | true => exact block_on []
    | false => exact Sim.pure _ _ _ _ _ h
  | SendEP q =>
    cases block with
    | true => exact block_on q
    | false => exact Sim.pure _ _ _ _ _ h
  | RecvEP q =>
    cases q with
    | nil => exact Sim.fail _ _ _
    | cons dest q =>
      refine Sim.bind _ _ _ _ _ _ (Same_sched a) _ (by cases q <;> exact set_endpoint_corres a c h p _) ?_
      rintro _ a1 _ c1 h1
      -- the receiver's state
      apply Sim.left
      intro st a2 hst
      obtain ⟨x, hx, rfl, rfl⟩ := thread_get_some _ _ _ _ _ hst
      obtain ⟨y, hy, hr⟩ := h1.1.tcb dest x hx
      apply Sim.right _ _ _ _ _ _ _ (threadGet_run _ c1 ⟨dest⟩ y hy)
      rw [hr.st]
      cases x.tcb_state with
      | BlockedOnReceive ep' g' =>
        refine Sim.bind _ _ _ _ _ _ _ _ (do_ipc_transfer_corres a1 c1 h1.1 t badge dest) ?_
        rintro _ a2 _ c2 h2
        have h2 := h1.trans _ _ _ _ _ _ _ _ _ h2
        refine Sim.bind _ _ _ _ _ _ _ _ (set_thread_state_corres a2 c2 h2.1 dest .Running) ?_
        rintro _ a3 _ c3 ⟨h3, ⟨z, hz, hzs⟩, hother, hact⟩
        have hrz : runnable z.tcb_state = true := by rw [hzs]; rfl
        have hok : act_ok a3 := by
          intro u hu
          by_cases hud : u = dest
          · subst hud; exact ⟨z, hz, hrz⟩
          · obtain ⟨w, hw, hwr⟩ := ha u (h2.2.1 ▸ hact u hu)
            obtain ⟨w', hw', hws⟩ := st_of_some a2 u w.tcb_state (by rw [h2.2.2]; simp [st_of, hw])
            exact ⟨w', by rw [hother u hud]; exact hw', by rw [hws]; exact hwr⟩
        refine Sim.bind _ _ _ _ _ _ _ _ (possible_switch_to_corres a3 c3 h3 hok dest ⟨z, hz, hrz⟩) ?_
        rintro _ a4 _ c4 h4
        cases call with
        | true => intro _ _ hr; cases hr
        | false => exact Sim.pure _ _ _ _ _ h4
      | _ => exact Sim.fail _ _ _

end Refine
