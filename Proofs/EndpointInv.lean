/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: in l4v this is the part of sym_refs and valid_ep about endpoints (proof/invariant-abstract), kept by send_ipc and receive_ipc (Ipc_AI.thy)
-/
import Proofs.Wp

/-! A thread waits on an endpoint iff it is in that endpoint's queue, on the right side; queues are not empty and have no
thread twice. Sending and receiving keep this. -/

namespace SEL4

/-- The endpoint a thread waits on; `true`: to send. -/
def waitsOn : ThreadState → Option (PPtr .Endpoint × Bool)
  | .BlockedOnSend p .. => some (p, true)
  | .BlockedOnReceive p _ => some (p, false)
  | _ => none

/-- An endpoint with a queue of senders (`true`) or receivers. -/
def Endpoint.mk (d : Bool) (q : List (PPtr .TCB)) : Endpoint := if d then .SendEP q else .RecvEP q
def Endpoint.queue (e : Endpoint) (d : Bool) : List (PPtr .TCB) :=
  match e, d with
  | .SendEP q, true => q
  | .RecvEP q, false => q
  | _, _ => []

def queue_ok : Endpoint → Prop
  | .IdleEP => True
  | .SendEP q | .RecvEP q => q ≠ [] ∧ q.Nodup

structure EndpointInv (st : PPtr .TCB → Option ThreadState) (ep : PPtr .Endpoint → Option Endpoint) : Prop where
  waits : ∀ t p d, (st t).bind waitsOn = some (p, d) ↔ ∃ e, ep p = some e ∧ t ∈ e.queue d
  ok : ∀ p e, ep p = some e → queue_ok e

/-! The three steps, on functions -/

def upd {α β : Type} [DecidableEq α] (f : α → Option β) (a : α) (b : β) : α → Option β := fun x => if x = a then some b else f x

theorem inv_other (st : PPtr .TCB → Option ThreadState) (ep : PPtr .Endpoint → Option Endpoint) (h : EndpointInv st ep)
    (t : PPtr .TCB) (x : ThreadState) (h0 : (st t).bind waitsOn = none) (hx : waitsOn x = none) :
    EndpointInv (upd st t x) ep := by
  refine ⟨fun u p d => ?_, h.ok⟩
  rw [← h.waits, upd]
  split
  · rename_i hu; rw [hu, h0]; simp [hx]
  · rfl

theorem inv_enqueue (st : PPtr .TCB → Option ThreadState) (ep : PPtr .Endpoint → Option Endpoint) (h : EndpointInv st ep)
    (t : PPtr .TCB) (x : ThreadState) (p : PPtr .Endpoint) (d : Bool) (e : Endpoint) (h0 : (st t).bind waitsOn = none)
    (hx : waitsOn x = some (p, d)) (he : ep p = some e) (hd : e.queue (!d) = []) :
    EndpointInv (upd st t x) (upd ep p (Endpoint.mk d (e.queue d ++ [t]))) := by
  have hn : ∀ p' e' d', ep p' = some e' → t ∉ e'.queue d' := fun p' e' d' he' ht => by
    have := (h.waits t p' d').mpr ⟨e', he', ht⟩
    simp [h0] at this
  have hmk : ∀ l d', (Endpoint.mk d l).queue d' = if d' = d then l else [] := by
    intro l d'; cases d <;> cases d' <;> rfl
  constructor
  · intro u p' d'
    have hw := h.waits u p' d'
    have hq : e.queue d' = if d' = d then e.queue d else [] := by
      split
      · rename_i hd'; rw [hd']
      · rename_i hd'; rw [← hd]; congr 1; cases d <;> cases d' <;> simp_all
    by_cases hp : p' = p
    · subst hp
      simp only [upd, ite_true, Option.some.injEq, exists_eq_left', hmk]
      by_cases hu : u = t
      · subst hu; by_cases hd' : d' = d <;> simp [hx, hd'] <;> exact fun h => hd' h.symm
      · simp only [hu, ite_false, hw, he, Option.some.injEq, exists_eq_left', hq]
        by_cases hd' : d' = d <;> simp [hd', hu]
    · simp only [upd, hp, ite_false]
      by_cases hu : u = t
      · subst hu
        simp only [ite_true, Option.bind_some, hx, Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun hc => absurd hc.1.symm hp, fun ⟨e', he', ht⟩ => absurd ht (hn _ _ _ he')⟩
      · simp only [hu, ite_false, hw]
  · intro p' e'
    simp only [upd]
    split
    · rintro ⟨⟩
      have hnd : (e.queue d).Nodup := by have := h.ok p e he; cases e <;> cases d <;> simp_all [Endpoint.queue, queue_ok]
      have : (e.queue d ++ [t]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, by simp, fun a ha b hb hab => hn p e d he (by simp at hb; rw [← hb, ← hab]; exact ha)⟩
      cases d <;> exact ⟨by simp, this⟩
    · exact h.ok p' e'

theorem inv_dequeue (st : PPtr .TCB → Option ThreadState) (ep : PPtr .Endpoint → Option Endpoint) (h : EndpointInv st ep)
    (t : PPtr .TCB) (q : List (PPtr .TCB)) (x : ThreadState) (p : PPtr .Endpoint) (d : Bool) (hx : waitsOn x = none)
    (he : ep p = some (Endpoint.mk d (t :: q))) :
    EndpointInv (upd st t x) (upd ep p (if q = [] then .IdleEP else Endpoint.mk d q)) := by
  have hmk : ∀ l d', (Endpoint.mk d l).queue d' = if d' = d then l else [] := by
    intro l d'; cases d <;> cases d' <;> rfl
  have hq : ∀ d', (if q = [] then Endpoint.IdleEP else Endpoint.mk d q).queue d' = if d' = d then q else [] := by
    intro d'; split
    · rename_i h; subst h; cases d' <;> simp [Endpoint.queue]
    · exact hmk q d'
  have hok : (t :: q).Nodup := by have := h.ok p _ he; cases d <;> exact this.2
  rw [List.nodup_cons] at hok
  constructor
  · intro u p' d'
    have hw := h.waits u p' d'
    have ht := (h.waits t p d).mpr ⟨_, he, by simp [hmk]⟩
    by_cases hp : p' = p
    · subst hp
      simp only [upd, ite_true, Option.some.injEq, exists_eq_left', hq]
      by_cases hu : u = t
      · subst hu; by_cases hd' : d' = d <;> simp [hx, hd', hok.1]
      · simp only [hu, ite_false, hw, he, Option.some.injEq, exists_eq_left', hmk]
        by_cases hd' : d' = d <;> simp [hd', hu]
    · simp only [upd, hp, ite_false]
      by_cases hu : u = t
      · subst hu
        rw [← hw, ht]
        simp [hx, Ne.symm hp]
      · simp only [hu, ite_false, hw]
  · intro p' e'
    simp only [upd]
    split
    · rintro ⟨⟩
      split
      · trivial
      · cases d <;> exact ⟨by assumption, hok.2⟩
    · exact h.ok p' e'

/-! What the port's functions leave alone -/

/-- `frame`, with the frames of the functions below. -/
macro "frames" : tactic => `(tactic| repeat' first
  | with_reducible exact frame_kassert _ _
  | with_reducible exact frame_threadGet _ _
  | with_reducible exact frame_asUser _ _
  | with_reducible assumption
  | with_reducible exact Frame.pure _
  | with_reducible exact Frame.fail _
  | with_reducible exact Frame.gets _
  | with_reducible exact Frame.getObject _
  | with_reducible exact Frame.setCTE _ _
  | with_reducible exact Frame.setNotification _ _
  | with_reducible exact Frame.modify _ (fun _ => rfl)
  | with_reducible exact Frame.threadSet _ _ (fun _ => rfl)
  | with_reducible apply Frame.bind
  | intro _
  | split)

theorem frame_isRunnable (t : PPtr .TCB) : Frame (isRunnable t) := by unfold isRunnable getThreadState; frames
theorem frame_tcbQueuePrepend (q : TcbQueue) (t : PPtr .TCB) : Frame (tcbQueuePrepend q t) := by
  unfold tcbQueuePrepend fromJust; frames
theorem frame_tcbSchedEnqueue (t : PPtr .TCB) : Frame (tcbSchedEnqueue t) := by
  have h1 := frame_isRunnable t
  have h2 := fun q => frame_tcbQueuePrepend q t
  unfold tcbSchedEnqueue tcbSchedInsert addToBitmap modifyReadyQueuesL1Bitmap modifyReadyQueuesL2Bitmap getReadyQueuesL1Bitmap
    getReadyQueuesL2Bitmap getQueue setQueue
  frames
  all_goals exact h2 _
theorem frame_possibleSwitchTo (t : PPtr .TCB) : Frame (possibleSwitchTo t) := by
  have h := frame_tcbSchedEnqueue
  unfold possibleSwitchTo rescheduleRequired curDomain getSchedulerAction setSchedulerAction
  frames
  all_goals exact h _
theorem frame_doIPCTransfer (s : PPtr .TCB) (b : Word) (r : PPtr .TCB) : Frame (doIPCTransfer s b r) := by
  unfold doIPCTransfer doNormalTransfer doFaultTransfer makeFaultMessage getMessageInfo setMessageInfo copyMRs setMRs
  frames
  all_goals apply Frame.forM; frames
theorem frame_cteInsert (c : Capability) (a : PPtr .CTE) (b : PPtr .CTE) : Frame (cteInsert c a b) := by
  unfold cteInsert updateCap updateMDB getCTE; frames
theorem frame_completeSignal (n : PPtr .Notification) (t : PPtr .TCB) : Frame (completeSignal n t) := by
  unfold completeSignal getNotification; frames

theorem setThreadState_wp (x : ThreadState) (t : PPtr .TCB) (P : Unit → KernelState → Prop) (s : KernelState)
    (h : ∀ s', stateOf s' = upd (stateOf s) t x → epOf s' = epOf s → P () s') : wp (setThreadState x t) P s := by
  have hf : Frame (do
      let runnable ← isRunnable t
      let curThread ← getCurThread
      let action ← getSchedulerAction
      if !runnable && curThread == t && action == .ResumeCurrentThread then setSchedulerAction .ChooseNewThread) := by
    have h1 := frame_isRunnable t
    unfold getCurThread getSchedulerAction setSchedulerAction
    frames
  apply wp_bind
  apply threadSet_wp
  intro s1 tcb _ h1 h2
  exact wp_frame _ hf _ _ fun a s' h3 h4 => h _ (h3.trans h1) (h4.trans h2)

theorem setupCallerCap_wp (a : PPtr .TCB) (b : PPtr .TCB) (g : Bool) (P : Unit → KernelState → Prop) (s : KernelState)
    (h : ∀ s', stateOf s' = upd (stateOf s) a .BlockedOnReply → epOf s' = epOf s → P () s') :
    wp (setupCallerCap a b g) P s := by
  apply wp_bind
  apply setThreadState_wp
  intro s1 h1 h2
  refine wp_frame _ ?_ _ _ fun _ s' h3 h4 => h _ (h3.trans h1) (h4.trans h2)
  have h := frame_cteInsert
  unfold getCTE getSlotCap getCTE
  frames
  all_goals exact h _ _ _

/-! The port's send and receive -/

def Inv (s : KernelState) : Prop := EndpointInv (stateOf s) (epOf s)

theorem getEndpoint_wp (p : PPtr .Endpoint) (P : Endpoint → KernelState → Prop) (s : KernelState)
    (h : ∀ e, epOf s p = some e → P e s) : wp (getEndpoint p) P s := getObject_wp _ _ _ h

theorem recvQueue_eq (q : List (PPtr .TCB)) : recvQueue q = if q = [] then .IdleEP else Endpoint.mk false q := by cases q <;> rfl
theorem sendQueue_eq (q : List (PPtr .TCB)) : sendQueue q = if q = [] then .IdleEP else Endpoint.mk true q := by cases q <;> rfl

/-- A thread that does not wait still does not, after another change to a state that does not wait. -/
theorem upd_none (st : PPtr .TCB → Option ThreadState) (a : PPtr .TCB) (x : ThreadState) (t : PPtr .TCB)
    (h : (st t).bind waitsOn = none) (hx : waitsOn x = none) : (upd st a x t).bind waitsOn = none := by
  unfold upd; split
  · exact hx
  · exact h

/-- `sendIPC` by a thread that does not wait on an endpoint (it runs) keeps the invariant. -/
theorem sendIPC_inv (blocking : Bool) (call : Bool) (badge : Word) (g : Bool) (gr : Bool) (t : PPtr .TCB) (p : PPtr .Endpoint)
    (s : KernelState) (hi : Inv s) (ht : (stateOf s t).bind waitsOn = none) :
    wp (sendIPC blocking call badge g gr t p) (fun _ s' => Inv s') s := by
  unfold sendIPC
  apply wp_bind
  apply getEndpoint_wp
  intro e he
  cases e with
  | IdleEP =>
    dsimp only
    split
    · apply wp_bind
      apply setThreadState_wp
      intro s1 h1 h2
      apply setEndpoint_wp
      intro s2 h3 h4
      rw [Inv, h3, h4, h1, h2]
      exact inv_enqueue _ _ hi t _ p true _ ht rfl he rfl
    · exact wp_pure _ _ _ hi
  | SendEP q =>
    dsimp only
    split
    · apply wp_bind
      apply setThreadState_wp
      intro s1 h1 h2
      apply setEndpoint_wp
      intro s2 h3 h4
      rw [Inv, h3, h4, h1, h2]
      exact inv_enqueue _ _ hi t _ p true _ ht rfl he rfl
    · exact wp_pure _ _ _ hi
  | RecvEP q =>
    cases q with
    | nil => exact wp_fail _ _ _
    | cons dest q =>
      apply wp_bind
      apply setEndpoint_wp
      intro s1 h1 h2
      apply wp_bind
      apply getThreadState_wp
      intro x _
      split
      case h_2 => exact wp_fail _ _ _
      apply wp_bind
      refine wp_frame _ (frame_doIPCTransfer _ _ _) _ _ fun _ s2 h3 h4 => ?_
      apply wp_bind
      apply setThreadState_wp
      intro s3 h5 h6
      apply wp_bind
      refine wp_frame _ (frame_possibleSwitchTo _) _ _ fun _ s4 h7 h8 => ?_
      have hs : stateOf s4 = upd (stateOf s) dest .Running := by rw [h7, h5, h3, h1]
      have hi4 : Inv s4 := by
        rw [Inv, hs, h8, h6, h4, h2, recvQueue_eq]
        exact inv_dequeue _ _ hi dest q .Running p false rfl he
      have ht4 : (stateOf s4 t).bind waitsOn = none := by rw [hs]; exact upd_none _ _ _ _ ht rfl
      split
      · split
        · apply setupCallerCap_wp
          intro s5 h9 h10
          rw [Inv, h9, h10]
          exact inv_other _ _ hi4 _ _ ht4 rfl
        · apply setThreadState_wp
          intro s5 h9 h10
          rw [Inv, h9, h10]
          exact inv_other _ _ hi4 _ _ ht4 rfl
      · exact wp_pure _ _ _ hi4

/-- `receiveIPC` by a thread that does not wait on an endpoint (it runs) keeps the invariant. -/
theorem receiveIPC_inv (t : PPtr .TCB) (cap : Capability) (blocking : Bool) (s : KernelState) (hi : Inv s)
    (ht : (stateOf s t).bind waitsOn = none) : wp (receiveIPC t cap blocking) (fun _ s' => Inv s') s := by
  have frame_inv : ∀ {α : Type} (m : Kernel α) (_ : Frame m) (s : KernelState) (_ : Inv s), wp m (fun _ s' => Inv s') s :=
    fun m hm s hi => wp_frame m hm _ _ fun _ s' h1 h2 => by rw [Inv, h1, h2]; exact hi
  unfold receiveIPC
  split
  case h_2 => exact wp_fail _ _ _
  rename_i p _ _ _ g _
  apply wp_bind
  apply getEndpoint_wp
  intro e he
  apply wp_bind
  refine wp_frame _ (by unfold activeBoundNotification getNotification; frames) _ _ fun active s2 h1 h2 => ?_
  rw [← h1] at ht
  rw [← h2] at he
  have hi : Inv s2 := by rw [Inv, h1, h2]; exact hi
  clear h1 h2
  have hwait : ∀ q, e.queue true = [] → e.queue false = q → wp (do
      setThreadState (.BlockedOnReceive p g) t
      setEndpoint p (.RecvEP (q ++ [t]))) (fun _ s' => Inv s') s2 := by
    intro q h1 h2
    apply wp_bind
    apply setThreadState_wp
    intro s3 h3 h4
    apply setEndpoint_wp
    intro s4 h5 h6
    rw [Inv, h5, h6, h3, h4, ← h2]
    exact inv_enqueue _ _ hi t _ p false _ ht rfl he h1
  have hfail : Frame (doNBRecvFailedTransfer t) := by unfold doNBRecvFailedTransfer; frames
  split
  · exact frame_inv _ (frame_completeSignal _ _) _ hi
  cases e with
  | IdleEP =>
    dsimp only
    split
    · exact hwait [] rfl rfl
    · exact frame_inv _ hfail _ hi
  | RecvEP q =>
    dsimp only
    split
    · exact hwait q rfl rfl
    · exact frame_inv _ hfail _ hi
  | SendEP q =>
    cases q with
    | nil => exact wp_fail _ _ _
    | cons sender q =>
      apply wp_bind
      apply setEndpoint_wp
      intro s3 h1 h2
      apply wp_bind
      apply getThreadState_wp
      intro x _
      split
      case h_2 => exact wp_fail _ _ _
      apply wp_bind
      refine wp_frame _ (frame_doIPCTransfer _ _ _) _ _ fun _ s4 h3 h4 => ?_
      have hd : ∀ x, waitsOn x = none → EndpointInv (upd (stateOf s4) sender x) (epOf s4) := by
        intro x hx
        rw [h3, h1, h4, h2, sendQueue_eq]
        exact inv_dequeue _ _ hi sender q x p true hx he
      split
      · split
        · apply setupCallerCap_wp
          intro s5 h5 h6
          rw [Inv, h5, h6]; exact hd _ rfl
        · apply setThreadState_wp
          intro s5 h5 h6
          rw [Inv, h5, h6]; exact hd _ rfl
      · apply wp_bind
        apply setThreadState_wp
        intro s5 h5 h6
        exact frame_inv _ (frame_possibleSwitchTo _) _ (by rw [Inv, h5, h6]; exact hd _ rfl)

end SEL4
