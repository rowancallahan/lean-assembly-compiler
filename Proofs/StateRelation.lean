/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: the relations follow proof/refine/StateRelation.thy
-/
import Abstract.Ipc
import Proofs.Wp

/-! Simulation: whenever the abstract function has a result, the port has one too, and the relation holds again. -/

namespace Refine
open SEL4 Abstract

def Sim {α β : Type} (x : Option (α × state)) (y : Except String (β × KernelState))
    (R : α → state → β → KernelState → Prop) : Prop :=
  ∀ r a', x = some (r, a') → ∃ r' c', y = .ok (r', c') ∧ R r a' r' c'

theorem Sim.bind {α β γ δ : Type} (m : s_monad α) (k : α → s_monad γ) (m' : Kernel β) (k' : β → Kernel δ) (a : state)
    (c : KernelState) (Q : α → state → β → KernelState → Prop) (R : γ → state → δ → KernelState → Prop)
    (h : Sim (m a) (m' c) Q) (hk : ∀ r a' r' c', Q r a' r' c' → Sim (k r a') (k' r' c') R) :
    Sim ((m >>= k) a) ((m' >>= k') c) R := by
  intro r a' hr
  cases hm : m a with
  | none => simp [Bind.bind, StateT.bind, hm] at hr
  | some q =>
    obtain ⟨r1, c1, h1, h2⟩ := h _ _ hm
    obtain ⟨r2, c2, h3, h4⟩ := hk _ _ _ _ h2 r a' (by simpa [Bind.bind, StateT.bind, hm] using hr)
    exact ⟨r2, c2, by rw [bind_run, h1]; exact h3, h4⟩

theorem Sim.left {α β γ : Type} (m : s_monad α) (k : α → s_monad γ) (a : state) (y : Except String (β × KernelState))
    (R : γ → state → β → KernelState → Prop) (h : ∀ r a', m a = some (r, a') → Sim (k r a') y R) : Sim ((m >>= k) a) y R := by
  intro r a' hr
  cases hm : m a with
  | none => simp [Bind.bind, StateT.bind, hm] at hr
  | some q => exact h _ _ hm r a' (by simpa [Bind.bind, StateT.bind, hm] using hr)

theorem Sim.right {α β δ : Type} (x : Option (α × state)) (m' : Kernel β) (k' : β → Kernel δ) (c : KernelState) (b : β)
    (c1 : KernelState) (R : α → state → δ → KernelState → Prop) (h : m' c = .ok (b, c1)) (hk : Sim x (k' b c1) R) :
    Sim x ((m' >>= k') c) R := by rw [bind_run, h]; exact hk

theorem Sim.pure {α β : Type} (r : α) (a : state) (r' : β) (c : KernelState) (R : α → state → β → KernelState → Prop)
    (h : R r a r' c) : Sim ((Pure.pure r : s_monad α) a) ((Pure.pure r' : Kernel β) c) R := by
  intro _ _ hr; cases hr; exact ⟨_, _, rfl, h⟩

theorem Sim.fail {α β : Type} (a : state) (y : Except String (β × KernelState)) (R : α → state → β → KernelState → Prop) :
    Sim ((Abstract.fail : s_monad α) a) y R := by intro _ _ hr; cases hr

/-! The relation -/

def tcbOf (c : KernelState) (t : obj_ref) : Option TCB := lookupTCB t c.ksPSpace
def queueOf (c : KernelState) (d : Domain) (p : Priority) : TcbQueue := c.ksReadyQueues.getD (qIndex d p) emptyQueue

def state_map : thread_state → ThreadState
  | .Running => .Running
  | .Inactive => .Inactive
  | .Restart => .Restart
  | .IdleThreadState => .IdleThreadState
  | .BlockedOnReply => .BlockedOnReply
  | .BlockedOnReceive e g => .BlockedOnReceive ⟨e⟩ g
  | .BlockedOnSend e b g gr c => .BlockedOnSend ⟨e⟩ b g gr c
  | .BlockedOnNotification n => .BlockedOnNotification ⟨n⟩

def ep_map : endpoint → Endpoint
  | .IdleEP => .IdleEP
  | .SendEP q => .SendEP (q.map (⟨·⟩))
  | .RecvEP q => .RecvEP (q.map (⟨·⟩))

def act_map : scheduler_action → SchedulerAction
  | .resume_cur_thread => .ResumeCurrentThread
  | .switch_thread t => .SwitchToThread ⟨t⟩
  | .choose_new_thread => .ChooseNewThread

structure tcb_relation (x : tcb) (y : TCB) : Prop where
  st : y.tcbState = state_map x.tcb_state
  prio : y.tcbPriority = x.tcb_priority
  dom : y.tcbDomain = x.tcb_domain
  ctx : y.tcbContext = x.tcb_context
  fault : y.tcbFault = x.tcb_fault

/-- `heap_ls`: the threads of the list are linked in this order; `pv` comes before the first one. -/
def linked (f : obj_ref → Option TCB) : Option (PPtr .TCB) → List obj_ref → Prop
  | _, [] => True
  | pv, t :: l => ∃ y, f t = some y ∧ y.tcbSchedPrev = pv ∧ y.tcbSchedNext = l.head?.map (⟨·⟩) ∧ linked f (some ⟨t⟩) l

/-- `ready_queues_relation`, with `valid_sched_pointers` (a thread outside the queues has no links). -/
structure queues_relation (rq : Domain → Priority → List obj_ref) (qs : Domain → Priority → TcbQueue)
    (f : obj_ref → Option TCB) : Prop where
  head : ∀ d p, (qs d p).tcbQueueHead = (rq d p).head?.map (⟨·⟩)
  last : ∀ d p, (qs d p).tcbQueueEnd = (rq d p).getLast?.map (⟨·⟩)
  links : ∀ d p, linked f none (rq d p)
  nodup : ∀ d p, (rq d p).Nodup
  inQ : ∀ d p t, t ∈ rq d p ↔ ∃ y, f t = some y ∧ y.tcbQueued = true ∧ y.tcbDomain = d ∧ y.tcbPriority = p
  out : ∀ t y, f t = some y → y.tcbQueued = false → y.tcbSchedPrev = none ∧ y.tcbSchedNext = none

/-- A part of `state_relation`. The bitmaps are not in it (in l4v they are an invariant of the port's state), and neither
are capabilities, notifications and the idle thread, which `send_ipc` does not touch here. -/
structure state_relation (a : state) (c : KernelState) : Prop where
  tcb : ∀ t x, a.kheap t = some (.TCB x) → ∃ y, tcbOf c t = some y ∧ tcb_relation x y
  ep : ∀ p e, a.kheap p = some (.Endpoint e) → epOf c ⟨p⟩ = some (ep_map e)
  cur : c.ksCurThread = ⟨a.cur_thread⟩
  dom : c.ksCurDomain = a.cur_domain
  act : c.ksSchedulerAction = act_map a.scheduler_action
  queues : queues_relation a.ready_queues (queueOf c) (tcbOf c)

/-! Writing a TCB on both sides -/

def setTcb (c : KernelState) (t : obj_ref) (y : TCB) : KernelState := { c with ksPSpace := c.ksPSpace.insert t (.KOTCB y) }

theorem tcbOf_setTcb (c : KernelState) (t : obj_ref) (y : TCB) (y0 : TCB) (h : tcbOf c t = some y0) :
    tcbOf (setTcb c t y) = fun u => if u = t then some y else tcbOf c u := by
  funext u
  have := lookupTCB_some _ _ _ h
  simp [tcbOf, setTcb, lookupTCB_insert, this.2]

theorem epOf_setTcb (c : KernelState) (t : obj_ref) (y : TCB) (y0 : TCB) (h : tcbOf c t = some y0) :
    epOf (setTcb c t y) = epOf c := (insert_tcb c ⟨t⟩ y0 y h).2

theorem getObject_tcb (c : KernelState) (t : PPtr .TCB) (y : TCB) (h : tcbOf c t.fromPPtr = some y) :
    getObject t c = .ok (y, c) := by
  rw [getObject_run, show loadObject .TCB t.fromPPtr c.ksPSpace = some y from h]

theorem threadGet_run {α : Type} (f : TCB → α) (c : KernelState) (t : PPtr .TCB) (y : TCB) (h : tcbOf c t.fromPPtr = some y) :
    threadGet f t c = .ok (f y, c) := by rw [threadGet, bind_run, getObject_tcb c t y h]; rfl

theorem threadSet_run (f : TCB → TCB) (c : KernelState) (t : PPtr .TCB) (y : TCB) (h : tcbOf c t.fromPPtr = some y) :
    threadSet f t c = .ok ((), setTcb c t.fromPPtr (f y)) := by
  rw [threadSet, bind_run, getObject_tcb c t y h]
  simp [setObject, updateObject, show lookupTCB t.fromPPtr c.ksPSpace = some y from h, setTcb]

/-- The links and queues do not see other changes of a TCB. -/
theorem linked_congr (f : obj_ref → Option TCB) (g : obj_ref → Option TCB) (l : List obj_ref) (pv : Option (PPtr .TCB))
    (h : ∀ t ∈ l, ∀ y, f t = some y → ∃ y', g t = some y' ∧ y'.tcbSchedPrev = y.tcbSchedPrev ∧ y'.tcbSchedNext = y.tcbSchedNext)
    (hl : linked f pv l) : linked g pv l := by
  induction l generalizing pv with
  | nil => trivial
  | cons t l ih =>
    obtain ⟨y, h1, h2, h3, h4⟩ := hl
    obtain ⟨y', h5, h6, h7⟩ := h t (by simp) y h1
    exact ⟨y', h5, h6.trans h2, h7.trans h3, ih _ (fun u hu => h u (by simp [hu])) h4⟩

theorem state_relation_setTcb (a : state) (c : KernelState) (h : state_relation a c) (t : obj_ref) (x' : tcb) (y : TCB) (y' : TCB)
    (hy : tcbOf c t = some y) (hr : tcb_relation x' y') (hx : ∀ e, a.kheap t ≠ some (.Endpoint e))
    (hs : y'.tcbQueued = y.tcbQueued ∧ y'.tcbDomain = y.tcbDomain ∧ y'.tcbPriority = y.tcbPriority ∧
      y'.tcbSchedPrev = y.tcbSchedPrev ∧ y'.tcbSchedNext = y.tcbSchedNext) :
    state_relation { a with kheap := fun q => if q = t then some (.TCB x') else a.kheap q } (setTcb c t y') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  constructor
  case cur => exact h.cur
  case dom => exact h.dom
  case act => exact h.act
  case tcb =>
    intro u x hu
    rw [tcbOf_setTcb _ _ _ _ hy]
    by_cases hut : u = t
    · simp only [hut, ite_true] at hu ⊢
      cases hu
      exact ⟨y', rfl, hr⟩
    · simp only [hut, ite_false] at hu ⊢
      exact h.tcb u x hu
  case ep =>
    intro p e hp
    rw [epOf_setTcb _ _ _ _ hy]
    by_cases hpt : p = t
    · simp [hpt] at hp
    · simp only [hpt, ite_false] at hp
      exact h.ep p e hp
  case queues =>
    have hq : queueOf (setTcb c t y') = queueOf c := rfl
    rw [hq, tcbOf_setTcb _ _ _ _ hy]
    refine ⟨h.queues.head, h.queues.last, fun d p => ?_, h.queues.nodup, fun d p u => ?_, fun u z hz hz' => ?_⟩
    · refine linked_congr _ _ _ _ (fun u _ z hz => ?_) (h.queues.links d p)
      by_cases hut : u = t
      · subst hut; rw [hy] at hz; cases hz; exact ⟨y', by simp, h4, h5⟩
      · exact ⟨z, by simp [hut, hz], rfl, rfl⟩
    · rw [h.queues.inQ]
      by_cases hut : u = t
      · subst hut; simp [hy, h1, h2, h3]
      · simp [hut]
    · by_cases hut : u = t
      · subst hut; simp at hz; subst hz; rw [h4, h5]; exact h.queues.out u y hy (h1 ▸ hz')
      · simp only [hut, ite_false] at hz; exact h.queues.out u z hz hz'

end Refine
