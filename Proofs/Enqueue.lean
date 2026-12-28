/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: the statement follows tcbSchedEnqueue_corres of proof/refine/TcbAcc_R.thy
-/
import Proofs.StateRelation

/-! The port puts a thread at the head of a doubly linked queue; the abstract specification puts it in front of a list. -/

namespace Refine
open SEL4 Abstract

/-- A linked list of threads with one more in front, as an update of the TCBs. -/
theorem linked_prepend (f : obj_ref → Option TCB) (g : obj_ref → Option TCB) (l : List obj_ref) (t : obj_ref) (y : TCB)
    (hl : linked f none l) (hn : l.Nodup) (ht : t ∉ l) (hy : y.tcbSchedPrev = none)
    (hgt : g t = some { y with tcbSchedNext := l.head?.map (⟨·⟩), tcbQueued := true })
    (hgh : ∀ h yh, l.head? = some h → f h = some yh → g h = some { yh with tcbSchedPrev := some ⟨t⟩ })
    (hgo : ∀ u, u ≠ t → l.head? ≠ some u → g u = f u) : linked g none (t :: l) := by
  refine ⟨_, hgt, hy, rfl, ?_⟩
  cases l with
  | nil => trivial
  | cons h l =>
    obtain ⟨yh, h1, h2, h3, h4⟩ := hl
    refine ⟨_, hgh h yh rfl h1, rfl, h3, ?_⟩
    refine linked_congr f g l _ (fun u hu z hz => ⟨z, ?_, rfl, rfl⟩) h4
    rw [hgo u, hz]
    · intro e; subst e; exact ht (by simp [hu])
    · intro e; cases e; simp [hu] at hn

theorem queues_prepend (rq : Domain → Priority → List obj_ref) (qs : Domain → Priority → TcbQueue) (f : obj_ref → Option TCB)
    (g : obj_ref → Option TCB) (hq : queues_relation rq qs f) (t : obj_ref) (y : TCB) (hf : f t = some y) (hu : y.tcbQueued = false)
    (l : List obj_ref) (hl : rq y.tcbDomain y.tcbPriority = l)
    (hgt : g t = some { y with tcbSchedNext := l.head?.map (⟨·⟩), tcbQueued := true })
    (hgh : ∀ h yh, l.head? = some h → f h = some yh → g h = some { yh with tcbSchedPrev := some ⟨t⟩ })
    (hgo : ∀ u, u ≠ t → l.head? ≠ some u → g u = f u) :
    queues_relation (fun d p => if d = y.tcbDomain ∧ p = y.tcbPriority then t :: l else rq d p)
      (fun d p => if d = y.tcbDomain ∧ p = y.tcbPriority then ⟨some ⟨t⟩, if l = [] then some ⟨t⟩ else (qs d p).tcbQueueEnd⟩ else qs d p)
      g := by
  have hnot : ∀ d p, t ∉ rq d p := by
    intro d p h
    obtain ⟨z, h1, h2, _⟩ := (hq.inQ d p t).mp h
    rw [hf] at h1; cases h1; rw [hu] at h2; cases h2
  have hhead : ∀ h, l.head? = some h → ∃ yh, f h = some yh ∧ yh.tcbQueued = true ∧ yh.tcbDomain = y.tcbDomain ∧ yh.tcbPriority = y.tcbPriority := by
    intro h hh
    exact (hq.inQ _ _ h).mp (by rw [hl]; exact List.mem_of_mem_head? hh)
  have hth : ∀ h, l.head? = some h → h ≠ t := by
    rintro h hh rfl
    exact hnot _ _ (by rw [hl]; exact List.mem_of_mem_head? hh)
  -- the queue data of a TCB in `g`
  have hinQ : ∀ d p u, (∃ z, g u = some z ∧ z.tcbQueued = true ∧ z.tcbDomain = d ∧ z.tcbPriority = p) ↔
      (u = t ∧ d = y.tcbDomain ∧ p = y.tcbPriority) ∨ u ∈ rq d p := by
    intro d p u
    rw [hq.inQ]
    by_cases hut : u = t
    · subst hut
      rw [hgt, hf]
      simp only [Option.some.injEq, exists_eq_left', hu]
      constructor
      · rintro ⟨_, h1, h2⟩; exact .inl ⟨trivial, h1.symm, h2.symm⟩
      · rintro (⟨_, h1, h2⟩ | ⟨h, _⟩)
        · exact ⟨trivial, h1.symm, h2.symm⟩
        · cases h
    · by_cases huh : l.head? = some u
      · obtain ⟨yh, h1, h2, h3, h4⟩ := hhead u huh
        simp [hgh u yh huh h1, h1, hut]
      · simp [hgo u hut huh, hut]
  constructor
  case head => intro d p; split <;> simp [hq.head]
  case last =>
    intro d p; split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      rw [hq.last, hl]
      cases l <;> simp
    · exact hq.last d p
  case nodup =>
    intro d p; split
    · rw [List.nodup_cons, ← hl]; exact ⟨hnot _ _, hq.nodup _ _⟩
    · exact hq.nodup d p
  case inQ =>
    intro d p u
    rw [hinQ]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp [hl]
    · rename_i h; simp [h]
  case links =>
    intro d p; split
    · exact linked_prepend f g l t y (hl ▸ hq.links _ _) (hl ▸ hq.nodup _ _) (hl ▸ hnot _ _) (hq.out t y hf hu).1 hgt hgh hgo
    · rename_i h
      refine linked_congr f g _ _ (fun u hu' z hz => ⟨z, ?_, rfl, rfl⟩) (hq.links d p)
      rw [hgo u, hz]
      · rintro rfl; exact hnot _ _ hu'
      · intro huh
        obtain ⟨yh, h1, _, h3, h4⟩ := hhead u huh
        obtain ⟨yh', h1', _, h3', h4'⟩ := (hq.inQ d p u).mp hu'
        rw [h1] at h1'; cases h1'
        exact h ⟨h3'.symm.trans h3, h4'.symm.trans h4⟩
  case out =>
    intro u z hz hzq
    by_cases hut : u = t
    · subst hut; rw [hgt] at hz; cases hz; cases hzq
    · by_cases huh : l.head? = some u
      · obtain ⟨yh, h1, h2, _⟩ := hhead u huh
        rw [hgh u yh huh h1] at hz; cases hz; rw [h2] at hzq; cases hzq
      · rw [hgo u hut huh] at hz; exact hq.out u z hz hzq

/-! The port's run -/

theorem qIndex_inj (d : Domain) (p : Priority) (d' : Domain) (p' : Priority) :
    qIndex d p = qIndex d' p' ↔ d = d' ∧ p = p' := by
  constructor
  · intro h
    have h1 := p.toNat_lt
    have h2 := p'.toNat_lt
    simp only [qIndex, numPriorities] at h
    exact ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- What `tcbSchedEnqueue` does not touch. -/
def SameRest (c : KernelState) (c' : KernelState) : Prop :=
  epOf c' = epOf c ∧ c'.ksCurThread = c.ksCurThread ∧ c'.ksCurDomain = c.ksCurDomain ∧ c'.ksSchedulerAction = c.ksSchedulerAction

theorem run_step {α β : Type} (m : Kernel α) (k : α → Kernel β) (c : KernelState) (x : α) (c' : KernelState)
    (h : m c = .ok (x, c')) : (m >>= k) c = k x c' := by rw [bind_run, h]

theorem addToBitmap_run (d : Domain) (p : Priority) (c : KernelState) : ∃ b1 b2, addToBitmap d p c =
    .ok ((), { c with ksReadyQueuesL1Bitmap := b1, ksReadyQueuesL2Bitmap := b2 }) := ⟨_, _, rfl⟩

theorem queueOf_insert (c : KernelState) (d : Domain) (p : Priority) (q : TcbQueue) (c' : KernelState)
    (h : c'.ksReadyQueues = c.ksReadyQueues.insert (qIndex d p) q) :
    queueOf c' = fun d' p' => if d' = d ∧ p' = p then q else queueOf c d' p' := by
  funext d' p'
  simp only [queueOf, h, Std.TreeMap.getD_insert, Std.compare_eq_iff_eq, qIndex_inj, @eq_comm _ d d', @eq_comm _ p p']

theorem tcbSchedEnqueue_run (c : KernelState) (t : obj_ref) (y : TCB) (l : List obj_ref) (hy : tcbOf c t = some y)
    (hrun : isRunnableState y.tcbState = true) (hu : y.tcbQueued = false)
    (hnx : y.tcbSchedNext = none) (hh : (queueOf c y.tcbDomain y.tcbPriority).tcbQueueHead = l.head?.map (⟨·⟩)) (ht : t ∉ l)
    (hin : ∀ h, l.head? = some h → ∃ yh, tcbOf c h = some yh) :
    ∃ c', tcbSchedEnqueue ⟨t⟩ c = .ok ((), c') ∧ SameRest c c' ∧
      tcbOf c' t = some { y with tcbSchedNext := l.head?.map (⟨·⟩), tcbQueued := true } ∧
      (∀ h yh, l.head? = some h → tcbOf c h = some yh → tcbOf c' h = some { yh with tcbSchedPrev := some ⟨t⟩ }) ∧
      (∀ u, u ≠ t → l.head? ≠ some u → tcbOf c' u = tcbOf c u) ∧
      queueOf c' = fun d p => if d = y.tcbDomain ∧ p = y.tcbPriority then
        ⟨some ⟨t⟩, if l = [] then some ⟨t⟩ else (queueOf c d p).tcbQueueEnd⟩ else queueOf c d p := by
  have hrun' : isRunnable ⟨t⟩ c = .ok (true, c) := by
    rw [isRunnable, getThreadState, run_step _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy)]; exact congrArg (fun b => Except.ok (b, c)) hrun
  unfold tcbSchedEnqueue tcbSchedInsert
  rw [run_step _ _ _ _ _ hrun', run_step _ _ _ _ _ (show kassert true _ c = .ok ((), c) from rfl),
    run_step _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy), hu]
  simp only [Bool.false_eq_true, ite_false]
  rw [run_step _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy), run_step _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy),
    run_step _ _ _ _ _ (show getQueue _ _ c = .ok (queueOf c y.tcbDomain y.tcbPriority, c) from rfl)]
  cases l with
  | nil =>
    have he : tcbQueueEmpty (queueOf c y.tcbDomain y.tcbPriority) = true := by simp [tcbQueueEmpty, hh]
    obtain ⟨b1, b2, hb⟩ := addToBitmap_run y.tcbDomain y.tcbPriority c
    simp only [he, ite_true]
    rw [run_step _ _ _ _ _ hb]
    generalize hc1 : ({ c with ksReadyQueuesL1Bitmap := b1, ksReadyQueuesL2Bitmap := b2 } : KernelState) = c1
    have h1 : tcbOf c1 = tcbOf c ∧ queueOf c1 = queueOf c ∧ SameRest c c1 := by subst hc1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [run_step _ _ _ _ _ (show tcbQueuePrepend _ _ c1 = .ok (⟨some ⟨t⟩, some ⟨t⟩⟩, c1) by
      simp only [tcbQueuePrepend, he, ite_true]; rfl)]
    let c2 : KernelState := { c1 with ksReadyQueues := c1.ksReadyQueues.insert (qIndex y.tcbDomain y.tcbPriority) ⟨some ⟨t⟩, some ⟨t⟩⟩ }
    have h2 : tcbOf c2 = tcbOf c := h1.1
    rw [run_step _ _ _ _ _ (show setQueue _ _ _ c1 = .ok ((), c2) from rfl), threadSet_run _ c2 ⟨t⟩ y (by rw [h2]; exact hy)]
    refine ⟨_, rfl, ⟨?_, h1.2.2.2⟩, ?_, ?_, ?_, ?_⟩
    · rw [epOf_setTcb _ _ _ y (by rw [h2]; exact hy)]; exact h1.2.2.1
    · rw [tcbOf_setTcb _ _ _ y (by rw [h2]; exact hy)]; simp [hnx]
    · intro h yh hh; simp at hh
    · intro u hut _; rw [tcbOf_setTcb _ _ _ y (by rw [h2]; exact hy)]; simp [hut, h2]
    · rw [queueOf_insert c1 _ _ _ _ rfl, h1.2.1]
  | cons h l =>
    have he : tcbQueueEmpty (queueOf c y.tcbDomain y.tcbPriority) = false := by simp [tcbQueueEmpty, hh]
    simp only [he, Bool.false_eq_true, ite_false]
    obtain ⟨yh, hyh⟩ := hin h rfl
    have hne : h ≠ t := by rintro rfl; simp at ht
    let y1 := { y with tcbSchedNext := some ⟨h⟩ }
    let c1 := setTcb c t y1
    have h1 : tcbOf c1 = fun u => if u = t then some y1 else tcbOf c u := tcbOf_setTcb _ _ _ _ hy
    have h1h : tcbOf c1 h = some yh := by rw [h1]; simp [hne, hyh]
    let c2 := setTcb c1 h { yh with tcbSchedPrev := some ⟨t⟩ }
    have h2 : tcbOf c2 = fun u => if u = h then _ else tcbOf c1 u := tcbOf_setTcb _ _ _ _ h1h
    have h2t : tcbOf c2 t = some y1 := by rw [h2, h1]; simp [hne.symm]
    let q : TcbQueue := { queueOf c y.tcbDomain y.tcbPriority with tcbQueueHead := some ⟨t⟩ }
    have hprep : tcbQueuePrepend (queueOf c y.tcbDomain y.tcbPriority) ⟨t⟩ c = .ok (q, c2) := by
      simp only [tcbQueuePrepend, he, Bool.false_eq_true, ite_false]
      rw [hh, run_step _ _ _ _ _ (show fromJust (Option.map _ (h :: l).head?) _ c = .ok (⟨h⟩, c) from rfl),
        run_step _ _ _ _ _ (threadSet_run _ c ⟨t⟩ y hy), run_step _ _ _ _ _ (threadSet_run _ c1 ⟨h⟩ yh h1h)]
      rfl
    let c3 : KernelState := { c2 with ksReadyQueues := c2.ksReadyQueues.insert (qIndex y.tcbDomain y.tcbPriority) q }
    rw [run_step _ _ _ _ _ hprep, run_step _ _ _ _ _ (show setQueue _ _ _ c2 = .ok ((), c3) from rfl),
      threadSet_run _ c3 ⟨t⟩ y1 h2t]
    have h4 : ∀ y', tcbOf (setTcb c3 t y') = fun u => if u = t then some y' else tcbOf c2 u := fun y' =>
      tcbOf_setTcb c3 t y' y1 h2t
    refine ⟨_, rfl, ⟨?_, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [epOf_setTcb c3 _ _ y1 h2t]
      exact (epOf_setTcb c1 _ _ _ h1h).trans (epOf_setTcb c _ _ _ hy)
    · rw [h4]; simp [y1]
    · intro h' yh' hh' hy'
      cases hh'
      rw [hyh] at hy'; cases hy'
      rw [h4, h2]; simp [hne]
    · intro u hut huh
      have : u ≠ h := fun e => huh (by simp [e])
      rw [h4, h2, h1]; simp [hut, this]
    · rw [queueOf_insert c _ _ q _ rfl]
      funext d p
      split
      · rename_i hd; obtain ⟨rfl, rfl⟩ := hd; simp [q]
      · rfl

theorem thread_get_some {α : Type} (f : tcb → α) (t : obj_ref) (a : state) (r : α) (a1 : state)
    (h : thread_get f t a = some (r, a1)) : ∃ x, a.kheap t = some (.TCB x) ∧ r = f x ∧ a = a1 := by
  simp only [thread_get, get_tcb, bind, StateT.bind, pure, StateT.pure] at h
  split at h <;> simp at h
  exact ⟨_, by assumption, h.1.symm, h.2⟩

theorem tcbSchedEnqueue_corres (a : state) (c : KernelState) (h : state_relation a c) (t : obj_ref) (y : TCB)
    (hy : tcbOf c t = some y) (hrun : isRunnableState y.tcbState = true) :
    Sim (tcb_sched_action tcb_sched_enqueue t a) (tcbSchedEnqueue ⟨t⟩ c) fun _ a' _ c' =>
      state_relation a' c' ∧ a'.kheap = a.kheap ∧ a'.scheduler_action = a.scheduler_action := by
  apply Sim.left
  intro d a1 hd
  obtain ⟨x, hx, rfl, rfl⟩ := thread_get_some _ _ _ _ _ hd
  apply Sim.left
  intro p a1 hp
  obtain ⟨x', hx', rfl, rfl⟩ := thread_get_some _ _ _ _ _ hp
  rw [hx] at hx'; cases hx'
  obtain ⟨y', hy', hr⟩ := h.tcb t x hx
  rw [hy] at hy'; cases hy'
  intro r a' ha
  cases ha
  rw [← hr.dom, ← hr.prio]
  dsimp only
  generalize hl : a.ready_queues y.tcbDomain y.tcbPriority = l
  by_cases hu : y.tcbQueued = true
  · -- already in its queue: both do nothing
    have hin : t ∈ l := hl ▸ (h.queues.inQ _ _ t).mpr ⟨y, hy, hu, rfl, rfl⟩
    refine ⟨(), c, ?_, ?_, rfl, rfl⟩
    · have hrun' : isRunnable ⟨t⟩ c = .ok (true, c) := by
        rw [isRunnable, getThreadState, run_step _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy)]
        exact congrArg (fun b => Except.ok (b, c)) hrun
      unfold tcbSchedEnqueue tcbSchedInsert
      rw [run_step _ _ _ _ _ hrun', run_step _ _ _ _ _ (show kassert true _ c = .ok ((), c) from rfl),
        run_step _ _ _ _ _ (threadGet_run _ c ⟨t⟩ y hy), hu]
      rfl
    · have : (fun d p => if d = y.tcbDomain ∧ p = y.tcbPriority then tcb_sched_enqueue t l else a.ready_queues d p) =
          a.ready_queues := by
        funext d p; split
        · rename_i hd; obtain ⟨rfl, rfl⟩ := hd; simp [tcb_sched_enqueue, hin, hl]
        · rfl
      rw [this]; exact h
  · have hu : y.tcbQueued = false := by simpa using hu
    have hin : t ∉ l := by
      intro ht
      obtain ⟨z, h1, h2, _⟩ := (h.queues.inQ y.tcbDomain y.tcbPriority t).mp (hl ▸ ht)
      rw [hy] at h1; cases h1; rw [hu] at h2; cases h2
    obtain ⟨c', hc, ⟨r1, r2, r3, r4⟩, h1, h2, h3, h4⟩ := tcbSchedEnqueue_run c t y l hy hrun hu (h.queues.out t y hy hu).2
      (hl ▸ h.queues.head _ _) hin fun u hu => by
        obtain ⟨z, hz, _⟩ := (h.queues.inQ y.tcbDomain y.tcbPriority u).mp (hl ▸ List.mem_of_mem_head? hu)
        exact ⟨z, hz⟩
    refine ⟨(), c', hc, ?_, rfl, rfl⟩
    simp only [tcb_sched_enqueue, hin, not_false_eq_true, ite_true]
    refine ⟨fun u z hz => ?_, fun p e hp => by rw [r1]; exact h.ep p e hp, r2.trans h.cur, r3.trans h.dom, r4.trans h.act, ?_⟩
    · obtain ⟨w, hw, hwr⟩ := h.tcb u z hz
      by_cases hut : u = t
      · subst hut; rw [hy] at hw; cases hw
        exact ⟨_, h1, ⟨hwr.st, hwr.prio, hwr.dom, hwr.ctx, hwr.fault⟩⟩
      · by_cases huh : l.head? = some u
        · exact ⟨_, h2 u w huh hw, ⟨hwr.st, hwr.prio, hwr.dom, hwr.ctx, hwr.fault⟩⟩
        · exact ⟨w, (h3 u hut huh).trans hw, hwr⟩
    · rw [h4]
      exact queues_prepend _ _ _ _ h.queues t y hy hu l hl h1 h2 h3

end Refine
