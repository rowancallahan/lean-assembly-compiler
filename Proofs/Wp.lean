/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: which thread waits where, and which operations leave that alone. In l4v: crunch and wp.
-/
import Proofs.Monad
import SEL4.Object.Endpoint

namespace SEL4

/-- After every run of `m` from `s` that does not fail, `P`. -/
def wp {α : Type} (m : Kernel α) (P : α → KernelState → Prop) (s : KernelState) : Prop :=
  ∀ a s', m s = .ok (a, s') → P a s'

theorem wp_bind {α β : Type} (m : Kernel α) (k : α → Kernel β) (P : β → KernelState → Prop) (s : KernelState)
    (h : wp m (fun a s' => wp (k a) P s') s) : wp (m >>= k) P s := by
  intro b s' hb
  rw [bind_run] at hb
  split at hb
  · cases hb
  · exact h _ _ (by assumption) _ _ hb

theorem wp_pure {α : Type} (a : α) (P : α → KernelState → Prop) (s : KernelState) (h : P a s) : wp (pure a) P s := by
  intro _ _ hb; cases hb; exact h

theorem wp_fail {α : Type} (e : String) (P : α → KernelState → Prop) (s : KernelState) : wp (fail e) P s := by
  intro _ _ hb; cases hb

/-! What is seen of a state: each thread's state, each endpoint. -/

def stateOf (s : KernelState) (t : PPtr .TCB) : Option ThreadState := (lookupTCB t.fromPPtr s.ksPSpace).map (·.tcbState)
def epOf (s : KernelState) (p : PPtr .Endpoint) : Option Endpoint := lookupEndpoint p.fromPPtr s.ksPSpace

def Same (s : KernelState) (s' : KernelState) : Prop := stateOf s' = stateOf s ∧ epOf s' = epOf s

structure Frame {α : Type} (m : Kernel α) : Prop where
  same : ∀ s, wp m (fun _ s' => Same s s') s

theorem wp_frame {α : Type} (m : Kernel α) (hm : Frame m) (P : α → KernelState → Prop) (s : KernelState)
    (h : ∀ a s', stateOf s' = stateOf s → epOf s' = epOf s → P a s') : wp m P s :=
  fun a s' hb => h a s' (hm.same s a s' hb).1 (hm.same s a s' hb).2

namespace Frame

theorem pure {α : Type} (a : α) : Frame (Pure.pure a) := ⟨fun _ => wp_pure _ _ _ ⟨rfl, rfl⟩⟩
theorem fail {α : Type} (e : String) : Frame (SEL4.fail e : Kernel α) := ⟨fun _ => wp_fail _ _ _⟩
theorem gets {α : Type} (f : KernelState → α) : Frame (SEL4.gets f) := by
  constructor; intro s a s' h; cases h; exact ⟨rfl, rfl⟩
theorem bind {α β : Type} (m : Kernel α) (k : α → Kernel β) (hm : Frame m) (hk : ∀ a, Frame (k a)) :
    Frame (m >>= k) := ⟨fun s => wp_bind _ _ _ _ (wp_frame m hm _ _ fun a s' h1 h2 b s'' h => by
  have := (hk a).same s' b s'' h
  exact ⟨this.1.trans h1, this.2.trans h2⟩)⟩
theorem modify (f : KernelState → KernelState) (hf : ∀ s, (f s).ksPSpace = s.ksPSpace) :
    Frame (_root_.modify f : Kernel Unit) := by
  constructor
  intro s a s' h
  have : s' = f s := by cases h; rfl
  subst this
  exact ⟨by unfold stateOf; rw [hf], by unfold epOf; rw [hf]⟩
theorem forM {α : Type} (l : List α) (f : α → Kernel Unit) (hf : ∀ a, Frame (f a)) : Frame (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => exact bind _ _ (hf a) fun _ => ih
theorem getObject {o : Obj} {α : Type} [PSpaceStorable o α] (p : PPtr o) : Frame (SEL4.getObject p) := by
  constructor
  intro s a s' h
  rw [getObject_run] at h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

end Frame

/-! The heap -/

theorem getElem_insert (ps : PSpace) (p : Word) (q : Word) (ko : KernelObject) :
    (ps.insert p ko).psMap[q]? = if q = p then some ko else ps.psMap[q]? := by
  show (ps.psMap.insert p ko)[q]? = _
  rw [Std.TreeMap.getElem?_insert]
  simp only [Std.compare_eq_iff_eq, @eq_comm _ p q]

theorem lookupTCB_insert (ps : PSpace) (p : Word) (q : Word) (ko : KernelObject) :
    lookupTCB q (ps.insert p ko) =
      if q = p then (match ko with | .KOTCB t => if alignCheck p tcbBlockSizeBits then some t else none | _ => none)
      else lookupTCB q ps := by
  unfold lookupTCB
  rw [getElem_insert]
  by_cases h : q = p
  · subst q; simp only [ite_true]; cases ko <;> rfl
  · simp only [h, ite_false]

theorem lookupEndpoint_insert (ps : PSpace) (p : Word) (q : Word) (ko : KernelObject) :
    lookupEndpoint q (ps.insert p ko) =
      if q = p then (match ko with | .KOEndpoint t => if alignCheck p epSizeBits then some t else none | _ => none)
      else lookupEndpoint q ps := by
  unfold lookupEndpoint
  rw [getElem_insert]
  by_cases h : q = p
  · subst q; simp only [ite_true]; cases ko <;> rfl
  · simp only [h, ite_false]

theorem lookupTCB_some (p : Word) (ps : PSpace) (t : TCB) (h : lookupTCB p ps = some t) :
    ps.psMap[p]? = some (.KOTCB t) ∧ alignCheck p tcbBlockSizeBits = true := by
  unfold lookupTCB at h
  repeat' split at h
  all_goals simp_all

theorem lookupEndpoint_some (p : Word) (ps : PSpace) (t : Endpoint) (h : lookupEndpoint p ps = some t) :
    ps.psMap[p]? = some (.KOEndpoint t) ∧ alignCheck p epSizeBits = true := by
  unfold lookupEndpoint at h
  repeat' split at h
  all_goals simp_all

/-- Writing a TCB back. -/
theorem insert_tcb (s : KernelState) (p : PPtr .TCB) (t : TCB) (t' : TCB) (h : lookupTCB p.fromPPtr s.ksPSpace = some t) :
    let s' := { s with ksPSpace := s.ksPSpace.insert p.fromPPtr (.KOTCB t') }
    stateOf s' = (fun u => if u = p then some t'.tcbState else stateOf s u) ∧ epOf s' = epOf s := by
  obtain ⟨h1, h2⟩ := lookupTCB_some _ _ _ h
  constructor
  · funext u
    simp only [stateOf, lookupTCB_insert, h2, ite_true]
    by_cases hu : u = p
    · simp [hu]
    · have : u.fromPPtr ≠ p.fromPPtr := fun e => hu (by cases u; cases p; simp_all)
      simp [hu, this]
  · funext q
    simp only [epOf, lookupEndpoint_insert]
    split
    · rename_i hq; rw [hq]; unfold lookupEndpoint; rw [h1]
    · rfl

/-- Writing an object that is neither a TCB nor an endpoint. -/
theorem insert_other (s : KernelState) (p : Word) (ko : KernelObject) (ko' : KernelObject) (h : s.ksPSpace.psMap[p]? = some ko)
    (hko : (∀ t, ko ≠ .KOTCB t) ∧ ∀ e, ko ≠ .KOEndpoint e) (hko' : (∀ t, ko' ≠ .KOTCB t) ∧ ∀ e, ko' ≠ .KOEndpoint e) :
    Same s { s with ksPSpace := s.ksPSpace.insert p ko' } := by
  constructor
  · funext u
    simp only [stateOf, lookupTCB_insert]
    split
    · rename_i hu; rw [hu]; unfold lookupTCB; rw [h]; cases ko <;> cases ko' <;> simp_all
    · rfl
  · funext u
    simp only [epOf, lookupEndpoint_insert]
    split
    · rename_i hu; rw [hu]; unfold lookupEndpoint; rw [h]; cases ko <;> cases ko' <;> simp_all
    · rfl

theorem threadSet_wp (f : TCB → TCB) (p : PPtr .TCB) (P : Unit → KernelState → Prop) (s : KernelState)
    (h : ∀ s' t, lookupTCB p.fromPPtr s.ksPSpace = some t →
      stateOf s' = (fun u => if u = p then some (f t).tcbState else stateOf s u) → epOf s' = epOf s → P () s') :
    wp (threadSet f p) P s := by
  intro a s' hb
  rw [threadSet, bind_run, getObject_run] at hb
  cases ht : lookupTCB p.fromPPtr s.ksPSpace with
  | none => rw [show loadObject .TCB p.fromPPtr s.ksPSpace = none from ht] at hb; cases hb
  | some t =>
    rw [show loadObject .TCB p.fromPPtr s.ksPSpace = some t from ht] at hb
    simp only [setObject, updateObject, ht, Option.map] at hb
    cases hb
    exact h _ t ht (insert_tcb s p t (f t) ht).1 (insert_tcb s p t (f t) ht).2

theorem Frame.threadSet (f : TCB → TCB) (p : PPtr .TCB) (hf : ∀ t, (f t).tcbState = t.tcbState) : Frame (threadSet f p) := by
  constructor
  intro s
  apply threadSet_wp
  intro s' t ht h1 h2
  refine ⟨?_, h2⟩
  rw [h1]
  funext u
  split
  · rename_i hu; rw [hu, hf]; simp [stateOf, ht]
  · rfl

theorem Frame.setCTE (p : PPtr .CTE) (c : CTE) : Frame (SEL4.setCTE p c) := by
  constructor
  intro s a s' h
  simp only [SEL4.setCTE, setObject, updateObject, updateCTE] at h
  split at h
  · cases h
    rename_i ps hps
    split at hps
    · rename_i c0 hc
      split at hps <;> cases hps
      exact insert_other s _ _ _ hc (by simp) (by simp)
    · cases ht : lookupTCB (tcbOfSlot p.fromPPtr) s.ksPSpace with
      | none => simp [ht] at hps
      | some t =>
        simp only [ht, Option.bind_some, Option.map_eq_some_iff] at hps
        obtain ⟨t', ht', hps⟩ := hps
        subst hps
        have := insert_tcb s ⟨tcbOfSlot p.fromPPtr⟩ t t' ht
        have hst : t'.tcbState = t.tcbState := by
          unfold setTcbSlot at ht'
          repeat' split at ht'
          all_goals simp at ht'
          all_goals subst ht'; rfl
        refine ⟨?_, this.2⟩
        rw [this.1]
        funext u
        split
        · rename_i hu; rw [hu, hst]; simp [stateOf, ht]
        · rfl
  · cases h

theorem Frame.setNotification (p : PPtr .Notification) (n : Notification) : Frame (SEL4.setNotification p n) := by
  constructor
  intro s a s' h
  simp only [SEL4.setNotification, setObject, updateObject, lookupNotification] at h
  split at h
  · cases h
    rename_i ps hps
    rw [Option.map_eq_some_iff] at hps
    obtain ⟨n0, hn, hps⟩ := hps
    subst hps
    split at hn
    · rename_i n1 hc; exact insert_other s _ _ _ hc (by simp) (by simp)
    · cases hn
  · cases h

theorem setEndpoint_wp (p : PPtr .Endpoint) (e : Endpoint) (P : Unit → KernelState → Prop) (s : KernelState)
    (h : ∀ s', stateOf s' = stateOf s → epOf s' = (fun q => if q = p then some e else epOf s q) → P () s') :
    wp (setEndpoint p e) P s := by
  intro a s' hb
  simp only [setEndpoint, setObject, updateObject] at hb
  cases he : lookupEndpoint p.fromPPtr s.ksPSpace with
  | none => simp [he] at hb
  | some e0 =>
    simp only [he, Option.map_some] at hb
    cases hb
    obtain ⟨h1, h2⟩ := lookupEndpoint_some _ _ _ he
    apply h
    · funext u
      simp only [stateOf, lookupTCB_insert]
      split
      · rename_i hu; rw [hu]; unfold lookupTCB; rw [h1]
      · rfl
    · funext q
      simp only [epOf, lookupEndpoint_insert, h2, ite_true]
      by_cases hq : q = p
      · simp [hq]
      · have : q.fromPPtr ≠ p.fromPPtr := fun e => hq (by cases q; cases p; simp_all)
        simp [hq, this]

theorem getObject_wp {o : Obj} {α : Type} [PSpaceStorable o α] (p : PPtr o) (P : α → KernelState → Prop) (s : KernelState)
    (h : ∀ a, loadObject o p.fromPPtr s.ksPSpace = some a → P a s) : wp (getObject p) P s := by
  intro a s' hb
  rw [getObject_run] at hb
  split at hb <;> cases hb
  exact h _ (by assumption)

theorem getThreadState_wp (p : PPtr .TCB) (P : ThreadState → KernelState → Prop) (s : KernelState)
    (h : ∀ a, stateOf s p = some a → P a s) : wp (getThreadState p) P s := by
  apply wp_bind
  apply getObject_wp
  intro t ht
  exact wp_pure _ _ _ (h _ (by simp [stateOf, show lookupTCB p.fromPPtr s.ksPSpace = some t from ht]))

/-! Frames of the port's functions -/

/-- Applies the rules above until none fits. -/
macro "frame" : tactic => `(tactic| repeat' first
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

theorem frame_kassert (p : Bool) (e : String) : Frame (kassert p e) := by unfold kassert; frame
theorem frame_threadGet {α : Type} (f : TCB → α) (p : PPtr .TCB) : Frame (threadGet f p) := by unfold threadGet; frame
theorem frame_asUser {α : Type} (p : PPtr .TCB) (f : UserMonad α) : Frame (asUser p f) := by
  unfold asUser threadGet; frame

end SEL4
