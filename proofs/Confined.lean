-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
import Sandbox
/-! # Theorems about spec/Sandbox.lean alone: what follows from the rules, whatever the processes ask -/
namespace Sandbox
theorem changed_only_if_allowed (w : World) (who : Nat) (a : Ask) (b : Nat) (h : (serve w who a).1.disk b ≠ w.disk b) : ∃ r, (w.procs[who]? = some r) ∧ (may r.write b) := by
  unfold serve at h; split at h
  · exact absurd rfl h
  · rename_i r hr
    split at h
    · split at h <;> exact absurd rfl h
    · split at h
      · rename_i c x hc; by_cases e : b = c
        · exact ⟨r, hr, e ▸ hc⟩
        · simp [e] at h
      · exact absurd rfl h
    · split at h <;> exact absurd rfl h
    · split at h <;> exact absurd rfl h
    · split at h
      · split at h <;> exact absurd rfl h
      · exact absurd rfl h
    · split at h <;> exact absurd rfl h
theorem may_part (l k : List Space) (b : Nat) (h : part l k) (m : may l b) : may k b := by
  obtain ⟨s, hs, h1, h2⟩ := m; obtain ⟨t, ht, i1, i2⟩ := h s hs; exact ⟨t, ht, by omega, by omega⟩
theorem part_trans (l k j : List Space) (h : part l k) (i : part k j) : part l j := by
  intro s hs; obtain ⟨t, ht, a, b⟩ := h s hs; obtain ⟨u, hu, c, d⟩ := i t ht; exact ⟨u, hu, by omega, by omega⟩
theorem part_self (l : List Space) : part l l := fun s hs => ⟨s, hs, Nat.le_refl _, Nat.le_refl _⟩
theorem nothing_part {q r : Rights} (h : q.nothing) : q.partOf r := by
  obtain ⟨a, b, c, d, _⟩ := h; unfold Rights.partOf Rights.within part; rw [a, b, c, d]; simp
/-- all processes have rights within `r` -/
def All (w : World) (r : Rights) : Prop := ∀ q ∈ w.procs, q.within r
/-- no answer of the system gives a right that was not there, nor changes the limits -/
theorem serve_all (w : World) (who : Nat) (a : Ask) (r : Rights) (h : All w r) : (All (serve w who a).1 r) ∧ ((serve w who a).1.limit = w.limit) := by
  unfold serve; split
  · exact ⟨h, rfl⟩
  · rename_i o ho; have hm := h o (List.mem_of_getElem? ho)
    split
    · split <;> exact ⟨h, rfl⟩
    · split <;> exact ⟨h, rfl⟩
    · split
      · rename_i q hq; refine ⟨fun q' h' => ?_, rfl⟩; rcases List.mem_append.mp h' with g | g
        · exact h q' g
        · rw [List.mem_singleton.mp g]; rcases hq with hq | hq
          · exact ⟨part_trans _ _ _ hq.2.1.1 hm.1, part_trans _ _ _ hq.2.1.2 hm.2⟩
          · exact (nothing_part hq).1
      · exact ⟨h, rfl⟩
    · split <;> exact ⟨h, rfl⟩
    · split
      · split <;> exact ⟨h, rfl⟩
      · exact ⟨h, rfl⟩
    · split <;> exact ⟨h, rfl⟩
/-- **a block outside of what was given is never written, whatever is asked** -/
theorem never_written (p : Program) (r : Rights) (b : Nat) (hb : ¬ may r.write b) (n : Nat) : ∀ (w : World) (l : List Answer), All w r → (play p n w l).1.disk b = w.disk b := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro w l h; unfold play; split
    · rfl
    · rename_i who a _; refine (ih (serve w who a).1 (l ++ [(serve w who a).2]) (serve_all w who a r h).1).trans ?_
      exact Classical.byContradiction fun e => let ⟨q, hq, m⟩ := changed_only_if_allowed w who a b e; hb (may_part _ _ b (h q (List.mem_of_getElem? hq)).2 m)
/-- what both worlds have in common beside the blocks: the processes, what the waits answer, the size of the rectangle -/
def Shared (u w : World) : Prop := (u.procs = w.procs) ∧ (u.events = w.events) ∧ (u.rows = w.rows) ∧ (u.cols = w.cols)
/-- two worlds that differ only in blocks that `r` may not read: the same answer, and they stay so -/
theorem same (u w : World) (who : Nat) (a : Ask) (r : Rights) (h : All w r) (hs : Shared u w) (hd : ∀ b, may r.read b → u.disk b = w.disk b) :
    ((serve u who a).2 = (serve w who a).2) ∧ (Shared (serve u who a).1 (serve w who a).1) ∧ (∀ b, may r.read b → (serve u who a).1.disk b = (serve w who a).1.disk b) := by
  obtain ⟨hp, he, hr, hc⟩ := id hs
  unfold serve; rw [hp]; split
  · exact ⟨rfl, hs, hd⟩
  · rename_i o ho; have hm := h o (List.mem_of_getElem? ho)
    cases a with
    | read b => dsimp only; split
                · rename_i m; rw [hd b (may_part _ _ b hm.1 m)]; exact ⟨rfl, hs, hd⟩
                · exact ⟨rfl, hs, hd⟩
    | write b x => dsimp only; split
                   · refine ⟨rfl, ⟨rfl, he, hr, hc⟩, fun c hb => ?_⟩; dsimp only; split
                     · rfl
                     · exact hd c hb
                   · exact ⟨rfl, hs, hd⟩
    | start q => dsimp only; split
                 · exact ⟨rfl, ⟨rfl, he, hr, hc⟩, hd⟩
                 · exact ⟨rfl, hs, hd⟩
    | flush => dsimp only; split <;> exact ⟨rfl, hs, hd⟩
    | wait ms => dsimp only; rw [he]; split
                 · split
                   · exact ⟨rfl, ⟨rfl, rfl, hr, hc⟩, hd⟩
                   · exact ⟨rfl, ⟨rfl, rfl, hr, hc⟩, hd⟩
                   · exact ⟨rfl, hs, hd⟩
                 · exact ⟨rfl, hs, hd⟩
    | «show» row col colour letters => dsimp only; rw [hr, hc]; split
                                       · exact ⟨rfl, ⟨rfl, he, rfl, rfl⟩, hd⟩
                                       · exact ⟨rfl, hs, hd⟩
/-- **nothing that a program learns depends on a block that it may not read** -/
theorem nothing_leaks (p : Program) (r : Rights) (n : Nat) : ∀ (u w : World) (l : List Answer), All w r → Shared u w → (∀ b, may r.read b → u.disk b = w.disk b) → (play p n u l).2 = (play p n w l).2 := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro u w l h hp hd; unfold play; split
    · rfl
    · rename_i who a _; obtain ⟨e, f, g⟩ := same u w who a r h hp hd; rw [e]; exact ih _ _ _ (serve_all w who a r h).1 f g
theorem alone (w : World) (r : Rights) : All { w with procs := [r] } r := fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨part_self _, part_self _⟩
theorem limit_kept (p : Program) (r : Rights) (n : Nat) : ∀ (w : World) (l : List Answer), All w r → (play p n w l).1.limit = w.limit := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro w l h; unfold play; split
    · rfl
    · rename_i who a _; obtain ⟨g, e⟩ := serve_all w who a r h; exact (ih _ _ g).trans e
/-- one request: no process more, or one more that may be started -/
theorem started (w : World) (who : Nat) (a : Ask) : ((serve w who a).1.procs = w.procs) ∨ (∃ (r q : Rights), (r ∈ w.procs) ∧ (((r.share = true) ∧ (q.partOf r)) ∨ (q.nothing)) ∧ ((serve w who a).1.procs = w.procs ++ [q])) := by
  unfold serve; split
  · exact .inl rfl
  · rename_i r hr; split
    · split <;> exact .inl rfl
    · split <;> exact .inl rfl
    · split
      · rename_i q g; exact .inr ⟨r, q, List.mem_of_getElem? hr, g, rfl⟩
      · exact .inl rfl
    · split <;> exact .inl rfl
    · split
      · split <;> exact .inl rfl
      · exact .inl rfl
    · split <;> exact .inl rfl
/-- **without `share:` nobody gets a right from the program that was typed**, nor from anyone that it has started -/
theorem bare (p : Program) (r : Rights) (hr : r.share = false) (n : Nat) : ∀ (w : World) (l : List Answer) (t : List Rights), w.procs = r :: t → (∀ q ∈ t, q.nothing) → ∀ q ∈ (play p n w l).1.procs.drop 1, q.nothing := by
  induction n with
  | zero => intro w l t e h; unfold play; rw [e]; exact h
  | succ n ih =>
    intro w l t e h; unfold play; split
    · rw [e]; exact h
    · rename_i who a _
      rcases started w who a with e' | ⟨o, q, ho, ok, e'⟩
      · exact ih _ _ t (e'.trans e) h
      · refine ih _ _ (t ++ [q]) (by rw [e', e]; rfl) fun q' h' => ?_
        rcases List.mem_append.mp h' with g | g
        · exact h q' g
        · rw [List.mem_singleton.mp g]; rcases ok with ok | ok
          · rw [e] at ho; have no : o.share = false := by
              rcases List.mem_cons.mp ho with c | c
              · rw [c]; exact hr
              · exact (h o c).2.2.2.2
            rw [no] at ok; cases ok.1
          · exact ok
theorem claim : Claim := by
  intro w r p n hs; refine ⟨?_, fun b hb => ?_, fun hr => bare p r hr n _ _ [] rfl (fun _ h => by cases h), fun u he hr hc hd => nothing_leaks p r n _ _ _ (alone w r) ⟨rfl, he, hr, hc⟩ hd⟩
  · unfold command; split
    · exact ⟨⟨rfl, rfl⟩, limit_kept p r n _ _ (alone w r)⟩
    · exact ⟨hs, rfl⟩
  · unfold command; split
    · exact never_written p r b hb n _ _ (alone w r)
    · rfl
/-- **a key is the answer to a wait only, and only for a process with `keys:`** -/
theorem key_asked {w : World} {who : Nat} {a : Ask} {k : Nat} (h : (serve w who a).2 = .key k) : (∃ r, (w.procs[who]? = some r) ∧ (r.keys = true)) ∧ (∃ ms, (a = .wait ms) ∧ (ms ≤ 10000)) := by
  unfold serve at h; split at h
  · cases h
  · rename_i r hr; split at h
    · split at h <;> exact absurd h (by simp)
    · split at h <;> exact absurd h (by simp)
    · split at h <;> exact absurd h (by simp)
    · split at h <;> exact absurd h (by simp)
    · split at h
      · rename_i ms q; exact ⟨⟨r, hr, q.1⟩, ms, rfl, q.2⟩
      · exact absurd h (by simp)
    · split at h
      · dsimp only at h; split at h <;> exact absurd h (by simp)
      · exact absurd h (by simp)
/-- **who has the keys or the screen has them from the line that was typed**: what a process starts has no more than the process -/
theorem from_the_line (p : Program) (r : Rights) (n : Nat) : ∀ (w : World) (l : List Answer), (∀ q ∈ w.procs, q.partOf r) → ∀ q ∈ (play p n w l).1.procs, q.partOf r := by
  induction n with
  | zero => intro w l h; exact h
  | succ n ih =>
    intro w l h; unfold play; split
    · exact h
    · rename_i who a _; refine ih _ _ ?_
      rcases started w who a with e | ⟨o, q, ho, ok, e⟩
      · rw [e]; exact h
      · rw [e]; intro q' h'; rcases List.mem_append.mp h' with g | g
        · exact h q' g
        · rw [List.mem_singleton.mp g]; have hm := h o ho; rcases ok with ok | ok
          · exact ⟨⟨part_trans _ _ _ ok.2.1.1 hm.1.1, part_trans _ _ _ ok.2.1.2 hm.1.2⟩, fun k => hm.2.1 (ok.2.2.1 k), fun k => hm.2.2 (ok.2.2.2 k)⟩
          · exact nothing_part ok
/-- **a block outside of the limits never changes: any commands, any programs, one after the other; also over restarts, since the limits are on the disk, outside of themselves** -/
theorem never_beyond_the_limits (l : List (Rights × Program × Nat)) : ∀ (w : World), Safe w → ∀ (b : Nat), ¬ may w.limit.write b → (l.foldl (fun w c => command w c.1 c.2.1 c.2.2) w).disk b = w.disk b := by
  induction l with
  | nil => intros; rfl
  | cons c l ih =>
    intro w hs b hb; obtain ⟨r, p, n⟩ := c; obtain ⟨⟨s, e⟩, k, _, _⟩ := claim w r p n hs
    rw [List.foldl_cons]; dsimp only; rw [ih _ s b (by rw [e]; exact hb)]
    by_cases q : r.within w.limit
    · exact k b fun m => hb (may_part _ _ b q.2 m)
    · unfold command; rw [if_neg q]
end Sandbox
