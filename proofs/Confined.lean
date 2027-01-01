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
theorem may_part (l k : List Space) (b : Nat) (h : part l k) (m : may l b) : may k b := by
  obtain ⟨s, hs, h1, h2⟩ := m; obtain ⟨t, ht, i1, i2⟩ := h s hs; exact ⟨t, ht, by omega, by omega⟩
theorem part_trans (l k j : List Space) (h : part l k) (i : part k j) : part l j := by
  intro s hs; obtain ⟨t, ht, a, b⟩ := h s hs; obtain ⟨u, hu, c, d⟩ := i t ht; exact ⟨u, hu, by omega, by omega⟩
theorem part_self (l : List Space) : part l l := fun s hs => ⟨s, hs, Nat.le_refl _, Nat.le_refl _⟩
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
        · rw [List.mem_singleton.mp g]; exact ⟨part_trans _ _ _ hq.1 hm.1, part_trans _ _ _ hq.2 hm.2⟩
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
/-- two worlds that differ only in blocks that `r` may not read: the same answer, and they stay so -/
theorem same (u w : World) (who : Nat) (a : Ask) (r : Rights) (h : All w r) (hp : u.procs = w.procs) (hd : ∀ b, may r.read b → u.disk b = w.disk b) :
    ((serve u who a).2 = (serve w who a).2) ∧ ((serve u who a).1.procs = (serve w who a).1.procs) ∧ (∀ b, may r.read b → (serve u who a).1.disk b = (serve w who a).1.disk b) := by
  unfold serve; rw [hp]; split
  · exact ⟨rfl, hp, hd⟩
  · rename_i o ho; have hm := h o (List.mem_of_getElem? ho)
    cases a with
    | read b => dsimp only; split
                · rename_i m; rw [hd b (may_part _ _ b hm.1 m)]; exact ⟨rfl, hp, hd⟩
                · exact ⟨rfl, hp, hd⟩
    | write b x => dsimp only; split
                   · refine ⟨rfl, rfl, fun c hc => ?_⟩; dsimp only; split
                     · rfl
                     · exact hd c hc
                   · exact ⟨rfl, hp, hd⟩
    | start q => dsimp only; split
                 · exact ⟨rfl, rfl, hd⟩
                 · exact ⟨rfl, hp, hd⟩
    | flush => dsimp only; split <;> exact ⟨rfl, hp, hd⟩
/-- **nothing that a program learns depends on a block that it may not read** -/
theorem nothing_leaks (p : Program) (r : Rights) (n : Nat) : ∀ (u w : World) (l : List Answer), All w r → u.procs = w.procs → (∀ b, may r.read b → u.disk b = w.disk b) → (play p n u l).2 = (play p n w l).2 := by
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
theorem claim : Claim := by
  intro w r p n hs; refine ⟨?_, fun b hb => ?_, fun u hd => nothing_leaks p r n _ _ _ (alone w r) rfl hd⟩
  · unfold command; split
    · exact ⟨rfl, limit_kept p r n _ _ (alone w r)⟩
    · exact ⟨hs, rfl⟩
  · unfold command; split
    · exact never_written p r b hb n _ _ (alone w r)
    · rfl
/-- **a block outside of the limits never changes: any commands, any programs, one after the other; also over restarts, since the limits are on the disk, outside of themselves** -/
theorem never_beyond_the_limits (l : List (Rights × Program × Nat)) : ∀ (w : World), Safe w → ∀ (b : Nat), ¬ may w.limit.write b → (l.foldl (fun w c => command w c.1 c.2.1 c.2.2) w).disk b = w.disk b := by
  induction l with
  | nil => intros; rfl
  | cons c l ih =>
    intro w hs b hb; obtain ⟨r, p, n⟩ := c; obtain ⟨⟨s, e⟩, k, _⟩ := claim w r p n hs
    rw [List.foldl_cons]; dsimp only; rw [ih _ s b (by rw [e]; exact hb)]
    by_cases q : r.within w.limit
    · exact k b fun m => hb (may_part _ _ b q.2 m)
    · unfold command; rw [if_neg q]
end Sandbox
