-- SPDX-License-Identifier: GPL-2.0-only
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
theorem may_part (l k : List Space) (b : Nat) (h : part l k) (m : may l b) : may k b := by
  obtain ⟨s, hs, h1, h2⟩ := m; obtain ⟨t, ht, i1, i2⟩ := h s hs; exact ⟨t, ht, by omega, by omega⟩
/-- no request gives anybody a right to write that nobody had -/
theorem no_new (w : World) (who : Nat) (a : Ask) (b : Nat) (h : ∀ r ∈ w.procs, ¬ may r.write b) : ∀ r ∈ (serve w who a).1.procs, ¬ may r.write b := by
  unfold serve; split
  · exact h
  · rename_i r hr; have hm := h r (List.mem_of_getElem? hr)
    split
    · split <;> exact h
    · split <;> exact h
    · split
      · rename_i q hq; intro r' h'; rcases List.mem_append.mp h' with g | g
        · exact h r' g
        · rw [List.mem_singleton.mp g]; exact fun m => hm (may_part _ _ b hq.2 m)
      · exact h
/-- **a block that nobody may write at the start is never written** -/
theorem never_written (l : List (Nat × Ask)) : ∀ (w : World) (b : Nat), (∀ r ∈ w.procs, ¬ may r.write b) → (run w l).disk b = w.disk b := by
  induction l with
  | nil => intros; rfl
  | cons p l ih =>
    intro w b h; obtain ⟨who, a⟩ := p; rw [run, ih _ b (no_new w who a b h)]
    exact Classical.byContradiction fun e => let ⟨r, hr, m⟩ := changed_only_if_allowed w who a b e; h r (List.mem_of_getElem? hr) m
/-- **the answer says nothing about a block that the process may not read** -/
theorem nothing_leaks (w u : World) (who : Nat) (a : Ask) (r : Rights) (hp : u.procs = w.procs) (hr : w.procs[who]? = some r) (hd : ∀ b, may r.read b → u.disk b = w.disk b) : (serve u who a).2 = (serve w who a).2 := by
  unfold serve; rw [hp, hr]; cases a with
  | read b => dsimp only; split
              · rename_i h; rw [hd b h]
              · rfl
  | write b x => dsimp only; split <;> rfl
  | start q => dsimp only; split <;> rfl
end Sandbox
