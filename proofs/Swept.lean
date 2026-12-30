-- SPDX-License-Identifier: GPL-2.0-only
import Onward
/-! # The third point: at the prompt nothing is left of a command
`prompt_blank`, and with it `End` (Alone.lean) and `blind` (Blind.lean): when a command has ended, in whatever way, then at the prompt all of the memory of `sys` and of the four processes is 0, but for what stands in `Stays`: what the start has found out, the limits, the page tables, and the text of the prompt itself. So the next command, and whoever types it, finds nothing of this one but what lies on the disk.
The disk is not in it, and may differ: what a program was allowed to write stays (`never` in Onward.lean says what cannot have changed). The letters on the screen stay, too. -/
namespace Sys
open Sandbox (Space Rights)
/-- the places that are not 0 at the prompt, or may not be: the input of the next round (a copy of the cells), the text that was printed last (the prompt), the cells 0 to 2, 4 to 10 and 23 to 29, what the base has said about the disks, the limits, the page tables, the end piece for programs of nano -/
def Stays (m : Mem) (i : Nat) : Prop := (i < 512) ∨ (0x200000 ≤ i ∧ i < 0x200000 + n8 m (CEL + 8)) ∨ (0x1200000 ≤ i ∧ i < 0x1200018) ∨ (0x1200020 ≤ i ∧ i < 0x1200058) ∨ (0x12000B8 ≤ i ∧ i < 0x12000F0) ∨ (0x1200200 ≤ i ∧ i < 0x1308000) ∨ (0x1338110 ≤ i ∧ i < 0x1400000)
def Blank (m : Mem) : Prop := ∀ (i : Nat), i < 0x12000000 → ¬ Stays m i → m i = 0
section
variable {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {P : Mem → Prop}
theorem zero_other {S : Nat → Prop} {a n : Nat} (h : ∀ i, S i → (i < a ∨ a + n ≤ i)) : Still (Zero S) a n := fun m m' e z i hi => by rw [e i (h i hi)]; exact z i hi
theorem blank_same {m m' : Mem} (h : ∀ i, 512 ≤ i → (i < 0x1200000 ∨ (0x1200008 ≤ i ∧ i < 0x1200010) ∨ 0x1200018 ≤ i) → (i < 0x1200020 ∨ 0x1200028 ≤ i) → m' i = m i) (b : Blank m) : Blank m' := by
  have e : n8 m' (CEL + 8) = n8 m (CEL + 8) := n8_same fun i h1 h2 => h i (by unfold CEL at h1; omega) (by unfold CEL at h1 h2; omega) (by unfold CEL at h2; omega)
  intro i hi n; have n' : ¬ Stays m i := by unfold Stays at n ⊢; rw [e] at n; exact n
  rw [h i (by unfold Stays at n; omega) (by unfold Stays at n; omega) (by unfold Stays at n; omega)]; exact b i hi n'
/-- **at each prompt** -/
theorem prompt_blank (h : After o s (I E L D d P)) : After (prompt x o) s (fun t => (n8 t.mem (CEL + 32) = 3) ∧ (Blank t.mem)) := by
  let S : Nat → Prop := fun i => (512 ≤ i) ∧ (Swept i)
  have h1 : After (pk x 8 0 (pk x 0 1 (clean x o))) s (I E L D d (Zero S)) :=
    pk_a (pk_a (weak (clean_a h) fun m z i hi => z i hi.2) (by num_) (zero_other fun i hi => Or.inr (show 0 + 8 ≤ i by have := hi.1; omega))) (by num_) (zero_other fun i hi => Or.inr (show 8 + 8 ≤ i by have := hi.1; omega))
  have h2 : After (run x 1 16 (pk x 8 0 (pk x 0 1 (clean x o)))) s (I E L D d Blank) := fun t ht => by
    refine ⟨(run_a (x := x) (k := 1) (n := 16) (by decide) (any h1) (still_any _ _) t ht).1, ?_⟩; revert t
    refine after_rcd h1 fun t u ⟨_, z⟩ g => ?_; simp [Obey] at g; obtain ⟨_, _, ⟨out, hl, _, h6, h7⟩, h8⟩ := g
    have e : n8 u.mem (CEL + 8) = out.length := n8_poke h6 (by omega)
    intro i hi n; unfold Stays at n; rw [e] at n
    by_cases q : 0x200000 ≤ i ∧ i < 0x1200000
    · have := h7 (i - 0x200000) (by omega) (by omega); rw [show 2097152 + (i - 0x200000) = i by omega] at this; rw [this]; exact z i ⟨by omega, by unfold Swept; omega⟩
    · rw [h8 i (by omega) (by unfold CEL; omega)]; exact z i ⟨by omega, by unfold Swept; omega⟩
  have h3 : After (ce x 12 0 (say x 1 0 10 (clean x o))) s (I E L D d Blank) := fun t ht => by
    refine ⟨(ce_a (x := x) (i := 12) (v := 0) (any (r8_a h2)) (by num_) (still_any _ _) t ht).1, ?_⟩; revert t
    refine after_rcd (r8_a h2) fun t u ⟨_, b⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨_, _, g3, g4⟩ := g
    have e : n8 u.mem (CEL + 8) = n8 t.mem (CEL + 8) := n8_same fun i h1 h2 => g3 i (by unfold CEL at h2; omega)
    intro i hi n; by_cases q : 18874464 ≤ i ∧ i < 18874472
    · have := g4 (i - 18874464) (by omega); rw [show 18874464 + (i - 18874464) = i by omega] at this; rw [this]
    · rw [g3 i (by omega)]; exact b i hi (by unfold Stays at n ⊢; rw [e] at n; exact n)
  have h4 : After (rcd x 5 0 0 0 (ce x 12 0 (say x 1 0 10 (clean x o)))) s (I E L D d Blank) := r5_a h3 fun m m' h b => blank_same (fun i h1 h2 h3 => h i (by unfold CEL; omega)) b
  unfold prompt
  exact after_mono (nxt_s (Z := True) h4 (fun m m' h b => blank_same (fun i h1 _ h3 => h i (by simpa using h1) h3) b) (by decide) (by decide) (fun _ _ _ _ _ => Or.inl rfl) (fun _ => trivial)) fun t h => ⟨h.2.1, h.2.2⟩
end
end Sys
