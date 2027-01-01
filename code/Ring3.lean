-- SPDX-License-Identifier: GPL-2.0-only
import Any
/-! # Ring 3 and the rounds of `sys`
The four processes of the sandbox run behind page tables that lie in the memory. That these are there and that nano's program said yes to the places is no assumption: `Right`, which proofs/Never.lean has at each record 9. Here: whatever code a process runs, with any instructions, a run in ring 3 does what `Obey` (proofs/Rounds.lean) says for record 9.
What stays assumed: `Keeps` of the processor (Any.lean; for Kraken's instructions it is proved); `Passes`: that around.S brings the processor into ring 3 with these tables and back, and changes only the context; and what nano's Testing/programs/drivers/README.md says about `walk`. -/
namespace Box.X64
/-- `boxtables` says yes only to good places -/
theorem places_good {R B j : Nat} (hj : j < 4) (hR : R + 0x12000000 < 2 ^ 64) (hB : B < 2 ^ 64) (l : (Sys.tb R B j).length = 16384) : ((Sys.pl R B j).Small) ∧ ((Sys.pl R B j).Good) := by
  have s : (Sys.pl R B j).Small := by simp only [Sys.pl, Places.Small, Sys.MEM, Sys.TAB]; omega
  rw [Sys.tb_eq] at l; exact ⟨s, (box_checked _ s).1.1 l⟩
/-- **what record 9 is for process `j`**, with any processor `P`: around.S lets it make `n` instructions, from the machine `p` to `q`, with the page tables of the process; the memory of `sys` changes as they change it, and in the context (1024 bytes at `PRC j`) around.S writes; nothing else changes. Of the registers nothing is said here -/
structure Passes {U X : Type _} (P : Processor U X) (j : Nat) (x : Nat → X) (n : Nat) (p q : Around U) (s t : _root_.Sys.State) : Prop where
  before : ∀ (i : Nat), i < 0x12000000 → s.mem i = p.real (_root_.Sys.real s.mem + i)
  steps : many P (_root_.Sys.real s.mem + Sys.TAB j) x n p = some q
  after : ∀ (i : Nat), i < 0x12000000 → (i < Sys.PRC j ∨ Sys.PRC j + 1024 ≤ i) → t.mem i = q.real (_root_.Sys.real s.mem + i)
  beyond : ∀ (i : Nat), 0x12000000 ≤ i → t.mem i = s.mem i
  disk : t.disk = s.disk
  next : t.next = s.next
variable {U X : Type _} {P : Processor U X}
/-- the page tables that `sys` has made lie in the real memory -/
theorem Passes.loaded {j : Nat} {x : Nat → X} {n : Nat} {p q : Around U} {s t : _root_.Sys.State} (h : Passes P j x n p q s t) (hj : j < 4) (R : Sys.Right s.mem j) : Loaded (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) p.real := fun k hk => by
  rw [← Sys.tb_eq, ← R.2.2.1 k hk, h.before _ (by unfold Sys.TAB; omega), ← Nat.add_assoc]; rfl
/-- **record 9 keeps to `Obey`, whatever code runs in ring 3, for as long as it likes, whatever its instructions compute** -/
theorem obeys (k : Keeps P) {j c' : Nat} (hj : j < 4) {x : Nat → X} {n : Nat} {p q : Around U} {s t : _root_.Sys.State} (h : Passes P j x n p q s t) : Sys.Obey 9 (Sys.PRC j) (Sys.TAB j) c' s t := by
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.disk, h.next, fun j' hj' e R i h1 h2 => ?_⟩)))))))))))
  obtain rfl : j = j' := by unfold Sys.TAB at e; omega
  by_cases w : i < 0x12000000
  · obtain ⟨hs, hg⟩ := places_good hj R.1 (Sys.n8_lt _ _) R.2.1
    rw [h.after i w h1, h.before i w]
    refine any_safe (p := Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) hs hg k (h.loaded hj R) h.steps _ ?_
    unfold Writable Sys.pl; dsimp only; omega
  · exact h.beyond i (by omega)
/-- **two runs in ring 3 with the same memory of the sandbox go the same way**, whatever else is in the two machines (also the firmware's memory, where blocks may lie that nobody may read): record 9 keeps to `Twin` of proofs/Blind.lean. Assumed: around.S makes the state from the context (`load`) and the context from the state (`save`), the same way in both; and what comes from outside (`x`: the time, random numbers, when an interrupt comes: `n`) is the same in both -/
theorem twins (k : Keeps P) {j c' : Nat} (hj : j < 4) {x : Nat → X} {n : Nat} {p p' q q' : Around U} {s s' t t' : _root_.Sys.State} (load : (Nat → UInt8) → U) (save : U → Nat → UInt8) (h : Passes P j x n p q s t) (h' : Passes P j x n p' q' s' t')
    (into : p.user = load fun i => s.mem (Sys.PRC j + i)) (into' : p'.user = load fun i => s'.mem (Sys.PRC j + i))
    (out : ∀ (i : Nat), i < 1024 → t.mem (Sys.PRC j + i) = save q.user i) (out' : ∀ (i : Nat), i < 1024 → t'.mem (Sys.PRC j + i) = save q'.user i) : Sys.Twin 9 (Sys.PRC j) (Sys.TAB j) c' s s' t t' := by
  intro m e _ w; obtain ⟨j', hj', e', R⟩ := w rfl; obtain rfl : j = j' := by unfold Sys.TAB at e'; omega
  refine ⟨?_, by rw [h.next, h'.next, e], fun d b y => by rw [h.disk, h'.disk]; exact y⟩
  have R' : Sys.Right s'.mem j := by rw [← m]; exact R
  have l := h.loaded hj R; have l' := h'.loaded hj R'; have b := h.before; have b' := h'.before; have a := h.after; have a' := h'.after; have st := h.steps; have st' := h'.steps; have y := h'.beyond
  rw [← m] at into' l' b' a' st' y
  obtain ⟨hs, hg⟩ := places_good hj R.1 (Sys.n8_lt _ _) R.2.1
  have lie : ∀ (q : Nat), Mine (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) q → ∃ (i : Nat), (q = _root_.Sys.real s.mem + i) ∧ (i < 0x12000000) := fun q hq => by
    unfold Mine Sys.pl Sys.MEM at hq; dsimp only at hq; exact ⟨q - _root_.Sys.real s.mem, by omega, by omega⟩
  have al : Akin (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) p p' := ⟨into.trans into'.symm, fun q hq => by obtain ⟨i, rfl, hi⟩ := lie q hq; rw [← b i hi, ← b' i hi], l, l'⟩
  obtain ⟨q2, s2, f⟩ := any_blind hs hg k al st
  cases Option.some.inj (s2.symm.trans st'); funext i
  by_cases r : i < 0x12000000
  · by_cases o : Sys.PRC j ≤ i ∧ i < Sys.PRC j + 1024
    · have e1 := out (i - Sys.PRC j) (by omega); have e2 := out' (i - Sys.PRC j) (by omega)
      rw [show Sys.PRC j + (i - Sys.PRC j) = i by omega] at e1 e2; rw [e1, e2, f.user]
    · rw [a i r (by omega), a' i r (by omega)]
      by_cases mine : Mine (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) (_root_.Sys.real s.mem + i)
      · exact f.real _ mine
      · have nw : ¬ Writable (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) (_root_.Sys.real s.mem + i) := fun w => mine (by unfold Writable Sys.pl at w; unfold Mine Sys.pl; dsimp only at w ⊢; omega)
        rw [any_safe hs hg k l st _ nw, any_safe hs hg k l' st' _ nw, ← b i r, ← b' i r]
  · rw [h.beyond i (by omega), y i (by omega)]
end Box.X64
