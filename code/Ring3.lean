-- SPDX-License-Identifier: GPL-2.0-only
import Rep
import Blind
/-! # Ring 3 and the rounds of `sys`
nano's `box_safe` is about Kraken's x86-64 with page tables that lie in the memory: whatever code runs, for any number of steps, only the output and the work of the box change. Here: the four processes of the sandbox are such boxes, and so a run in ring 3 does what `Obey` (proofs/Rounds.lean) says for record 9. That the page tables are there and that nano's program said yes to the places is no assumption: `Right`, which proofs/Never.lean has at each record 9.
What stays assumed: that ring.S brings the processor into ring 3 with these tables and back, and changes only the context; all that nano's Testing/programs/drivers/README.md says about `walk` and Kraken. -/
namespace Box.X64
/-- `boxtables` says yes only to good places -/
theorem places_good {R B j : Nat} (hj : j < 4) (hR : R + 0x12000000 < 2 ^ 64) (hB : B < 2 ^ 64) (l : (Sys.tb R B j).length = 16384) : ((Sys.pl R B j).Small) ∧ ((Sys.pl R B j).Good) := by
  have s : (Sys.pl R B j).Small := by simp only [Sys.pl, Places.Small, Sys.MEM, Sys.TAB]; omega
  rw [Sys.tb_eq] at l; exact ⟨s, (box_checked _ s).1.1 l⟩
/-- **record 9 keeps to `Obey`, whatever code runs in ring 3, for as long as it likes**: the memory of `sys` lies at its real address; the run changes it by what ring 3 does (`Walk`: steps of Kraken, and rounds of those with `rep`, from `p` to `q`), and by the context at `a` -/
theorem obeys {a b c' : Nat} (fetch : Fetch) (p q : Box.X64.Sys) (s t : Sys.State)
    (way : ∀ (j : Nat), j < 4 → b = Sys.TAB j → Walk (_root_.Sys.real s.mem + b) fetch p q)
    (before : ∀ (i : Nat), i < 0x12000000 → s.mem i = p.real (_root_.Sys.real s.mem + i))
    (after : ∀ (j : Nat), j < 4 → b = Sys.TAB j → ∀ (i : Nat), i < 0x12000000 → (i < a ∨ a + 1024 ≤ i) → t.mem i = q.real (_root_.Sys.real s.mem + i))
    (beyond : ∀ (i : Nat), 0x12000000 ≤ i → t.mem i = s.mem i) (disks : t.disk = s.disk) (next : t.next = s.next) : Sys.Obey 9 a b c' s t := by
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, disks, next, fun j hj e ⟨r1, r2, r3, _⟩ i h1 h2 => ?_⟩)))))))))))
  by_cases w : i < 0x12000000
  · obtain ⟨hs, hg⟩ := places_good hj r1 (Sys.n8_lt _ _) r2
    rw [after j hj e i w h1, before i w]
    refine walk_safe (p := Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) hs hg (e ▸ way j hj e) (fun k hk => ?_) _ ?_
    · rw [← Sys.tb_eq, ← r3 k hk, before _ (by unfold Sys.TAB; omega), ← Nat.add_assoc]; rfl
    · unfold Writable Sys.pl; dsimp only; omega
  · exact beyond i (by omega)
/-- **two runs in ring 3 with the same memory of the sandbox go the same way**, whatever else is in the two machines (also the firmware's memory, where blocks may lie that nobody may read): record 9 keeps to `Twin` of proofs/Blind.lean. The same choices, steps and rounds (`part`). From nano's `step_alike`. Assumed: the registers come from the context and go into it (`into`, `out`), and `fetch` and `c`, all that the processor may choose, are the same in both -/
theorem twins {a b c' : Nat} (fetch : Fetch) (c : Nat → Choice) (n k : Nat) (p p' q q' : Box.X64.Sys) (s s' t t' : Sys.State)
    (way : part (_root_.Sys.real s.mem + b) fetch c n k p = some q) (way' : part (_root_.Sys.real s'.mem + b) fetch c n k p' = some q')
    (into : s.mem = s'.mem → (p.cpu = p'.cpu) ∧ (p.pc = p'.pc))
    (before : ∀ (i : Nat), i < 0x12000000 → s.mem i = p.real (_root_.Sys.real s.mem + i)) (before' : ∀ (i : Nat), i < 0x12000000 → s'.mem i = p'.real (_root_.Sys.real s'.mem + i))
    (after : ∀ (i : Nat), i < 0x12000000 → (i < a ∨ a + 1024 ≤ i) → t.mem i = q.real (_root_.Sys.real s.mem + i)) (after' : ∀ (i : Nat), i < 0x12000000 → (i < a ∨ a + 1024 ≤ i) → t'.mem i = q'.real (_root_.Sys.real s'.mem + i))
    (out : q.cpu = q'.cpu → q.pc = q'.pc → ∀ (i : Nat), (a ≤ i ∧ i < a + 1024) → t.mem i = t'.mem i)
    (beyond : ∀ (i : Nat), 0x12000000 ≤ i → t.mem i = s.mem i) (beyond' : ∀ (i : Nat), 0x12000000 ≤ i → t'.mem i = s'.mem i) (disks : t.disk = s.disk) (disks' : t'.disk = s'.disk) (next : t.next = s.next) (next' : t'.next = s'.next) : Sys.Twin 9 a b c' s s' t t' := by
  intro m k _ w; obtain ⟨j, hj, e, r1, r2, r3, _⟩ := w rfl
  refine ⟨?_, by rw [next, next', k], fun d q h => by rw [disks, disks']; exact h⟩
  obtain ⟨hs, hg⟩ := places_good hj r1 (Sys.n8_lt _ _) r2; obtain ⟨e1, e2⟩ := into m; rw [← m] at before' after' beyond'
  have load : ∀ (z : Box.X64.Sys), (∀ (i : Nat), i < 0x12000000 → s.mem i = z.real (_root_.Sys.real s.mem + i)) → Loaded (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) z.real := by
    intro z h q hq; rw [← Sys.tb_eq, ← r3 q hq, h _ (by unfold Sys.TAB; omega), ← Nat.add_assoc]; rfl
  have al : Alike (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) p p' := by
    refine ⟨e1, e2, fun q hq => ?_, load p before, load p' before'⟩
    unfold Mine Sys.pl at hq; dsimp only at hq
    obtain ⟨i, rfl, hi⟩ : ∃ i, q = _root_.Sys.real s.mem + i ∧ i < 0x12000000 := ⟨q - _root_.Sys.real s.mem, by unfold Sys.MEM at hq; omega, by unfold Sys.MEM at hq; omega⟩
    rw [← before i hi, ← before' i hi]
  rw [e] at way way'; rw [← m] at way'
  obtain ⟨q2, w2, f⟩ := part_alike (p := Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) hs hg al way
  cases Option.some.inj (w2.symm.trans way')
  funext i
  by_cases r : i < 0x12000000
  · by_cases o : a ≤ i ∧ i < a + 1024
    · exact out f.cpu f.pc i o
    · rw [after i r (by omega), after' i r (by omega)]
      by_cases mine : Mine (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) (_root_.Sys.real s.mem + i)
      · exact f.real _ mine
      · have nw : ¬ Writable (Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) (_root_.Sys.real s.mem + i) := by
          intro w; apply mine; unfold Writable Sys.pl at w; unfold Mine Sys.pl; dsimp only at w ⊢; omega
        have x1 := walk_safe (p := Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) hs hg (part_walk way) (load p before) _ nw
        have x2 := walk_safe (p := Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) hs hg (part_walk way') (load p' before') _ nw
        exact x1.trans (((before i r).symm.trans (before' i r)).trans x2.symm)
  · rw [beyond i (by omega), beyond' i (by omega)]
end Box.X64
