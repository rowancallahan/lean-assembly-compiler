-- SPDX-License-Identifier: GPL-2.0-only
import X64
import Never
/-! # Ring 3 and the rounds of `sys`
nano's `box_safe` is about Kraken's x86-64 with page tables that lie in the memory: whatever code runs, for any number of steps, only the output and the work of the box change. Here: the four processes of the sandbox are such boxes, and so a run in ring 3 does what `Obey` (proofs/Rounds.lean) says for record 9. That the page tables are there and that nano's program said yes to the places is no assumption: `Right`, which proofs/Never.lean has at each record 9.
What stays assumed: that ring.S brings the processor into ring 3 with these tables and back, and changes only the context; all that nano's Testing/programs/drivers/README.md says about `walk` and Kraken. -/
namespace Box.X64
/-- `boxtables` says yes only to good places -/
theorem places_good {R B j : Nat} (hj : j < 4) (hR : R + 0x12000000 < 2 ^ 64) (hB : B < 2 ^ 64) (l : (Sys.tb R B j).length = 16384) : ((Sys.pl R B j).Small) ∧ ((Sys.pl R B j).Good) := by
  have s : (Sys.pl R B j).Small := by simp only [Sys.pl, Places.Small, Sys.MEM, Sys.TAB]; omega
  rw [Sys.tb_eq] at l; exact ⟨s, (box_checked _ s).1.1 l⟩
/-- **record 9 keeps to `Obey`, whatever code runs in ring 3, for as long as it likes**: the memory of `sys` lies at its real address; the run changes it by what ring 3 does (`run`, `n` steps, all else that can happen in `fetch` and `c`), and by the context at `a` -/
theorem obeys {a b c' : Nat} (fetch : Fetch) (c : Nat → Choice) (n : Nat) (p : Box.X64.Sys) (s t : Sys.State)
    (before : ∀ (i : Nat), i < 0x12000000 → s.mem i = p.real (_root_.Sys.real s.mem + i))
    (after : ∀ (j : Nat), j < 4 → b = Sys.TAB j → ∀ (i : Nat), i < 0x12000000 → (i < a ∨ a + 1024 ≤ i) → t.mem i = (run (_root_.Sys.real s.mem + b) fetch c n p).real (_root_.Sys.real s.mem + i))
    (beyond : ∀ (i : Nat), 0x12000000 ≤ i → t.mem i = s.mem i) (disks : t.disk = s.disk) (next : t.next = s.next) : Sys.Obey 9 a b c' s t := by
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, disks, next, fun j hj e ⟨r1, r2, r3⟩ i h1 h2 => ?_⟩))))))))
  by_cases q : i < 0x12000000
  · obtain ⟨hs, hg⟩ := places_good hj r1 (Sys.n8_lt _ _) r2
    rw [after j hj e i q h1, before i q, e]
    refine box_safe (p := Sys.pl (_root_.Sys.real s.mem) (Sys.n8 s.mem (Sys.CEL + 56)) j) hs hg fetch c n p (fun k hk => ?_) _ ?_
    · rw [← Sys.tb_eq, ← r3 k hk, before _ (by unfold Sys.TAB; omega), ← Nat.add_assoc]; rfl
    · unfold Writable Sys.pl; dsimp only; omega
  · exact beyond i (by omega)
end Box.X64
