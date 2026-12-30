-- SPDX-License-Identifier: GPL-2.0-only
import X64
import Never
/-! # Ring 3 and the rounds of `sys`
nano's `box_safe` is about Kraken's x86-64 with page tables that lie in the memory: whatever code runs, for any number of steps, only the output and the work of the box change. Here: the four processes of the sandbox are such boxes, and so a run in ring 3 does what `Obey` (proofs/Rounds.lean) says for record 9.
What stays assumed: that the tables of `boxtables` lie at their place (`Loaded`); that ring.S brings the processor into ring 3 with these tables and back, and changes only the context; all that nano's Testing/programs/drivers/README.md says about `walk` and Kraken. -/
namespace Box.X64
/-- process j: `R` is the real address of the window's part that `sys` knows, `B` the one of BOSS -/
def places (R B j : Nat) : Places := ⟨R + Sys.TAB j, B, R + Sys.MEM j, R + Sys.MEM j + 0x200000, R + Sys.MEM j + 0x400000, R + Sys.MEM j + 0x1400000, 22⟩
/-- what the start must give: whole pages, not too high, BOSS below 2 GiB and outside of the window -/
structure Room (R B : Nat) : Prop where
  window : (R % 0x200000 = 0) ∧ (R + 0x12000000 < 2 ^ 51)
  boss : (B % 0x200000 = 0) ∧ (B < 2 ^ 31) ∧ ((B + 0x200000 ≤ R) ∨ (R + 0x12000000 ≤ B))
theorem places_good {R B j : Nat} (h : Room R B) (hj : j < 4) : ((places R B j).Small) ∧ ((places R B j).Good) := by
  obtain ⟨⟨a, b⟩, c, d, e⟩ := h; unfold Sys.MEM Sys.TAB at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [places, Places.Small, Apart, Sys.MEM, Sys.TAB, MiB] <;> omega
/-- **Whatever code runs in ring 3 as process j, for as long as it likes: all of the window outside of its own 64 MiB stays as it was**, so also the rights, the limits, the other processes, and the memory of `sys` -/
theorem ring3_keeps {R B j : Nat} (h : Room R B) (hj : j < 4) (fetch : Fetch) (c : Nat → Choice) (n : Nat) (s : Box.X64.Sys) (hl : Loaded (places R B j) s.real) :
    ∀ (i : Nat), (i < Sys.MEM j ∨ Sys.MEM j + 0x4000000 ≤ i) → (run (places R B j).tables fetch c n s).real (R + i) = s.real (R + i) := by
  intro i hi; obtain ⟨a, g⟩ := places_good h hj; refine box_safe a g fetch c n s hl _ ?_
  unfold Writable places; dsimp only; simp only [MiB]; omega
/-- **record 9 keeps to `Obey`**: the memory of `sys` lies at `R`; the run changes it by what ring 3 does, and by the context at `a` -/
theorem obeys {R B j a c' : Nat} (h : Room R B) (hj : j < 4) (fetch : Fetch) (c : Nat → Choice) (n : Nat) (p : Box.X64.Sys) (hl : Loaded (places R B j) p.real) (s t : Sys.State)
    (before : ∀ (i : Nat), i < 0x12000000 → s.mem i = p.real (R + i))
    (after : ∀ (i : Nat), i < 0x12000000 → (i < a ∨ a + 1024 ≤ i) → t.mem i = (run (places R B j).tables fetch c n p).real (R + i))
    (beyond : ∀ (i : Nat), 0x12000000 ≤ i → t.mem i = s.mem i) (disks : t.disk = s.disk) (next : t.next = s.next) : Sys.Obey 9 a (Sys.TAB j) c' s t := by
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, disks, next, fun k hk e i h1 h2 => ?_⟩))))))))
  have : k = j := by unfold Sys.TAB at e; omega
  subst this; by_cases q : i < 0x12000000
  · rw [after i q h1, before i q]; exact ring3_keeps h hk fetch c n p hl i h2
  · exact beyond i (by omega)
end Box.X64
