/- The memory model: blocks of byte cells, layouts, and the separation / frame theorems.
A `Block` is a list of byte addresses (logical index `i` ↦ cell `b[i]`); a `Layout` is the list of blocks
in use (no allocator: a block is in use iff it is in the list).  Contiguous `Region`s are an instance
(`Region.cells`).  Nothing here mentions the Sail model beyond `St.mem`. -/
import Spec.Riscv

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Proven

abbrev Mem := Std.ExtHashMap Nat (BitVec 8)
abbrev Block := List Nat
abbrev Layout := List Block


/-- write `vs` to the cells `cs`, pairwise (stops at the shorter list) -/
def writeCells : Mem → List Nat → List (BitVec 8) → Mem
  | m, c :: cs, v :: vs => writeCells (m.insert c v) cs vs
  | m, _, _ => m

/-- write `vs` at `a, a+1, ...` -/
def storeBytes (m : Mem) (a : Nat) (vs : List (BitVec 8)) : Mem := writeCells m (List.range' a vs.length) vs

def Block.inRAM (b : Block) : Prop := ∀ a ∈ b, 0x80000000 ≤ a ∧ a < 0x100000000
def Block.disj (b c : Block) : Prop := ∀ a ∈ b, a ∉ c

/-- all cells in RAM, no block repeats a cell, no two blocks share a cell -/
def Layout.ok (L : Layout) : Prop := (∀ b ∈ L, b.inRAM ∧ b.Nodup) ∧ L.Pairwise Block.disj

theorem Block.disj.symm {b c : Block} (h : b.disj c) : c.disj b := fun a hc hb => h a hb hc

theorem Layout.ok.disj {L : Layout} (h : L.ok) {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (hij : i ≠ j) : L[i].disj L[j] := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact List.pairwise_iff_getElem.mp h.2 i j hi hj hlt
  · exact (List.pairwise_iff_getElem.mp h.2 j i hj hi hlt).symm

/-! ## Single-cell writes -/



/-! ## Multi-cell writes -/



/-! ## Contiguous regions as an instance -/

def Region.cells (r : Region) : Block := List.range' r.base r.len

theorem Region.mem_cells {r : Region} {a : Nat} : a ∈ r.cells ↔ r.base ≤ a ∧ a < r.base + r.len := by
  simp [Region.cells, List.mem_range'_1]

theorem Region.nodup (r : Region) : r.cells.Nodup := List.nodup_range' ..

theorem Region.inRAM.cells {r : Region} (h : r.inRAM) : r.cells.inRAM := by
  intro a ha; rw [Region.mem_cells] at ha; unfold Region.inRAM at h; omega

theorem disjoint.cells {r₁ r₂ : Region} (h : disjoint r₁ r₂) : r₁.cells.disj r₂.cells := by
  intro a h1 h2; rw [Region.mem_cells] at h1 h2; unfold disjoint at h; omega



/-- little-endian bytes of a 64-bit value -/
def le8 (x : BitVec 64) : List (BitVec 8) := (List.range 8).map fun i => x.extractLsb' (8 * i) 8

end Proven
