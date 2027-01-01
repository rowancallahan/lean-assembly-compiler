/- Nano/SelfHost/Bridge/Layout: **what a block of memory holds, and how a list becomes that.**  Two levels.  A block (`Blk`) is a number of elements and some 8-byte cells; the allocator, and
"blocks in use lie apart", see only these.  A layout (`CellLay`) says which cells stand for a list; only the one who reads or writes an element uses it.  Every list has the layout `lay64` today. -/
import Nano.SelfHost.Bridge.MainTy
import Nano.Run.NdSem
namespace NanoMain
open Templates

/-- what a block in use holds: how many elements, and its cells -/
structure Blk where
  len : Nat
  cells : List UInt64

/-- a new block: no element -/
def Blk.empty : Blk := ⟨0, []⟩

/-- a layout: which 8-byte cells stand for a list -/
structure CellLay (α : Type) where
  cells : List α → List UInt64
/-- what the block of the list `l` holds -/
def CellLay.blk {α : Type} (L : CellLay α) (l : List α) : Blk := ⟨l.length, L.cells l⟩

/-- one element in each cell: the layout of every list today -/
def lay64 : CellLay UInt64 := ⟨fun l => l⟩
/-- where a block is asked for, a list stands for its block in the layout `lay64` -/
instance : Coe (List UInt64) Blk := ⟨lay64.blk⟩
theorem blk64_nil : lay64.blk [] = Blk.empty := rfl
/-- two lists with the same block are the same list -/
theorem blk64_inj {l l' : List UInt64} : lay64.blk l = lay64.blk l' ↔ l = l' := ⟨fun h => congrArg Blk.cells h, fun h => h ▸ rfl⟩

/-- **a block at `a` with room for `r` cells holds `b`**: [the number of elements] [r] [r cells], the first ones are those of `b` -/
def BlkR (hb r : Nat) (H : Hp) (a : UInt64) (b : Blk) : Prop :=
  hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 16 + 8 * r ≤ H.top ∧ a.toNat + 16 + 8 * r < 2 ^ 62 ∧ b.cells.length ≤ r ∧
  r < 2 ^ 40 ∧ H.m a.toNat = some (UInt64.ofNat b.len) ∧ H.m (a.toNat + 8) = some (UInt64.ofNat r) ∧
  ∀ i (h : i < b.cells.length), H.m (a.toNat + 16 + 8 * i) = some b.cells[i]

end NanoMain
