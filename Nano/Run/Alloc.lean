/- Nano/Run/Alloc: the allocator on the heap image.  A block has room for `capOf i` = 4, 8, 16, .. numbers (`i` < `nSizes`: its size) and takes 16 bytes more.  The heap begins
with one word for each size, the head of the list of free blocks of that size; the first word of a free block is the link to the next one.  Heads and links are distances
from the heap's start (0 = none), so that a run at another place has the same words.  The word below the heap top says how far down the start is; the top may move at any
time.  What the operations guarantee: Nano/SelfHost/Bridge/AllocOk. -/
import Nano.Run.HeapEV
namespace Templates
open CallProbe

/-- the room of a block of size `i` -/
def capOf (i : Nat) : Nat := 4 * 2 ^ i

/-- the size of a new list's block: room for 4 numbers -/
def iniSize : Nat := 0

/-- the word below the top is the distance down to the heap's start.  Always so (AllocOk); the operations say `none` where it is not, because the code relies on it -/
def DownOk (hb : Nat) (H : Hp) : Prop := hread hb H (H.top - 8) = some (UInt64.ofNat (H.top - hb))
instance (hb : Nat) (H : Hp) : Decidable (DownOk hb H) := inferInstanceAs (Decidable (_ = _))

/-- a new block of size `i` at the top.  2,000 bytes stay free between the lists and the stack: a def pushes at most 250 words without a question (Nano/Run/Open.lean) -/
def newS (hb i sp : Nat) (H : Hp) : Option (UInt64 × Hp) :=
  if H.top + 8 * (capOf i + 2) + 2000 ≤ sp ∧ sp < 2 ^ 62 then
    some (UInt64.ofNat (H.top - 8), ⟨H.top + 8 * (capOf i + 2), fun a =>
      if a = H.top - 8 then some 0 else if a = H.top then some (UInt64.ofNat (capOf i)) else if a = H.top + 8 * (capOf i + 1) then some (UInt64.ofNat (H.top + 8 * (capOf i + 2) - hb))
      else if a < H.top then H.m a else none⟩)
  else none

/-- **take a block of size `i`**: the first free one, else new memory at the top; its length becomes 0.  `none`: no room (or the lists are broken) -/
def takeS (hb i : Nat) (sp : Nat) (H : Hp) : Option (UInt64 × Hp) :=
  if DownOk hb H then (hread hb H (hb + 8 * i)).bind fun d =>
    if d = 0 then newS hb i sp H
    else if H.top + 8 ≤ sp then
      (hread hb H (hb + d.toNat)).map fun n => (UInt64.ofNat (hb + d.toNat), ⟨H.top, fun a =>
        if a = hb + d.toNat then some 0 else if a = hb + 8 * i then some n else H.m a⟩)
    else none
  else none

/-- the size of a block with room `c`, searched from `i` on with `n` tries: the first one that is large enough -/
def sizeFrom : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, i, c => if c ≤ capOf i then some i else sizeFrom n (i + 1) c

/-- **give block `b` back**: it becomes the first free one of its size -/
def giveS (hb : Nat) (b : UInt64) (H : Hp) : Option Hp :=
  if DownOk hb H then (hread hb H (b.toNat + 8)).bind fun c => (sizeFrom nSizes 0 c.toNat).bind fun i =>
    (hread hb H (hb + 8 * i)).map fun d => ⟨H.top, fun a => if a = hb + 8 * i then some (UInt64.ofNat (b.toNat - hb)) else if a = b.toNat then some d else H.m a⟩
  else none

theorem capOf_lt {i : Nat} (h : i < nSizes) : capOf i ≤ 2 ^ 28 := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show i ≤ 26 by unfold nSizes at h; omega); unfold capOf; omega
theorem capOf_pos (i : Nat) : 4 ≤ capOf i := by have := Nat.pow_pos (n := i) (show 0 < 2 by decide); unfold capOf; omega
theorem capOf_succ (i : Nat) : capOf (i + 1) = 2 * capOf i := by unfold capOf; rw [Nat.pow_succ]; omega
theorem capOf_mono {i j : Nat} (h : i < j) : capOf i < capOf j := by
  have := Nat.pow_lt_pow_right (show 1 < 2 by decide) h; unfold capOf; omega
/-- the search finds the size of every block -/
theorem sizeFrom_ok : ∀ (n i j : Nat), i ≤ j → j < i + n → sizeFrom n i (capOf j) = some j
  | 0, i, j, h1, h2 => by omega
  | n + 1, i, j, h1, h2 => by
    unfold sizeFrom
    by_cases e : i = j
    · subst e; exact ite_eq_left (Nat.le_refl _)
    · rw [ite_eq_right (by have := capOf_mono (show i < j by omega); omega)]; exact sizeFrom_ok n (i + 1) j (by omega) (by omega)
theorem size_ok {i : Nat} (h : i < nSizes) : sizeFrom nSizes 0 (capOf i) = some i := sizeFrom_ok _ _ _ (Nat.zero_le _) (by omega)
end Templates
