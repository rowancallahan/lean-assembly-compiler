/- Nano/Run/Alloc: the allocator on the heap image.  All blocks have one size, 8 (κ + 2) bytes.  The word below the heap top is the head of the list of
free blocks, the first word of a free block is the link to the next one.  Head and links are distances from the top (0 = none), so that a run at another
place has the same words; the top moves only while the list is empty.  What the two operations guarantee: Nano/SelfHost/Bridge/AllocOk. -/
import Nano.Run.HeapEV
namespace Templates
open CallProbe

/-- **take a block**: the first free one, else new memory at the top; its length becomes 0.  `none`: no room (or no list there) -/
def takeS (hb κ : Nat) (sp : Nat) (H : Hp) : Option (UInt64 × Hp) :=
  (hread hb H (H.top - 8)).bind fun d =>
    if d = 0 then
      if H.top + 8 * (κ + 2) + 8 ≤ sp ∧ sp < 2 ^ 62 ∧ κ < 2 ^ 40 then
        some (UInt64.ofNat (H.top - 8), ⟨H.top + 8 * (κ + 2), fun a =>
          if a = H.top - 8 then some 0 else if a = H.top then some (UInt64.ofNat κ) else if a = H.top + 8 * (κ + 1) then some 0
          else if a < H.top then H.m a else none⟩)
      else none
    else if H.top + 8 ≤ sp then
      (hread hb H (H.top - d.toNat)).map fun n => (UInt64.ofNat (H.top - d.toNat), ⟨H.top, fun a =>
        if a = H.top - 8 then some n else if a = H.top - d.toNat then some 0 else H.m a⟩)
    else none

/-- **give block `b` back**: it becomes the first free one -/
def giveS (hb : Nat) (b : UInt64) (H : Hp) : Option Hp :=
  (hread hb H (H.top - 8)).map fun d => ⟨H.top, fun a =>
    if a = H.top - 8 then some (UInt64.ofNat (H.top - b.toNat)) else if a = b.toNat then some d else H.m a⟩

/-- a free block is taken before new memory; the top stays -/
theorem takeS_reuse {hb κ sp : Nat} {H : Hp} {d n : UInt64} (h : hread hb H (H.top - 8) = some d) (hd : ¬ d = 0) (hr : H.top + 8 ≤ sp)
    (hn : hread hb H (H.top - d.toNat) = some n) : ∃ H', takeS hb κ sp H = some (UInt64.ofNat (H.top - d.toNat), H') ∧ H'.top = H.top := by
  refine ⟨⟨H.top, fun a => if a = H.top - 8 then some n else if a = H.top - d.toNat then some 0 else H.m a⟩, ?_, rfl⟩
  simp only [takeS, h, Option.bind_some]; rw [ite_eq_right hd, ite_eq_left hr, hn, Option.map_some]

end Templates
