/- Nano/Run/Grow: a push on the heap image.  Where the block still has room, the number is written.  A full list moves: a block of the next size is taken, the numbers are copied,
the old block is given back (`growS`), and the number is written there.  A list whose block has the largest size cannot grow: the push fails. -/
import Nano.Run.Alloc
namespace Templates
open CallProbe

/-- the longest list: 2^28 numbers, more than 2 GB -/
def maxRoom : Nat := capOf (nSizes - 1)

/-- the first `n` numbers of block `b` copied to block `a`, and the length -/
def copyH (a b n : Nat) (H : Hp) : Hp := ⟨H.top, fun y => if y = a then some (UInt64.ofNat n) else
  if a + 16 ≤ y ∧ y < a + 16 + 8 * n ∧ (y - a) % 8 = 0 then H.m (y - a + b) else H.m y⟩

/-- the new block `a` (room `c`) lies in the heap, behind the heads of the lists, and apart from the old one, `b` (room `r`, a multiple of 4: the code copies four numbers at a time).  Always so (GrowOk); the operation says `none` where it is not, because the code relies on it -/
def FitOk (hb a b r c top : Nat) : Prop := hb + 8 * nSizes ≤ a ∧ a % 8 = 0 ∧ a + 16 + 8 * c ≤ top ∧ (a + 16 + 8 * c ≤ b ∨ b + 16 + 8 * r ≤ a) ∧ 0 < r ∧ r % 4 = 0
instance (hb a b r c top : Nat) : Decidable (FitOk hb a b r c top) := inferInstanceAs (Decidable (_ ∧ _))

/-- the second half: the numbers are copied, the old block is given back -/
def moveS (hb : Nat) (b : UInt64) (r c : Nat) (a : UInt64) (H : Hp) : Option (UInt64 × Hp) :=
  if FitOk hb a.toNat b.toNat r c H.top ∧ hread hb H b.toNat = some (UInt64.ofNat r) then (giveS hb b (copyH a.toNat b.toNat r H)).map fun H' => (a, H') else none

/-- **the full list in block `b` (room `r`, so `r` numbers) moves to a block of the next size** -/
def growS (hb : Nat) (b : UInt64) (r sp : Nat) (H : Hp) : Option (UInt64 × Hp) :=
  (sizeFrom nSizes 0 r).bind fun i => if i + 1 < nSizes then (takeS hb (i + 1) sp H).bind fun t => moveS hb b r (capOf (i + 1)) t.1 t.2 else none

theorem sizeFrom_lt : ∀ {n i c j : Nat}, sizeFrom n i c = some j → j < i + n
  | 0, _, _, _, h => by cases h
  | n + 1, i, c, j, h => by
    unfold sizeFrom at h; split at h
    · cases h; omega
    · have := sizeFrom_lt h; omega
/-- the search finds a block that is large enough -/
theorem sizeFrom_le : ∀ {n i c j : Nat}, sizeFrom n i c = some j → c ≤ capOf j
  | 0, _, _, _, h => by cases h
  | n + 1, i, c, j, h => by
    unfold sizeFrom at h; split at h
    · cases h; assumption
    · exact sizeFrom_le h

/-- where the number goes: into the heap -/
theorem growS_fit {hb r sp : Nat} {b a : UInt64} {H H' : Hp} (h : growS hb b r sp H = some (a, H')) :
    hb ≤ a.toNat ∧ a.toNat % 8 = 0 ∧ a.toNat + 24 + 8 * r ≤ H'.top := by
  simp only [growS, Option.bind_eq_some_iff] at h
  obtain ⟨i, hi, h⟩ := h
  split at h
  case isFalse => cases h
  case isTrue =>
  obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.1 h
  unfold moveS at h; split at h
  case isFalse => cases h
  case isTrue hF =>
  replace hF := hF.1
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨H2, hg, rfl, rfl⟩ := h
  have ht : H2.top = t.2.top := by
    unfold giveS at hg; split at hg
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
      obtain ⟨_, -, _, -, _, -, rfl⟩ := hg; rfl
    · cases hg
  have := sizeFrom_le hi; have := capOf_succ i; have := capOf_pos i
  obtain ⟨h1, h2, h3, -⟩ := hF
  exact ⟨by omega, h2, by omega⟩

/-- number `n` of the list in block `a` := `v`, and the length one more -/
def putS (a n v : UInt64) (H : Hp) : UInt64 × Hp :=
  (a, ⟨H.top, fun y => if y = a.toNat then some (n + 1) else if y = a.toNat + 16 + 8 * n.toNat then some v else H.m y⟩)

/-- BPUSH / PUT: append `v` to the list `buf`; the result is the list's block, a new one if the list had to move -/
def bpushF (hb : Nat) : UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp) :=
  fun buf v sp H => (bufInfo hb H buf).bind fun lc =>
    if lc.1.toNat < lc.2.toNat then some (putS buf lc.1 v H)
    else if maxRoom ≤ lc.2.toNat then none
    else (growS hb buf lc.2.toNat sp H).map fun r => putS r.1 lc.1 v r.2
end Templates
