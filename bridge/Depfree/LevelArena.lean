import Nano.Main.Prelude
import ConLeche.Kernel.Level

/-! DEPFREE M1, pilot: con-leche levels as a `Buf` arena, and `isNeverZero` by bottom-up tabulation.

Arena layout: node `k` occupies words `3k, 3k+1, 3k+2` = `tag, a, b`.
  tag 0 `zero`; 1 `succ a`; 2 `max a b`; 3 `imax a b`; 4 `param` (a = interned name id).
Children are node indices, always `< k` (pushed before the parent).

The `nk` code (`z1`) is in nano's source subset: a fuel loop with a tail self-call, `Buf` prims only.
Partial refinement: every entry `z1` produces is correct for every level the node encodes. -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

/-- word `i` of the arena, as `bget` reads it -/
def w (a : Buf) (i : Nat) : Nat := (a.getD i 0).toNat

/-- `LvAt nms a k l`: node `k` of arena `a` encodes the level `l` (names interned in `nms`). -/
inductive LvAt (nms : List Name) (a : Buf) : Nat → Level → Prop
  | zero {k} : w a (3*k) = 0 → LvAt nms a k .zero
  | succ {k l} : w a (3*k) = 1 → w a (3*k+1) < k → LvAt nms a (w a (3*k+1)) l → LvAt nms a k (.succ l)
  | max {k l r} : w a (3*k) = 2 → w a (3*k+1) < k → w a (3*k+2) < k →
      LvAt nms a (w a (3*k+1)) l → LvAt nms a (w a (3*k+2)) r → LvAt nms a k (.max l r)
  | imax {k l r} : w a (3*k) = 3 → w a (3*k+1) < k → w a (3*k+2) < k →
      LvAt nms a (w a (3*k+1)) l → LvAt nms a (w a (3*k+2)) r → LvAt nms a k (.imax l r)
  | param {k n} : w a (3*k) = 4 → nms[w a (3*k+1)]? = some n → LvAt nms a k (.param n)

end Depfree

/-- `nk`: `isNeverZero` of every node, tabulated; `r` holds 1/0 per node, `p` = 3 · (nodes done). -/
def z1 : Nat → Buf → Buf → UInt64 → Buf
  | 0, s, o, p => o
  | n + 1, s, o, p =>
    if p < bsize s then
      let t := bget s p;
      let v := (if t == 1 then 1 else
        if t == 2 then (if bget o (bget s (p + 1)) == 1 then 1 else bget o (bget s (p + 2))) else
        if t == 3 then bget o (bget s (p + 2)) else 0);
      z1 n s (bpush o v) (p + 3)
    else o

namespace Depfree
open ConLeche

def enc (b : Bool) : UInt64 := if b then 1 else 0

/-- every entry present is `isNeverZero` of every level its node encodes -/
def Good (nms : List Name) (a : Buf) (r : Buf) : Prop :=
  ∀ k l, k < r.length → LvAt nms a k l → r.getD k 0 = enc l.isNeverZero

theorem getD_push_lt {r : Buf} {v : UInt64} {k : Nat} (h : k < r.length) : (r ++ [v]).getD k 0 = r.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_push_eq {r : Buf} {v : UInt64} : (r ++ [v]).getD r.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

/-- the step: the value pushed for node `r.length` is right -/
theorem step_ok {nms : List Name} {a r : Buf} (g : Good nms a r) {p : UInt64} (hp : p.toNat = 3 * r.length)
    (hs : p.toNat + 3 < 2 ^ 64) {l : Level} (hl : LvAt nms a r.length l) :
    (let t := bget a p
     if t == 1 then (1 : UInt64) else
      if t == 2 then (if bget r (bget a (p + 1)) == 1 then 1 else bget r (bget a (p + 2))) else
      if t == 3 then bget r (bget a (p + 2)) else 0) = enc l.isNeverZero := by
  have e0 : bget a p = a.getD (3 * r.length) 0 := by simp [bget, hp]
  have e1 : (bget a (p + 1)).toNat = w a (3 * r.length + 1) := by
    simp [bget, w, UInt64.toNat_add, hp, Nat.mod_eq_of_lt (by omega : 3 * r.length + 1 < 2 ^ 64)]
  have e2 : (bget a (p + 2)).toNat = w a (3 * r.length + 2) := by
    simp [bget, w, UInt64.toNat_add, hp, Nat.mod_eq_of_lt (by omega : 3 * r.length + 2 < 2 ^ 64)]
  have br : ∀ i : UInt64, bget r i = r.getD i.toNat 0 := fun _ => rfl
  have tagEq : ∀ {m : Nat}, w a (3 * r.length) = m → m < 2 ^ 64 → bget a p = UInt64.ofNat m := by
    intro m hm hlt; rw [e0]; apply UInt64.toNat_inj.mp; simp [w] at hm; simp [hm, Nat.mod_eq_of_lt hlt]
  cases hl with
  | zero h =>
    rw [tagEq h (by decide)]; simp [Level.isNeverZero, enc]
  | succ h _ _ =>
    rw [tagEq h (by decide)]; simp [Level.isNeverZero, enc]
  | max h hc1 hc2 d1 d2 =>
    rw [tagEq h (by decide)]
    have g1 := g _ _ hc1 d1; have g2 := g _ _ hc2 d2
    simp only [br, e1, e2, g1, g2]
    simp [Level.isNeverZero, enc]; split <;> split <;> simp_all
  | imax h _ hc2 _ d2 =>
    rw [tagEq h (by decide)]
    have g2 := g _ _ hc2 d2
    simp only [br, e2, g2]; simp [Level.isNeverZero, enc]; split <;> simp_all
  | param h _ =>
    rw [tagEq h (by decide)]; simp [Level.isNeverZero, enc]

/-- partial refinement of `z1`: from a good table, the loop's result is good -/
theorem z1_good {nms : List Name} {a : Buf} (ha : a.length + 3 < 2 ^ 64) :
    ∀ n (r : Buf) (p : UInt64), Good nms a r → p.toNat = 3 * r.length → Good nms a (z1 n a r p) := by
  intro n
  induction n with
  | zero => intro r p g _; simpa [z1] using g
  | succ n ih =>
    intro r p g hp
    simp only [z1]
    split
    · rename_i hlt
      have hlt' : p.toNat < a.length := by
        simpa [UInt64.lt_iff_toNat_lt, bsize, Nat.mod_eq_of_lt (by omega : a.length < 2 ^ 64)] using hlt
      apply ih
      · intro k l hk hl
        simp only [bpush, List.length_append, List.length_singleton] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
        · rw [bpush, getD_push_lt hk]; exact g k l hk hl
        · subst hk; rw [bpush, getD_push_eq]; exact step_ok g hp (by omega) hl
      · simp [bpush, UInt64.toNat_add, hp, Nat.mod_eq_of_lt (by omega : 3 * r.length + 3 < 2 ^ 64)]; omega
    · exact g

theorem z1_len {a : Buf} (ha : a.length + 3 < 2 ^ 64) :
    ∀ n (r : Buf) (p : UInt64), p.toNat = 3 * r.length → (z1 n a r p).length ≤ max r.length a.length := by
  intro n
  induction n with
  | zero => intro r p _; exact Nat.le_max_left _ _
  | succ n ih =>
    intro r p hp
    simp only [z1]
    split
    · rename_i hlt
      have hlt' : p.toNat < a.length := by
        simpa [UInt64.lt_iff_toNat_lt, bsize, Nat.mod_eq_of_lt (by omega : a.length < 2 ^ 64)] using hlt
      refine Nat.le_trans (ih _ _ ?_) ?_
      · simp [bpush, UInt64.toNat_add, hp, Nat.mod_eq_of_lt (by omega : 3 * r.length + 3 < 2 ^ 64)]; omega
      · simp [bpush]; omega
    · omega

/-- M1 pilot theorem: `nk`'s tabulated `isNeverZero` agrees with con-leche's on every node it reports -/
theorem z1_sound {nms : List Name} {a : Buf} (ha : a.length + 3 < 2 ^ 64) (n k : Nat) {l : Level}
    (hk : k < (z1 n a bnew 0).length) (hl : LvAt nms a k l) :
    bget (z1 n a bnew 0) (UInt64.ofNat k) = enc l.isNeverZero := by
  have g := z1_good (nms := nms) ha n bnew 0 (by intro k l h; simp [bnew] at h) (by simp [bnew])
  have : k < 2 ^ 64 := by
    have := z1_len ha n bnew 0 (by simp [bnew]); simp only [bnew] at this hk; simp at this; omega
  simp [bget, Nat.mod_eq_of_lt this]; exact g k l hk hl

end Depfree
