-- SPDX-License-Identifier: GPL-2.0-only
import ProgramSwap
import Drawn
/-! # nano/swap.lean turns blue, green, red, 0 into red, green, blue, 0, pixel by pixel -/
namespace Swap
open Step
def turn : List UInt8 → List UInt8
  | b :: g :: r :: z :: t => r :: g :: b :: z :: turn t
  | _ => []
theorem go_eq (n : Nat) : ∀ (x : List UInt8) (p : UInt64) (o t : List UInt8), x.length < 2 ^ 32 → p.toNat ≤ x.length → x.drop p.toNat = t → t.length % 4 = 0 → t.length ≤ n → go n x p o = o ++ turn t := by
  induction n with
  | zero =>
    intro x p o t _ _ _ _ h
    cases t with
    | nil => simp [go, turn]
    | cons a t => simp at h
  | succ n ih =>
    intro x p o t hx hp ht h4 hn
    have hl : t.length = x.length - p.toNat := by rw [← ht, List.length_drop]
    have e1 : (len x).toNat = x.length := by simp only [len, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [go]
    match t, ht with
    | [], ht => rw [if_neg (by rw [lt64, e1]; simp at hl; omega)]; simp [turn]
    | [_], _ => simp at h4
    | [_, _], _ => simp at h4
    | [_, _, _], _ => simp at h4
    | b :: g :: r :: z :: t, ht =>
      simp only [List.length_cons] at hl h4 hn
      have a : ∀ k : UInt64, k.toNat ≤ 4 → (p + k).toNat = p.toNat + k.toNat := fun k hk => by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have get : ∀ (q : UInt64) (j : Nat) (v : UInt8), q.toNat = p.toNat + j → (b :: g :: r :: z :: t)[j]? = some v → rd x q = v.toUInt64 := by
        intro q j v h1 h2; rw [← ht, List.getElem?_drop, ← h1] at h2
        show (x.getD q.toNat 0).toUInt64 = _; rw [List.getD_eq_getElem?_getD, h2]; rfl
      rw [if_pos (by rw [lt64, e1]; omega), get (p + 2) 2 r (a 2 (by decide)) rfl, get (p + 1) 1 g (a 1 (by decide)) rfl, get p 0 b rfl rfl, get (p + 3) 3 z (a 3 (by decide)) rfl,
        ih x (p + 4) _ t hx (by rw [a 4 (by decide)]; simp; omega) (by rw [a 4 (by decide), show p.toNat + (4 : UInt64).toNat = p.toNat + 4 from rfl, ← List.drop_drop, ht]; rfl) (by omega) (by omega)]
      simp [turn, put]
theorem swap_eq (x : List UInt8) (hx : x.length < 2 ^ 32) (h : x.length % 4 = 0) : m x = turn x := by
  unfold m; rw [go_eq (len' x) x 0 [] x hx (by simp) (by simp) h (by simp [len'])]; rfl
/-- twice gives the picture back -/
theorem turn_turn : ∀ x : List UInt8, x.length % 4 = 0 → turn (turn x) = x
  | [], _ => rfl
  | [_], h | [_, _], h | [_, _, _], h => by simp at h
  | b :: g :: r :: z :: t, h => by rw [turn, turn, turn_turn t (by simp only [List.length_cons] at h; omega)]
end Swap
