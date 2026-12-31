-- SPDX-License-Identifier: GPL-2.0-only
import Keys
/-! # `expand` of `seal.lean`: 32 bytes of the input become the planes of the 15 round keys -/
set_option autoImplicit false
namespace Seal
open AES (State Word Key)
theorem rd_is (x : List UInt8) (i : UInt64) : rd x i = (x.getD i.toNat 0).toUInt64 := rfl
theorem copy_is (x : List UInt8) (p : Nat) (hp : p < 2 ^ 32) (n t : Nat) (e : t + n = 32) {b : Buf} (l : b.length = 912) (H : Has b 160 (fun t => x.getD (p + t) 0) t) :
    ((copy n x (UInt64.ofNat (p + t)) (UInt64.ofNat (160 + t)) b).length = 912) ∧ (Has (copy n x (UInt64.ofNat (p + t)) (UInt64.ofNat (160 + t)) b) 160 (fun t => x.getD (p + t) 0) 32) ∧
      (∀ (i : UInt64), 400 ≤ i.toNat → bget (copy n x (UInt64.ofNat (p + t)) (UInt64.ofNat (160 + t)) b) i = bget b i) := by
  induction n generalizing t b with
  | zero => obtain rfl : t = 32 := by omega
            exact ⟨l, H, fun _ _ => rfl⟩
  | succ n ih =>
    have m1 := num (show p + t < 2 ^ 64 by omega); have m2 := num (show 160 + t < 2 ^ 64 by omega)
    rw [copy, show UInt64.ofNat (p + t) + 1 = UInt64.ofNat (p + (t + 1)) by rw [← Nat.add_assoc]; simp, show UInt64.ofNat (160 + t) + 1 = UInt64.ofNat (160 + (t + 1)) by rw [← Nat.add_assoc]; simp, rd_is, m1]
    obtain ⟨a1, a2, a3⟩ := ih (t + 1) (by omega) (b := bset b (UInt64.ofNat (160 + t)) (x.getD (p + t) 0).toUInt64) (by simp [bset, l]) fun s i hs hi => by
      rw [bget_set]; by_cases q : s = t
      · subst q; rw [ite_eq_left ⟨UInt64.toNat_inj.1 (by omega), by omega⟩]
      · rw [ite_eq_right fun q' => by have := congrArg UInt64.toNat q'.1; omega]; exact H s i (by omega) hi
    exact ⟨a1, a2, fun i hi => by rw [a3 i hi, bget_set, ite_eq_right fun q' => by have := congrArg UInt64.toNat q'.1; omega]⟩
theorem key_bytes (x : List UInt8) (p : Nat) {t : Nat} (h : t < 32) : kb (Xts.key x p) t = x.getD (p + t) 0 := by
  have q : ∀ (c r : Nat), c < 8 → r < 4 → wb (w (Xts.key x p) c) r = x.getD (p + 4 * c + r) 0 := fun c r hc hr => by
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  unfold kb; rw [q _ _ (by omega) (by omega)]; congr 1; omega
/-! ## Four times the same 16 bits -/
theorem times4 (a : UInt64) {k j i : Nat} (hk : k < 64) (hj : j < 16) (hi : i < 64) : ((((a >>> UInt64.ofNat k) &&& 1) <<< UInt64.ofNat j) * 0x0001000100010001).toNat.testBit i = (decide (i % 16 = j) && a.toNat.testBit k) := by
  rw [bit_out _ hk]; generalize a.toNat.testBit k = t
  have q : ∀ (t : Bool) (j : Fin 16) (i : Fin 64), (((if t then (1 : UInt64) else 0) <<< UInt64.ofNat j.1) * 0x0001000100010001).toNat.testBit i.1 = (decide (i.1 % 16 = j.1) && t) := by decide +kernel
  exact q t ⟨j, hj⟩ ⟨i, hi⟩
theorem plane_bit (x : List UInt8) (K : Key) {r k : Nat} (hr : r < 15) (hk : k < 8) {b : Buf} (H : Has b 160 (kb K) 240) (n j : Nat) (e : j + n = 16) {i : Nat} (hi : i < 64) :
    (plane n x (UInt64.ofNat r) (UInt64.ofNat k) (UInt64.ofNat j) b).toNat.testBit i = (decide (j ≤ i % 16) && (kb K (16 * r + i % 16)).toNat.testBit k) := by
  induction n generalizing j with
  | zero => rw [plane, decide_eq_false (by omega)]; simp
  | succ n ih =>
    have c : bget b (160 + 16 * UInt64.ofNat r + UInt64.ofNat j) = (kb K (16 * r + j)).toUInt64 := H _ _ (by omega) (by simp only [UInt64.toNat_add, UInt64.toNat_mul, num (show r < 2 ^ 64 by omega), num (show j < 2 ^ 64 by omega)]; simp; omega)
    rw [plane, UInt64.toNat_xor, Nat.testBit_xor, c, times4 _ (by omega) (by omega) hi, show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) by simp, ih (j + 1) (by omega), UInt8.toNat_toUInt64]
    by_cases q : i % 16 = j
    · rw [q, decide_eq_false (show ¬ j + 1 ≤ j by omega)]; simp
    · simp only [q, decide_false, Bool.false_and, Bool.false_xor]; congr 1; exact decide_eq_decide.2 (by omega)
theorem planes_is (x : List UInt8) (K : Key) (n t : Nat) (e : t + n = 120) {b : Buf} (l : b.length = 912) (H : Has b 160 (kb K) 240) :
    ((planes n x (UInt64.ofNat t) b).length = 912) ∧ (∀ (i : UInt64), i.toNat < 40 + t ∨ 160 ≤ i.toNat → bget (planes n x (UInt64.ofNat t) b) i = bget b i) ∧
      (∀ (s : Nat) (i : UInt64), t ≤ s → s < 120 → i.toNat = 40 + s → ∀ (j : Nat), j < 64 → (bget (planes n x (UInt64.ofNat t) b) i).toNat.testBit j = (kb K (16 * (s / 8) + j % 16)).toNat.testBit (s % 8)) := by
  induction n generalizing t b with
  | zero => exact ⟨l, fun _ _ => rfl, fun s i h1 h2 => by omega⟩
  | succ n ih =>
    have m := num (show t < 2 ^ 64 by omega)
    have p : (40 + UInt64.ofNat t).toNat = 40 + t := by rw [UInt64.toNat_add, m]; simp; omega
    have d1 : UInt64.ofNat t / 8 = UInt64.ofNat (t / 8) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_div, m, num (by omega)]; rfl)
    have d2 : UInt64.ofNat t % 8 = UInt64.ofNat (t % 8) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod, m, num (by omega)]; rfl)
    rw [planes, show UInt64.ofNat t + 1 = UInt64.ofNat (t + 1) by simp, d1, d2]
    have far : ∀ (v i : UInt64), i.toNat ≠ 40 + t → bget (bset b (40 + UInt64.ofNat t) v) i = bget b i := fun v i h => by rw [bget_set, ite_eq_right fun q' => by have := congrArg UInt64.toNat q'.1; omega]
    obtain ⟨a1, a2, a3⟩ := ih (t + 1) (by omega) (b := bset b (40 + UInt64.ofNat t) (plane 16 x (UInt64.ofNat (t / 8)) (UInt64.ofNat (t % 8)) 0 b)) (by simp [bset, l]) fun s i hs hi => by rw [far _ _ (by omega)]; exact H s i hs hi
    refine ⟨a1, fun i hi => by rw [a2 i (by omega), far _ _ (by omega)], fun s i h1 h2 hi j hj => ?_⟩
    by_cases q : s = t
    · subst q; rw [a2 i (by omega), bget_set, ite_eq_left ⟨UInt64.toNat_inj.1 (by omega), by omega⟩]
      rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, plane_bit x K (by omega) (by omega) H 16 0 rfl hj]; simp
    · exact a3 s i (by omega) h2 hi j hj
theorem planes_keyed (x : List UInt8) (K : Key) {b : Buf} (l : b.length = 912) (H : Has b 160 (kb K) 240) : Keyed (planes 120 x 0 b) (AES.roundKey (AES.keyExpansion K)) := by
  obtain ⟨a1, _, a3⟩ := planes_is x K 120 0 rfl l H
  refine ⟨by show 400 ≤ (planes 120 x 0 b).length; rw [show (planes 120 x 0 b).length = 912 from a1]; decide, fun r hr => ⟨fun j => kb K (16 * r + j % 16), fun j hj => ?_, fun g _ => ?_⟩⟩
  · have c : ∀ (k : UInt64), k.toNat < 8 → (bget (planes 120 x 0 b) (40 + 8 * UInt64.ofNat r + k)).toNat.testBit j = (kb K (16 * r + j % 16)).toNat.testBit k.toNat := fun k hk => by
      have := a3 (8 * r + k.toNat) (40 + 8 * UInt64.ofNat r + k) (by omega) (by omega) (by rw [UInt64.toNat_add, place hr]; omega) j hj
      rw [show (8 * r + k.toNat) / 8 = r by omega, show (8 * r + k.toNat) % 8 = k.toNat by omega] at this; exact this
    simp only [lane, V.map, get8, bits]; rw [c 0 (by decide), c 1 (by decide), c 2 (by decide), c 3 (by decide), c 4 (by decide), c 5 (by decide), c 6 (by decide), c 7 (by decide)]; rfl
  · have c : ∀ (q s : Nat), q < 4 → s < 4 → kb K (16 * r + (16 * g + (4 * q + s)) % 16) = wb (w K (4 * r + q)) s := fun q s hq hs => by
      unfold kb; rw [show (16 * r + (16 * g + (4 * q + s)) % 16) / 4 = 4 * r + q by omega, show (16 * r + (16 * g + (4 * q + s)) % 16) % 4 = s by omega]
    unfold piece AES.roundKey
    have w4 : ∀ (a : Word), (⟨wb a 0, wb a 1, wb a 2, wb a 3⟩ : Word) = a := fun _ => rfl
    rw [show (AES.keyExpansion K).getD (4 * r) 0 = w K (4 * r + 0) from rfl, show (AES.keyExpansion K).getD (4 * r + 1) 0 = w K (4 * r + 1) from rfl, show (AES.keyExpansion K).getD (4 * r + 2) 0 = w K (4 * r + 2) from rfl, show (AES.keyExpansion K).getD (4 * r + 3) 0 = w K (4 * r + 3) from rfl]
    rw [← w4 (w K (4 * r + 0)), ← w4 (w K (4 * r + 1)), ← w4 (w K (4 * r + 2)), ← w4 (w K (4 * r + 3))]
    simp only [← c _ _ (show 0 < 4 by decide) (show 0 < 4 by decide), ← c _ _ (show 0 < 4 by decide) (show 1 < 4 by decide), ← c _ _ (show 0 < 4 by decide) (show 2 < 4 by decide), ← c _ _ (show 0 < 4 by decide) (show 3 < 4 by decide),
      ← c _ _ (show 1 < 4 by decide) (show 0 < 4 by decide), ← c _ _ (show 1 < 4 by decide) (show 1 < 4 by decide), ← c _ _ (show 1 < 4 by decide) (show 2 < 4 by decide), ← c _ _ (show 1 < 4 by decide) (show 3 < 4 by decide),
      ← c _ _ (show 2 < 4 by decide) (show 0 < 4 by decide), ← c _ _ (show 2 < 4 by decide) (show 1 < 4 by decide), ← c _ _ (show 2 < 4 by decide) (show 2 < 4 by decide), ← c _ _ (show 2 < 4 by decide) (show 3 < 4 by decide),
      ← c _ _ (show 3 < 4 by decide) (show 0 < 4 by decide), ← c _ _ (show 3 < 4 by decide) (show 1 < 4 by decide), ← c _ _ (show 3 < 4 by decide) (show 2 < 4 by decide), ← c _ _ (show 3 < 4 by decide) (show 3 < 4 by decide)]
    rfl
/-- **32 bytes of the input at p become the round keys of the standard**; the cells of XTS stay -/
theorem expand_is (x : List UInt8) (p : Nat) (hp : p < 2 ^ 32) {b : Buf} (l : b.length = 912) :
    ((expand x (UInt64.ofNat p) b).length = 912) ∧ (Keyed (expand x (UInt64.ofNat p) b) (AES.roundKey (AES.keyExpansion (Xts.key x p)))) ∧ (∀ (i : UInt64), 400 ≤ i.toNat → bget (expand x (UInt64.ofNat p) b) i = bget b i) := by
  obtain ⟨a1, a2, a3⟩ := copy_is x p hp 32 0 rfl l fun t _ h => absurd h (Nat.not_lt_zero _)
  obtain ⟨b1, b2, b3⟩ := grow_is x (Xts.key x p) 208 32 rfl (by decide) a1 fun t i ht hi => by rw [key_bytes x p ht]; exact a2 t i ht hi
  have q := planes_is x (Xts.key x p) 120 0 rfl b1 b2
  exact ⟨q.1, planes_keyed x _ b1 b2, fun i hi => (q.2.1 i (by omega)).trans ((b3 i hi).trans (a3 i hi))⟩
end Seal
