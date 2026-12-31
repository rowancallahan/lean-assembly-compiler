-- SPDX-License-Identifier: GPL-2.0-only
import Bytes
/-! # The round keys of `seal.lean` are `KeyExpansion` of FIPS 197 -/
set_option autoImplicit false
namespace Seal
open AES (State Word Key Window)
/-! ## Each word of the standard, from the ones before it -/
def last8 (l : List Word) : Window := let g := fun (k : Nat) => l.getD (l.length - k) 0; ⟨g 8, g 7, g 6, g 5, g 4, g 3, g 2, g 1⟩
theorem expand_word (n i : Nat) (l : List Word) (h8 : 8 ≤ i) (e : l.length = i) (t : Nat) (h : i ≤ t ∧ t < i + n) :
    let L := l ++ AES.expandFrom n i (last8 l)
    L.getD t 0 = L.getD (t - 8) 0 ^^^ (if t % 8 = 0 then AES.subWord (AES.rotWord (L.getD (t - 1) 0)) ^^^ AES.rcon (t / 8) else if t % 8 = 4 then AES.subWord (L.getD (t - 1) 0) else L.getD (t - 1) 0) := by
  induction n generalizing i l with
  | zero => omega
  | succ n ih =>
    dsimp only at ih ⊢
    have q : last8 (l ++ [AES.nextWord i (last8 l)]) = ⟨(last8 l).w1, (last8 l).w2, (last8 l).w3, (last8 l).w4, (last8 l).w5, (last8 l).w6, (last8 l).w7, AES.nextWord i (last8 l)⟩ := by
      generalize AES.nextWord i (last8 l) = W
      have a : ∀ (k : Nat), 1 < k → k ≤ 8 → (l ++ [W]).getD (i + 1 - k) 0 = l.getD (i - (k - 1)) 0 := fun k h1 h2 => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, show i + 1 - k = i - (k - 1) by omega]
      have z : (l ++ [W]).getD (i + 1 - 1) 0 = W := by rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), e, Nat.sub_self]; rfl
      have n : (l ++ [W]).length = i + 1 := by simp [e]
      unfold last8; dsimp only; rw [n, e, a 8 (by omega) (by omega), a 7 (by omega) (by omega), a 6 (by omega) (by omega), a 5 (by omega) (by omega), a 4 (by omega) (by omega), a 3 (by omega) (by omega), a 2 (by omega) (by omega), z]
    have s : l ++ AES.expandFrom (n + 1) i (last8 l) = (l ++ [AES.nextWord i (last8 l)]) ++ AES.expandFrom n (i + 1) (last8 (l ++ [AES.nextWord i (last8 l)])) := by rw [q, AES.expandFrom, List.append_assoc]; rfl
    rw [s]
    by_cases c : t = i
    · subst c
      have a : ∀ (k : Nat), 0 < k → k ≤ 8 → ((l ++ [AES.nextWord t (last8 l)]) ++ AES.expandFrom n (t + 1) (last8 (l ++ [AES.nextWord t (last8 l)]))).getD (t - k) 0 = l.getD (l.length - k) 0 := fun k h1 h2 => by
        rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, e]
      rw [a 8 (by omega) (by omega), a 1 (by omega) (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), e, Nat.sub_self]
      show AES.nextWord t (last8 l) = _; unfold AES.nextWord last8; dsimp only; rw [e]
    · exact ih (i + 1) _ (by omega) (by simp [e]) (by omega)
def w (K : Key) (i : Nat) : Word := (AES.keyExpansion K).getD i 0
theorem w_next (K : Key) {i : Nat} (h : 8 ≤ i ∧ i < 60) : w K i = w K (i - 8) ^^^ (if i % 8 = 0 then AES.subWord (AES.rotWord (w K (i - 1))) ^^^ AES.rcon (i / 8) else if i % 8 = 4 then AES.subWord (w K (i - 1)) else w K (i - 1)) := by
  have q := expand_word 52 8 [K.w0, K.w1, K.w2, K.w3, K.w4, K.w5, K.w6, K.w7] (by decide) rfl i ⟨h.1, by omega⟩
  have e : AES.keyExpansion K = [K.w0, K.w1, K.w2, K.w3, K.w4, K.w5, K.w6, K.w7] ++ AES.expandFrom 52 8 (last8 [K.w0, K.w1, K.w2, K.w3, K.w4, K.w5, K.w6, K.w7]) := by unfold AES.keyExpansion last8; rfl
  unfold w; rw [e]; exact q
/-- byte r of a word -/
def wb (a : Word) : Nat → UInt8 | 0 => a.b0 | 1 => a.b1 | 2 => a.b2 | _ => a.b3
/-- byte t of all round keys -/
def kb (K : Key) (t : Nat) : UInt8 := wb (w K (t / 4)) (t % 4)
theorem wb_xor (a b : Word) (r : Nat) : wb (a ^^^ b) r = wb a r ^^^ wb b r := by unfold wb; split <;> rfl
theorem wb_sub (a : Word) (r : Nat) : wb (AES.subWord a) r = AES.sbox (wb a r) := by unfold wb AES.subWord Word.map; split <;> dsimp only
theorem wb_rot (a : Word) {r : Nat} (h : r < 4) : wb (AES.rotWord a) r = wb a ((r + 1) % 4) := by rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
theorem wb_rcon (i r : Nat) : wb (AES.rcon i) r = if r = 0 then AES.rconByte i else 0 := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => rw [ite_eq_right (by omega)]; rfl
def sideb (K : Key) (t : Nat) : UInt8 := if t % 32 < 4 then AES.sbox (kb K (t / 4 * 4 - 4 + (t + 1) % 4)) else if 16 ≤ t % 32 ∧ t % 32 < 20 then AES.sbox (kb K (t - 4)) else kb K (t - 4)
def roundb (t : Nat) : UInt8 := if t % 32 = 0 then AES.rconByte (t / 32) else 0
theorem kb_next (K : Key) {t : Nat} (h : 32 ≤ t ∧ t < 240) : kb K t = kb K (t - 32) ^^^ sideb K t ^^^ roundb t := by
  have e8 : kb K (t - 32) = wb (w K (t / 4 - 8)) (t % 4) := by unfold kb; rw [show (t - 32) / 4 = t / 4 - 8 by omega, show (t - 32) % 4 = t % 4 by omega]
  have e4 : kb K (t - 4) = wb (w K (t / 4 - 1)) (t % 4) := by unfold kb; rw [show (t - 4) / 4 = t / 4 - 1 by omega, show (t - 4) % 4 = t % 4 by omega]
  have e1 : kb K (t / 4 * 4 - 4 + (t + 1) % 4) = wb (w K (t / 4 - 1)) ((t % 4 + 1) % 4) := by unfold kb; rw [show (t / 4 * 4 - 4 + (t + 1) % 4) / 4 = t / 4 - 1 by omega, show (t / 4 * 4 - 4 + (t + 1) % 4) % 4 = (t % 4 + 1) % 4 by omega]
  unfold sideb roundb; rw [e8, e4, e1]; unfold kb
  rw [w_next K (i := t / 4) (by omega), wb_xor]
  by_cases c0 : t % 32 < 4
  · rw [ite_eq_left (show t / 4 % 8 = 0 by omega), ite_eq_left c0, wb_xor, wb_sub, wb_rot _ (by omega), wb_rcon, show t / 4 / 8 = t / 32 by omega]
    simp only [show (t % 4 = 0) = (t % 32 = 0) from propext (by omega), UInt8.xor_assoc]
  · rw [ite_eq_right (show ¬ t / 4 % 8 = 0 by omega), ite_eq_right c0, ite_eq_right (show ¬ t % 32 = 0 by omega), UInt8.xor_zero]
    by_cases c1 : 16 ≤ t % 32 ∧ t % 32 < 20
    · rw [ite_eq_left (show t / 4 % 8 = 4 by omega), ite_eq_left c1, wb_sub]
    · rw [ite_eq_right (show ¬ t / 4 % 8 = 4 by omega), ite_eq_right c1]
/-! ## The program -/
/-- from cell `a` on lie the bytes f 0, f 1, .., n of them -/
def Has (b : Buf) (a : Nat) (f : Nat → UInt8) (n : Nat) : Prop := ∀ (t : Nat) (i : UInt64), t < n → i.toNat = a + t → bget b i = (f t).toUInt64
theorem num {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by simp; omega
theorem side_is (x : List UInt8) (K : Key) {b : Buf} (l : b.length = 912) {t : Nat} (h : 32 ≤ t ∧ t < 240) (H : Has b 160 (kb K) t) :
    ((side x (UInt64.ofNat t) b).length = 912) ∧ (∀ (i : UInt64), 32 ≤ i.toNat → bget (side x (UInt64.ofNat t) b) i = if 32 = i then (sideb K t).toUInt64 else bget b i) := by
  have n := num (show t < 2 ^ 64 by omega)
  have j : (UInt64.ofNat t % 32).toNat = t % 32 := by rw [UInt64.toNat_mod, n]; rfl
  have c0 : (UInt64.ofNat t % 32 < 4) = (t % 32 < 4) := by rw [UInt64.lt_iff_toNat_lt, j]; rfl
  have c1 : (16 ≤ UInt64.ofNat t % 32) = (16 ≤ t % 32) := by rw [UInt64.le_iff_toNat_le, j]; rfl
  have c2 : (UInt64.ofNat t % 32 < 20) = (t % 32 < 20) := by rw [UInt64.lt_iff_toNat_lt, j]; rfl
  have r4 : bget b (156 + UInt64.ofNat t) = (kb K (t - 4)).toUInt64 := H _ _ (by omega) (by rw [UInt64.toNat_add, n]; simp; omega)
  have r1 : bget b (156 + UInt64.ofNat t / 4 * 4 + (UInt64.ofNat t + 1) % 4) = (kb K (t / 4 * 4 - 4 + (t + 1) % 4)).toUInt64 := H _ _ (by omega) (by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, n]; simp; omega)
  unfold side; simp only [Bool.and_eq_true, decide_eq_true_eq, c0, c1, c2]; rw [r4, r1]; unfold sideb
  have z : (32 : UInt64).toNat < b.length := by rw [l]; decide
  split
  · have q := sbox_is x (kb K (t / 4 * 4 - 4 + (t + 1) % 4)) 32 b (by omega); exact ⟨q.1.trans l, fun i hi => by rw [q.2 i hi]; simp only [z, and_true]⟩
  · split
    · have q := sbox_is x (kb K (t - 4)) 32 b (by omega); exact ⟨q.1.trans l, fun i hi => by rw [q.2 i hi]; simp only [z, and_true]⟩
    · exact ⟨by simp [bset, l], fun i _ => by rw [bget_set]; simp only [z, and_true]⟩
theorem round_is (x : List UInt8) {t : Nat} (h : 32 ≤ t ∧ t < 240) : round x (UInt64.ofNat t) = (roundb t).toUInt64 := by
  have : ∀ (t : Fin 240), 32 ≤ t.1 → round [] (UInt64.ofNat t.1) = (roundb t.1).toUInt64 := by decide +kernel
  exact this ⟨t, h.2⟩ h.1
theorem grow_is (x : List UInt8) (K : Key) (n t : Nat) (e : t + n = 240) (h : 32 ≤ t) {b : Buf} (l : b.length = 912) (H : Has b 160 (kb K) t) :
    ((grow n x (UInt64.ofNat t) b).length = 912) ∧ (Has (grow n x (UInt64.ofNat t) b) 160 (kb K) 240) ∧ (∀ (i : UInt64), 400 ≤ i.toNat → bget (grow n x (UInt64.ofNat t) b) i = bget b i) := by
  induction n generalizing t b with
  | zero => obtain rfl : t = 240 := by omega
            exact ⟨l, H, fun _ _ => rfl⟩
  | succ n ih =>
    have m := num (show t < 2 ^ 64 by omega)
    obtain ⟨l1, c⟩ := side_is x K l ⟨h, by omega⟩ H
    have p : (160 + UInt64.ofNat t).toNat = 160 + t := by rw [UInt64.toNat_add, m]; simp; omega
    have old : bget (side x (UInt64.ofNat t) b) (128 + UInt64.ofNat t) = (kb K (t - 32)).toUInt64 := by
      have p : (128 + UInt64.ofNat t).toNat = 128 + t := by rw [UInt64.toNat_add, m]; simp; omega
      rw [c _ (by omega), ite_eq_right fun q => by have := congrArg UInt64.toNat q; rw [p] at this; simp at this; omega]; exact H _ _ (by omega) (by omega)
    have new : bget (side x (UInt64.ofNat t) b) (128 + UInt64.ofNat t) ^^^ bget (side x (UInt64.ofNat t) b) 32 ^^^ round x (UInt64.ofNat t) = (kb K t).toUInt64 := by
      rw [old, c 32 (by decide), ite_eq_left rfl, round_is x ⟨h, by omega⟩, kb_next K ⟨h, by omega⟩]; simp
    rw [grow, new, show UInt64.ofNat t + 1 = UInt64.ofNat (t + 1) by simp]
    obtain ⟨a1, a2, a3⟩ := ih (t + 1) (by omega) (by omega) (b := bset (side x (UInt64.ofNat t) b) (160 + UInt64.ofNat t) (kb K t).toUInt64) (by simp [bset, l1]) fun s i hs hi => by
      rw [bget_set]; by_cases q : s = t
      · subst q; rw [ite_eq_left ⟨UInt64.toNat_inj.1 (by omega), by omega⟩]
      · rw [ite_eq_right fun q' => by have := congrArg UInt64.toNat q'.1; omega, c i (by omega), ite_eq_right fun q' => by have := congrArg UInt64.toNat q'; simp at this; omega]; exact H s i (by omega) hi
    refine ⟨a1, a2, fun i hi => ?_⟩
    rw [a3 i hi, bget_set, ite_eq_right fun q' => by have := congrArg UInt64.toNat q'.1; omega, c i (by omega), ite_eq_right fun q' => by have := congrArg UInt64.toNat q'; simp at this; omega]
end Seal
