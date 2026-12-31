-- SPDX-License-Identifier: GPL-2.0-only
import CallNumbers
/-! # nano/next/call.lean: `wc`: the numbers of a file are kept, and the lines -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq w4_eq)
open Operands (How Takes takes)
open Brain (w4 cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
theorem digit_front (n : Nat) (r : Text) : ∃ c q, digits n ++ r = c :: q ∧ c ≠ 32 := by
  have h := (digits_all n).1; have p : digits n ≠ [] := by rw [digits]; split <;> simp
  cases hd : digits n with
  | nil => exact absurd hd p
  | cons c q => rw [hd] at h; have := h c (by simp); exact ⟨c, q ++ r, rfl, fun z => by rw [z] at this; exact absurd this (by unfold isDigit; decide)⟩
theorem padded_read {x : List UInt8} {i e : UInt64} {w n : Nat} {r : Text} (h : Seg x i e (padded w n ++ r)) (hr : ∃ c q, r = c :: q ∧ ¬ isDigit c) (hn : n < 10 ^ 18) :
    (num 20 x (blank (len' x) x i) 0).v.toNat = n ∧ Seg x (num 20 x (blank (len' x) x i) 0).i e r := by
  unfold padded at h; rw [List.append_assoc] at h
  have f := h.fuel; simp only [List.length_append, List.length_replicate] at f
  have p : 0 < (digits n).length := List.length_pos_iff.2 (by rw [digits]; split <;> simp)
  have b := blank_eq _ (len' x) h (digit_front n r) (by omega)
  have q := num_eq (digits n) 20 0 b (digits_all n).1 hr (by have := digits_len 18 n hn; omega) (by rw [show (0 : UInt64).toNat = 0 from rfl, (digits_all n).2]; omega)
  rw [show (0 : UInt64).toNat = 0 from rfl, (digits_all n).2] at q; exact q
/-- **the three numbers** that `wc` gives for a file, 4 bytes each -/
theorem three_is {x : List UInt8} {i e : UInt64} {a b c : Nat} (h : Seg x i e (padded 7 a ++ ([32] ++ (padded 7 b ++ ([32] ++ (padded 7 c ++ [10])))))) (ha : a < 10 ^ 18) (hb : b < 10 ^ 18) (hc : c < 10 ^ 18) (o : Text) : three x i o = o ++ (le4 a ++ (le4 b ++ le4 c)) := by
  have sp : ∀ w n r, ∃ k, [32] ++ (padded w n ++ r) = padded k n ++ r := fun w n r => ⟨max w (digits n).length + 1, by
    unfold padded; rw [show max w (digits n).length + 1 - (digits n).length = (w - (digits n).length) + 1 by omega, List.replicate_succ]; rfl⟩
  obtain ⟨p1, p2⟩ := padded_read h ⟨32, _, rfl, by unfold isDigit; decide⟩ ha
  obtain ⟨k1, e1⟩ := sp 7 b ([32] ++ (padded 7 c ++ [10])); rw [e1] at p2
  obtain ⟨q1, q2⟩ := padded_read p2 ⟨32, _, rfl, by unfold isDigit; decide⟩ hb
  obtain ⟨k2, e2⟩ := sp 7 c [10]; rw [e2] at q2
  obtain ⟨r1, -⟩ := padded_read q2 ⟨10, _, rfl, by unfold isDigit; decide⟩ hc
  unfold three; dsimp only; rw [w4_eq, w4_eq, w4_eq, p1, q1, r1]; simp only [List.append_assoc]
/-! ## The lines -/
/-- where the name is, or 0; the name; newlines, words, bytes -/
structure Row where
  k : UInt64
  nm : Text
  a : Nat
  b : Nat
  c : Nat
def Row.enc (r : Row) : Text := le4 r.k.toNat ++ (le4 r.a ++ (le4 r.b ++ le4 r.c))
def Row.Ok (x : List UInt8) (r : Row) : Prop := (r.k.toNat < 2 ^ 32 ∧ r.a < 2 ^ 32 ∧ r.b < 2 ^ 32 ∧ r.c < 2 ^ 32) ∧ (r.k = 0 → r.nm = txt "total") ∧ (r.k ≠ 0 → Seg x r.k (past x r.k - 1) r.nm)
def colT (f y : UInt64) (w v : Nat) : Text := if y = 0 then [] else (if f = 0 then [] else [32]) ++ padded w v
def Row.text (l : UInt64) (w : Nat) (r : Row) : Text := colT 0 (l &&& 4) w r.a ++ colT (l &&& 4) (l &&& 8) w r.b ++ colT (l &&& 12) (l &&& 16) w r.c ++ colT (l &&& 28) (l &&& 32) w r.c ++ [32] ++ r.nm ++ [10]
theorem col_eq (x : List UInt8) (f y w v : UInt64) (o : Text) (hw : w.toNat ≤ 4096) : col x f y w v o = o ++ colT f y w.toNat v.toNat := by
  unfold col colT; by_cases h : y = 0
  · rw [if_pos (by rw [h]; rfl), if_pos h, List.append_nil]
  · rw [if_neg (by simpa using h), if_neg h, decPad_eq _ _ _ _ hw]
    by_cases g : f = 0
    · rw [if_pos (by rw [g]; rfl), if_pos g]; simp
    · rw [if_neg (by simpa using g), if_neg g, put_eq]; simp
theorem b4_at {p s : Text} {n : Nat} {i : UInt64} (hi : i.toNat = p.length) (hn : n < 2 ^ 32) (hl : p.length + 4 < 2 ^ 32) : (b4 (p ++ (le4 n ++ s)) i).toNat = n := by
  have r : ∀ (j : UInt64) (k : Nat) (hk : k < 4), j.toNat = p.length + k → rd (p ++ (le4 n ++ s)) j = ((le4 n)[k]'hk).toUInt64 := fun j k hk h => by
    unfold rd; rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]; rfl
  unfold b4
  rw [r i 0 (by decide) (by omega), r (i + 1) 1 (by decide) (by rw [UInt64.toNat_add]; show (_ + 1) % _ = _; omega), r (i + 2) 2 (by decide) (by rw [UInt64.toNat_add]; show (_ + 2) % _ = _; omega), r (i + 3) 3 (by decide) (by rw [UInt64.toNat_add]; show (_ + 3) % _ = _; omega)]
  simp [le4]; omega
theorem lines_ok {x : List UInt8} (hx : x.length < 2 ^ 32) (l w : UInt64) (hw : w.toNat ≤ 4096) (rs : List Row) : ∀ (n : Nat) (p : Text) (i : UInt64) (o : Text), (∀ r ∈ rs, r.Ok x) → i.toNat = p.length → rs.length < n → p.length + 16 * rs.length < 2 ^ 31 →
    lines n x (p ++ rs.flatMap Row.enc) i l w o = o ++ rs.flatMap (Row.text l w.toNat) := by
  induction rs with
  | nil =>
    intro n p i o _ hi hn hl
    cases n with | zero => simp at hn | succ n =>
      unfold lines; rw [if_neg (by rw [List.flatMap_nil, List.append_nil, UInt64.lt_iff_toNat_lt, Parse.len_eq (by simp at hl; omega)]; omega)]; simp
  | cons r rs ih =>
    intro n p i o ok hi hn hl
    cases n with | zero => simp at hn | succ n =>
      simp only [List.length_cons] at hl hn
      obtain ⟨⟨k1, k2, k3, k4⟩, k5, k6⟩ := ok r (by simp)
      have E : p ++ (r :: rs).flatMap Row.enc = p ++ (le4 r.k.toNat ++ (le4 r.a ++ (le4 r.b ++ (le4 r.c ++ rs.flatMap Row.enc)))) := by simp [Row.enc]
      have el : ∀ m, (le4 m).length = 4 := fun _ => rfl
      have fl : ∀ q : List Row, (q.flatMap Row.enc).length = 16 * q.length := fun q => by induction q with | nil => rfl | cons a q ih => rw [List.flatMap_cons, List.length_append, ih]; simp only [Row.enc, List.length_append, el, List.length_cons]; omega
      have add : ∀ k : UInt64, k.toNat ≤ 16 → (i + k).toNat = p.length + k.toNat := fun k h => by rw [UInt64.toNat_add, hi]; omega
      have v0 : b4 (p ++ (r :: rs).flatMap Row.enc) i = r.k := UInt64.toNat_inj.1 (by rw [E]; exact b4_at hi k1 (by omega))
      have v4 : (b4 (p ++ (r :: rs).flatMap Row.enc) (i + 4)).toNat = r.a := by
        rw [E, ← List.append_assoc p]; exact b4_at (by rw [add 4 (by decide), List.length_append, el]; rfl) k2 (by rw [List.length_append, el]; omega)
      have v8 : (b4 (p ++ (r :: rs).flatMap Row.enc) (i + 8)).toNat = r.b := by
        rw [E, ← List.append_assoc p, ← List.append_assoc (p ++ _)]; exact b4_at (by rw [add 8 (by decide), List.length_append, List.length_append, el, el]; rfl) k3 (by rw [List.length_append, List.length_append, el, el]; omega)
      have v12 : (b4 (p ++ (r :: rs).flatMap Row.enc) (i + 12)).toNat = r.c := by
        rw [E, ← List.append_assoc p, ← List.append_assoc (p ++ _), ← List.append_assoc ((p ++ _) ++ _)]; exact b4_at (by rw [add 12 (by decide), List.length_append, List.length_append, List.length_append, el, el, el]; rfl) k4 (by rw [List.length_append, List.length_append, List.length_append, el, el, el]; omega)
      unfold lines; rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, Parse.len_eq (by rw [List.length_append, fl]; simp; omega), List.length_append, fl]; simp; omega)]
      dsimp only
      rw [col_eq _ _ _ _ _ _ hw, col_eq _ _ _ _ _ _ hw, col_eq _ _ _ _ _ _ hw, col_eq _ _ _ _ _ _ hw, v0, v4, v8, v12]
      have nm : ∀ o : Text, (if (r.k == 0) = true then puts o "total" else cut (len' x) x r.k (past x r.k - 1) o) = o ++ r.nm := fun o => by
        by_cases z : r.k = 0
        · rw [if_pos (by simpa using z), k5 z]; exact puts_eq _ _ _ rfl
        · rw [if_neg (by simpa using z)]; exact cut_at (k6 z) o
      rw [nm, put_eq, put_eq]
      have := ih n (p ++ r.enc) (i + 16) (o ++ r.text l w.toNat) (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (by rw [add 16 (by decide), List.length_append]; rfl) (by omega) (by rw [List.length_append, show r.enc.length = 16 from rfl]; omega)
      rw [List.append_assoc p, ← List.flatMap_cons] at this
      refine Eq.trans ?_ (this.trans (by rw [List.flatMap_cons, List.append_assoc]))
      congr 1
      simp only [Row.text, List.append_assoc]; rfl
def Row.nth (r : Row) (j : Nat) : Nat := if j = 4 then r.a else if j = 8 then r.b else r.c
theorem sum_ok (j : UInt64) (hj : j = 4 ∨ j = 8 ∨ j = 12) (rs : List Row) : ∀ (n : Nat) (p : Text) (i a : UInt64), (∀ r ∈ rs, r.a < 2 ^ 32 ∧ r.b < 2 ^ 32 ∧ r.c < 2 ^ 32) → i.toNat = p.length + j.toNat → rs.length < n → p.length + 16 * rs.length < 2 ^ 31 → a.toNat + (rs.map fun r => r.nth j.toNat).sum < 2 ^ 64 →
    (sum n (p ++ rs.flatMap Row.enc) i a).toNat = a.toNat + (rs.map fun r => r.nth j.toNat).sum := by
  have fl : ∀ q : List Row, (q.flatMap Row.enc).length = 16 * q.length := fun q => by induction q with | nil => rfl | cons a q ih => rw [List.flatMap_cons, List.length_append, ih]; show 16 + _ = _; simp only [List.length_cons]; omega
  have j12 : j.toNat ≤ 12 := by rcases hj with rfl | rfl | rfl <;> decide
  induction rs with
  | nil =>
    intro n p i a _ hi hn hl _
    cases n with | zero => simp at hn | succ n =>
      unfold sum; rw [if_neg (by rw [List.flatMap_nil, List.append_nil, UInt64.lt_iff_toNat_lt, Parse.len_eq (by simp at hl; omega)]; omega)]; simp
  | cons r rs ih =>
    intro n p i a ok hi hn hl hs
    cases n with | zero => simp at hn | succ n =>
      simp only [List.length_cons] at hl hn; simp only [List.map_cons, List.sum_cons] at hs ⊢
      obtain ⟨k2, k3, k4⟩ := ok r (by simp)
      have el : ∀ m, (le4 m).length = 4 := fun _ => rfl
      have v : (b4 (p ++ (r :: rs).flatMap Row.enc) i).toNat = r.nth j.toNat := by
        have E : p ++ (r :: rs).flatMap Row.enc = p ++ (le4 r.k.toNat ++ (le4 r.a ++ (le4 r.b ++ (le4 r.c ++ rs.flatMap Row.enc)))) := by simp [Row.enc]
        rcases hj with rfl | rfl | rfl
        · rw [E, ← List.append_assoc p]; exact b4_at (by rw [hi, List.length_append, el]; rfl) k2 (by rw [List.length_append, el]; omega)
        · rw [E, ← List.append_assoc p, ← List.append_assoc (p ++ _)]; exact b4_at (by rw [hi, List.length_append, List.length_append, el, el]; rfl) k3 (by rw [List.length_append, List.length_append, el, el]; omega)
        · rw [E, ← List.append_assoc p, ← List.append_assoc (p ++ _), ← List.append_assoc ((p ++ _) ++ _)]; exact b4_at (by rw [hi, List.length_append, List.length_append, List.length_append, el, el, el]; rfl) k4 (by rw [List.length_append, List.length_append, List.length_append, el, el, el]; omega)
      unfold sum; rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, Parse.len_eq (by rw [List.length_append, fl]; simp; omega), List.length_append, fl]; simp; omega)]
      have s : (a + b4 (p ++ (r :: rs).flatMap Row.enc) i).toNat = a.toNat + r.nth j.toNat := by rw [UInt64.toNat_add, v]; omega
      have := ih n (p ++ r.enc) (i + 16) (a + b4 (p ++ (r :: rs).flatMap Row.enc) i) (fun q hq => ok q (List.mem_cons_of_mem _ hq)) (by rw [UInt64.toNat_add, hi, List.length_append]; show (_ + 16) % _ = _ + 16 + _; omega) (by omega) (by rw [List.length_append, show r.enc.length = 16 from rfl]; omega) (by rw [s]; omega)
      rw [List.append_assoc p, ← List.flatMap_cons, s] at this; rw [this]; omega
/-! ## Which columns are asked for -/
theorem and_pow (n k : Nat) : n &&& 2 ^ k = (n.testBit k).toNat * 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  cases h : n.testBit k
  · by_cases q : k = i
    · subst q; simp [h]
    · simp [q]
  · by_cases q : k = i
    · subst q; simp [h]
    · simp [q, Nat.testBit_two_pow]
theorem and_or (a b c : UInt64) : a &&& b ||| a &&& c = a &&& (b ||| c) := UInt64.toBitVec_inj.1 BitVec.and_or_distrib_left.symm
theorem and_bit (b : UInt64) (k : Nat) (hk : k < 64) : b &&& UInt64.ofNat (2 ^ k) = 0 ∨ b &&& UInt64.ofNat (2 ^ k) = UInt64.ofNat (2 ^ k) := by
  have p : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have q : (UInt64.ofNat (2 ^ k)).toNat = 2 ^ k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt p]
  have : (b &&& UInt64.ofNat (2 ^ k)).toNat = (b.toNat.testBit k).toNat * 2 ^ k := by rw [UInt64.toNat_and, q, and_pow]
  cases h : b.toNat.testBit k
  · exact .inl (UInt64.toNat_inj.1 (by rw [this, h]; simp))
  · exact .inr (UInt64.toNat_inj.1 (by rw [this, h, q]; simp))
def cond (p : Prop) [Decidable p] (k : UInt64) : UInt64 := if p then 0 else k
theorem and_60 (b : UInt64) : b &&& 60 = cond (b &&& 4 = 0) 4 ||| cond (b &&& 8 = 0) 8 ||| cond (b &&& 16 = 0) 16 ||| cond (b &&& 32 = 0) 32 := by
  have e : ∀ k, (b &&& k = 0 ∨ b &&& k = k) → cond (b &&& k = 0) k = b &&& k := fun k h => by unfold cond; split; rename_i q; exact q.symm; exact (h.resolve_left (by assumption)).symm
  rw [e 4 (and_bit b 2 (by decide)), e 8 (and_bit b 3 (by decide)), e 16 (and_bit b 4 (by decide)), e 32 (and_bit b 5 (by decide)), and_or, and_or, and_or]; rfl
/-- the letters of `wc` in the order of its columns -/
def asked (l : List (UInt8 × Text)) : Text := let a := (txt "lwmc").filter fun c => (valueOf c l).isSome; if a = [] then txt "lwc" else a
def chosen (l : List (UInt8 × Text)) : UInt64 := if bits l 0 &&& 60 = 0 then 44 else bits l 0 &&& 60
def Row.of (r : Row) (c : UInt8) : Nat := if c = 108 then r.a else if c = 119 then r.b else r.c
theorem columns (l : List (UInt8 × Text)) : (∀ (w : Nat) (r : Row), r.text (chosen l) w = [32].intercalate ((asked l).map fun c => padded w (r.of c)) ++ [32] ++ r.nm ++ [10]) ∧ ((asked l).length = 1 ↔ (chosen l = 4 ∨ chosen l = 8 ∨ chosen l = 16 ∨ chosen l = 32)) := by
  have h : ∀ c m, (∀ b : UInt8, bitB b &&& m = 0 ↔ b ≠ c) → ((valueOf c l).isSome = !decide (bits l 0 &&& m = 0)) := fun c m hm => by
    have := bit_of c m hm l; cases hv : valueOf c l with
    | none => rw [this.2 hv]; rfl
    | some a => rw [decide_eq_false (fun q => by have := this.1 q; rw [hv] at this; cases this)]; rfl
  unfold asked chosen; dsimp only
  rw [and_60, show txt "lwmc" = [108, 119, 109, 99] from rfl, show txt "lwc" = [108, 119, 99] from rfl]
  simp only [List.filter_cons, List.filter_nil, h 108 4 (masks (108, 4) (by simp)), h 119 8 (masks (119, 8) (by simp)), h 109 16 (masks (109, 16) (by simp)), h 99 32 (masks (99, 32) (by simp))]
  generalize bits l 0 &&& 4 = b4; generalize bits l 0 &&& 8 = b8; generalize bits l 0 &&& 16 = b16; generalize bits l 0 &&& 32 = b32
  by_cases q4 : b4 = 0 <;> by_cases q8 : b8 = 0 <;> by_cases q16 : b16 = 0 <;> by_cases q32 : b32 = 0 <;>
    refine ⟨fun w r => ?_, ?_⟩ <;> simp +decide [q4, q8, q16, q32, cond, Row.text, colT, Row.of, List.intercalate]
end Call
