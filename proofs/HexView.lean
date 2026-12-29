-- SPDX-License-Identifier: GPL-2.0-only
import ProgramHex
import Hex
/-! # nano/hex.lean does what spec/Hex.lean says -/
namespace Tool.hex
theorem digit_eq (a : UInt64) (h : a.toNat < 16) : (digit a).toUInt8 = Hex.digit a.toNat := by
  have : ∀ k : Fin 16, (digit (UInt64.ofNat k.1)).toUInt8 = Hex.digit k.1 := by decide +kernel
  have := this ⟨a.toNat, h⟩; simpa using this
theorem two_eq (x : List UInt8) (b : UInt64) (o : List UInt8) (h : b.toNat < 256) : two x b o = o ++ [Hex.digit (b.toNat / 16), Hex.digit (b.toNat % 16)] := by
  have e1 : (b >>> 4).toNat = b.toNat / 16 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have e2 : (b &&& 15).toNat = b.toNat % 16 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4
  rw [two, put_eq, put_eq, digit_eq _ (by rw [e1]; omega), digit_eq _ (by rw [e2]; omega), e1, e2]; simp
theorem numbers_eq (n : Nat) : n ≤ 16 → ∀ (l r : List UInt8) (x : List UInt8) (i j e : UInt64) (o : List UInt8), Seg x i j l → Seg x j e r → l.length ≤ n → (l.length < n → r = []) →
    numbers n x i e o = o ++ l.flatMap Hex.byte ++ List.replicate (3 * (n - l.length)) 32 := by
  have none' : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : List UInt8), e.toNat ≤ i.toNat → i.toNat + n < 2 ^ 33 → numbers n x i e o = o ++ List.replicate (3 * n) 32 := by
    intro n; induction n with
    | zero => intro x i e o _ _; simp [numbers]
    | succ n ih =>
      intro x i e o h h2
      have a : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [numbers, if_neg (by rw [lt64]; omega), ih _ _ _ _ (by rw [a]; omega) (by rw [a]; omega), show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, List.replicate_succ]; simp [put]
  induction n with
  | zero => intro _ l r x i j e o _ _ h _; simp [numbers, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]
  | succ n ih =>
    intro hn l r x i j e o h h' h1 h2
    cases l with
    | nil =>
             have r0 := h2 (by simp); subst r0; have a := h.le; have b := h'.le; simp at a b; rw [none' _ _ _ _ _ (by omega) (by have := h'.1; omega)]; simp
    | cons b l =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      have a := h'.le; have c := h.le; simp at c
      have hb := b.toNat_lt
      rw [numbers, if_pos (by rw [lt64]; omega), ih (by omega) l r x _ j e _ g3 h' (by simpa using h1) (fun z => h2 (by simp; omega)), two_eq _ _ _ (by rw [g2]; simpa using hb), g2]
      simp [Hex.byte, put]
theorem letters_eq (n : Nat) : ∀ (l r : List UInt8) (x : List UInt8) (i j e : UInt64) (o : List UInt8), Seg x i j l → Seg x j e r → l.length ≤ n → (l.length < n → r = []) →
    letters n x i e o = o ++ l.map (fun b => if 32 < b ∧ b < 127 then b else 46) := by
  induction n with
  | zero => intro l r x i j e o _ _ h _; simp [letters, List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)]
  | succ n ih =>
    intro l r x i j e o h h' h1 h2
    cases l with
    | nil => have r0 := h2 (by simp); subst r0; have a := h.le; have b := h'.le; simp at a b; rw [letters, if_neg (by rw [lt64]; omega)]; simp
    | cons b l =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      have a := h'.le; have c := h.le; simp at c
      have q : ∀ b : UInt8, (if (32 < b.toUInt64 && b.toUInt64 < 127) = true then b.toUInt64 else 46).toUInt8 = if 32 < b ∧ b < 127 then b else 46 := allBytes (by decide +kernel)
      rw [letters, if_pos (by rw [lt64]; omega), ih l r x _ j e _ g3 h' (by simpa using h1) (fun z => h2 (by simp; omega)), g2, put_eq, q]; simp
theorem place_eq (x : List UInt8) (p : UInt64) (o : List UInt8) : place x p o = o ++ [Hex.digit (p.toNat / 65536 % 16), Hex.digit (p.toNat / 4096 % 16), Hex.digit (p.toNat / 256 % 16), Hex.digit (p.toNat / 16 % 16), Hex.digit (p.toNat % 16)] := by
  have e1 : ((p >>> 16) &&& 15).toNat = p.toNat / 65536 % 16 := by rw [UInt64.toNat_and, UInt64.toNat_shiftRight]; have := Nat.and_two_pow_sub_one_eq_mod (p.toNat >>> 16) 4; simp [Nat.shiftRight_eq_div_pow] at this ⊢; exact this
  have e2 : ((p >>> 8) &&& 255).toNat = p.toNat / 256 % 256 := by rw [UInt64.toNat_and, UInt64.toNat_shiftRight]; have := Nat.and_two_pow_sub_one_eq_mod (p.toNat >>> 8) 8; simp [Nat.shiftRight_eq_div_pow] at this ⊢; exact this
  have e3 : (p &&& 255).toNat = p.toNat % 256 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod p.toNat 8
  rw [place, two_eq _ _ _ (by rw [e3]; omega), two_eq _ _ _ (by rw [e2]; omega), put_eq, digit_eq _ (by rw [e1]; omega), e1, e2, e3]
  rw [show p.toNat / 256 % 256 / 16 = p.toNat / 4096 % 16 by omega, show p.toNat / 256 % 256 % 16 = p.toNat / 256 % 16 by omega, show p.toNat % 256 / 16 = p.toNat / 16 % 16 by omega, show p.toNat % 256 % 16 = p.toNat % 16 by omega]; simp
theorem lines_eq (n : Nat) : ∀ (l : List UInt8) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → 1 ≤ i.toNat → lines n x i e o = o ++ Hex.rows (i.toNat - 1) l := by
  induction n with
  | zero => intro l x i e o _ h _; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h), Hex.rows]; simp [lines]
  | succ n ih =>
    intro l x i e o h hn hi
    by_cases hl : l = []
    · subst hl; rw [lines, if_neg h.nil, Hex.rows]; simp
    · have p1 := List.length_pos_iff.2 hl
      rw [← List.take_append_drop 16 l] at h
      obtain ⟨j, h1, h2⟩ := h.append
      have a := h1.le; have b := h2.le; simp only [List.length_take, List.length_drop] at a b
      have hd : 16 < l.length ∨ l.drop 16 = [] := by by_cases q : 16 < l.length; exact .inl q; exact .inr (List.drop_eq_nil_of_le (by omega))
      have s16 : l.drop 16 ≠ [] → Seg x (i + 16) e (l.drop 16) := fun q => by
        have : 16 < l.length := hd.resolve_right q
        rw [show i + 16 = j from UInt64.toNat_inj.1 (by rw [UInt64.toNat_add]; simp; omega)]; exact h2
      rw [lines, if_pos (by rw [lt64]; omega), Hex.rows, dif_neg hl]
      have short : (l.take 16).length < 16 → l.drop 16 = [] := fun q => List.drop_eq_nil_of_le (by simp at q; omega)
      rw [numbers_eq 16 (by decide) _ _ _ _ j e _ h1 h2 (by simp; omega) short, letters_eq 16 _ _ _ _ j e _ h1 h2 (by simp; omega) short, place_eq, show (i - 1).toNat = i.toNat - 1 by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using hi))]; rfl]
      have rep : ∀ k, List.replicate (k + 2) (32 : UInt8) = List.replicate k 32 ++ [32, 32] := fun k => by rw [← List.replicate_append_replicate]; rfl
      by_cases q : l.drop 16 = []
      · have : lines n x (i + 16) e = fun o => o := by
          funext o; cases n with
          | zero => rfl
          | succ n => rw [lines, if_neg (by rw [lt64, UInt64.toNat_add]; rw [q] at h2; have := h2.le; simp at this ⊢; omega)]
        rw [this, q, Hex.rows]; simp only [dif_pos, List.append_nil, Hex.row, rep]; simp [put]
      · rw [ih _ x _ e _ (s16 q) (by simp; omega) (by rw [UInt64.toNat_add]; simp; omega), show (i + 16).toNat - 1 = i.toNat - 1 + 16 by rw [UInt64.toNat_add]; simp; omega]
        simp only [Hex.row, rep]; simp [put]
/-- **`hex` is right**, for every input -/
theorem hex_correct : Correct m Hex.spec 0 := by
  intro args fs inp hf h
  have hb := block_at h
  rw [List.length_eq_zero_iff.1 hf] at h hb ⊢
  obtain ⟨h1, h2, h3⟩ := hb
  generalize block args [] inp = x at *
  rw [m, Hex.spec]
  cases args with
  | nil =>
    have hr : rd x 0 = 0 := UInt64.toNat_inj.1 h3
    rw [← h1.nil_eq] at h2
    have h2 : Seg x 1 (len x) inp := h2
    rw [if_neg (by simp [hr]), if_pos rfl, lines_eq _ inp x 1 _ _ h2 h2.fuel (by decide)]; rfl
  | cons a as =>
    have hr : ¬ rd x 0 = 0 := fun q => by rw [q] at h3; simp at h3
    rw [if_pos (by simpa using hr), if_neg (by simp)]; rfl
end Tool.hex
