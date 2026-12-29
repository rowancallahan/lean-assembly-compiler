-- SPDX-License-Identifier: GPL-2.0-only
import ProgramSha256sum
import Sha256
import HexView
/-! # nano/sha256sum.lean does what spec/Sha256.lean says: 32-bit words in 64-bit numbers -/
namespace Tool.sha256sum
open Fips
abbrev up (s : UInt32) : UInt64 := s.toUInt64
theorem low_eq (a : UInt64) : low a = up a.toUInt32 := by
  apply UInt64.toNat_inj.1; rw [low, UInt64.toNat_and]; simpa using Nat.and_two_pow_sub_one_eq_mod a.toNat 32
theorem rot_eq (s : UInt32) (k : UInt64) (h : 0 < k.toNat) (h' : k.toNat < 32) : rot (up s) k = up (rotr s k.toUInt32) := by
  have hs := s.toNat_lt
  have e1 : (32 - k).toNat = 32 - k.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
  have e3 : k.toUInt32.toNat = k.toNat := by simp; omega
  have e2 : (32 - k.toUInt32).toNat = 32 - k.toNat := by rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by rw [e3]; simp; omega)), e3]; rfl
  rw [rot, low_eq]; congr 1; apply UInt32.toNat_inj.1
  rw [rotr, UInt64.toNat_toUInt32, UInt64.toNat_or, UInt32.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, e1, e2, e3, UInt32.toNat_toUInt64,
    Nat.mod_eq_of_lt (show k.toNat < 64 by omega), Nat.mod_eq_of_lt (show 32 - k.toNat < 64 by omega), Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt (show 32 - k.toNat < 32 by omega), Nat.or_mod_two_pow]
  have : s.toNat >>> k.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hs
  rw [Nat.mod_eq_of_lt this, Nat.mod_mod_of_dvd _ (by decide)]
theorem not_eq (s : UInt32) : ~~~s = s ^^^ 4294967295 := by rw [← UInt32.toBitVec_inj]; simp; exact (BitVec.xor_allOnes (x := s.toBitVec)).symm
theorem ch_eq (e f g : UInt32) : (up e &&& up f) ^^^ ((up e ^^^ 4294967295) &&& up g) = up (ch e f g) := by
  rw [ch, not_eq]; simp [up]
theorem maj_eq (a b c : UInt32) : (up a &&& up b) ^^^ (up a &&& up c) ^^^ (up b &&& up c) = up (maj a b c) := by simp [up, maj]
theorem S1_eq (e : UInt32) : rot (up e) 6 ^^^ rot (up e) 11 ^^^ rot (up e) 25 = up (Sigma1 e) := by
  rw [rot_eq _ _ (by decide) (by decide), rot_eq _ _ (by decide) (by decide), rot_eq _ _ (by decide) (by decide)]; simp [up, Sigma1]
theorem S0_eq (e : UInt32) : rot (up e) 2 ^^^ rot (up e) 13 ^^^ rot (up e) 22 = up (Sigma0 e) := by
  rw [rot_eq _ _ (by decide) (by decide), rot_eq _ _ (by decide) (by decide), rot_eq _ _ (by decide) (by decide)]; simp [up, Sigma0]
theorem shr_eq (e : UInt32) (k : UInt64) (h : k.toNat < 32) : up e >>> k = up (e >>> k.toUInt32) := by
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, UInt32.toNat_shiftRight, UInt64.toNat_toUInt32, show k.toNat % 64 = k.toNat by omega, show k.toNat % 2 ^ 32 % 32 = k.toNat by omega]
theorem s1_eq (e : UInt32) : rot (up e) 17 ^^^ rot (up e) 19 ^^^ (up e >>> 10) = up (sigma1 e) := by
  rw [rot_eq _ _ (by decide) (by decide), rot_eq _ _ (by decide) (by decide), shr_eq _ _ (by decide)]; simp [up, sigma1]
theorem s0_eq (e : UInt32) : rot (up e) 7 ^^^ rot (up e) 18 ^^^ (up e >>> 3) = up (sigma0 e) := by
  rw [rot_eq _ _ (by decide) (by decide), rot_eq _ _ (by decide) (by decide), shr_eq _ _ (by decide)]; simp [up, sigma0]
theorem key_eq (t : UInt64) (h : t.toNat < 64) : key t = up (K.getD t.toNat 0) := by
  have : ∀ k : Fin 64, key (UInt64.ofNat k.1) = up (K.getD k.1 0) := by decide +kernel
  have := this ⟨t.toNat, h⟩; simpa using this
theorem word_up (a b c d : UInt8) : a.toUInt64 * 16777216 + b.toUInt64 * 65536 + c.toUInt64 * 256 + d.toUInt64 = up (Fips.word a b c d) := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  apply UInt64.toNat_inj.1
  have e : (Fips.word a b c d).toNat = a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
    rw [Fips.word]; simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
    rw [show (24 : UInt32).toNat % 32 = 24 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl]
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (show b.toNat <<< 16 < 2 ^ 24 by rw [Nat.shiftLeft_eq]; omega)]
    rw [show a.toNat <<< 24 + b.toNat <<< 16 = (a.toNat * 256 + b.toNat) <<< 16 by simp only [Nat.shiftLeft_eq]; omega, ← Nat.shiftLeft_add_eq_or_of_lt (show c.toNat <<< 8 < 2 ^ 16 by rw [Nat.shiftLeft_eq]; omega)]
    rw [show (a.toNat * 256 + b.toNat) <<< 16 + c.toNat <<< 8 = ((a.toNat * 256 + b.toNat) * 256 + c.toNat) <<< 8 by simp only [Nat.shiftLeft_eq]; omega, ← Nat.shiftLeft_add_eq_or_of_lt (show d.toNat < 2 ^ 8 by omega)]
    simp only [Nat.shiftLeft_eq]; omega
  rw [UInt32.toNat_toUInt64, e]; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64]; simp; omega
/-! the message -/
theorem pad_length (l : List UInt8) : (pad l).length = (l.length + 72) / 64 * 64 := by simp [pad]; omega
theorem byte_eq (inp x : List UInt8) (e z i : UInt64) (h : Seg x 1 e inp) (hz : z.toNat = 1 + (pad inp).length) (h1 : 1 ≤ i.toNat) (h2 : i.toNat < z.toNat) : byte x e z i = ((pad inp).getD (i.toNat - 1) 0).toUInt64 := by
  have hl := h.le; simp at hl
  have pl := pad_length inp
  rw [byte]
  by_cases a : i.toNat < e.toNat
  · rw [if_pos ((lt64 _ _).2 a)]
    have e1 : (i - 1).toNat = i.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using h1))]; rfl
    have s := h.skip (i - 1) (by rw [e1]; omega)
    rw [show 1 + (i - 1) = i from UInt64.toNat_inj.1 (by rw [UInt64.toNat_add, e1]; simp; omega), e1] at s
    have lt : i.toNat - 1 < inp.length := by omega
    rw [List.drop_eq_getElem_cons lt] at s
    rw [s.cons.2.1]; congr 1
    simp [pad, List.getD_eq_getElem?_getD, List.getElem?_append_left lt, lt]
  · rw [if_neg (by rw [lt64]; exact a)]
    by_cases b : i.toNat = e.toNat
    · rw [if_pos (by simpa using UInt64.toNat_inj.1 b)]
      rw [show i.toNat - 1 = inp.length by omega]; simp [pad, List.getD_eq_getElem?_getD]
    · rw [if_neg (by simpa using fun q => b (congrArg UInt64.toNat q))]
      have i8 : (i + 8).toNat = i.toNat + 8 := by rw [UInt64.toNat_add]; simp; omega
      obtain ⟨k, hk⟩ : ∃ k, i.toNat - 1 = inp.length + 1 + k := ⟨i.toNat - 2 - inp.length, by omega⟩
      have q : ∀ d, (pad inp).getD (inp.length + 1 + k) d = (List.replicate ((119 - inp.length % 64) % 64) (0 : UInt8) ++ (List.range 8).map (fun i => (8 * inp.length / 256 ^ (7 - i)).toUInt8)).getD k d := by
        intro d; rw [pad, List.append_assoc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp
      rw [hk, q]
      by_cases c : i.toNat + 8 < z.toNat
      · rw [if_pos (by rw [lt64, i8]; exact c), List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos (by omega)]; rfl
      · rw [if_neg (by rw [lt64, i8]; exact c), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_replicate, List.getElem?_map, List.getElem?_range (by omega)]
        have e1 : (z - 1 - i).toNat = z.toNat - 1 - i.toNat := by
          have : (z - 1).toNat = z.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), this]
        have e2 : (e - 1).toNat = inp.length := h.size
        generalize hr : z.toNat - 1 - i.toNat = r at e1
        have e3 : 7 - (k - (119 - inp.length % 64) % 64) = r := by omega
        have e4 : (8 * (z - 1 - i)).toNat = 8 * r := by rw [UInt64.toNat_mul, e1]; simp; omega
        have e5 : (8 * (e - 1)).toNat = 8 * inp.length := by rw [UInt64.toNat_mul, e2]; simp; omega
        apply UInt64.toNat_inj.1
        rw [UInt64.toNat_and, UInt64.toNat_shiftRight, e4, e5, Nat.mod_eq_of_lt (show 8 * r < 64 by omega), Nat.shiftRight_eq_div_pow, Nat.pow_mul]
        have := Nat.and_two_pow_sub_one_eq_mod (8 * inp.length / (2 ^ 8) ^ r) 8
        simp only [Option.map_some, Option.getD_some, e3]; simpa using this
theorem word_eq (inp x : List UInt8) (e z i : UInt64) (h : Seg x 1 e inp) (hz : z.toNat = 1 + (pad inp).length) (h1 : 1 ≤ i.toNat) (h2 : i.toNat + 3 < z.toNat) :
    word x e z i = up (Fips.word ((pad inp).getD (i.toNat - 1) 0) ((pad inp).getD (i.toNat - 1 + 1) 0) ((pad inp).getD (i.toNat - 1 + 2) 0) ((pad inp).getD (i.toNat - 1 + 3) 0)) := by
  have hl := h.le; simp at hl
  have pl := pad_length inp
  have a : ∀ k : UInt64, k.toNat ≤ 3 → (i + k).toNat = i.toNat + k.toNat := fun k hk => by rw [UInt64.toNat_add]; omega
  have a1 := a 1 (by decide); have a2 := a 2 (by decide); have a3 := a 3 (by decide); simp only [UInt64.reduceToNat] at a1 a2 a3
  rw [word, byte_eq inp x e z i h hz h1 (by omega), byte_eq inp x e z (i + 1) h hz (by omega) (by omega), byte_eq inp x e z (i + 2) h hz (by omega) (by omega), byte_eq inp x e z (i + 3) h hz (by omega) (by omega), ← word_up, a1, a2, a3]
  rw [show i.toNat + 1 - 1 = i.toNat - 1 + 1 by omega, show i.toNat + 2 - 1 = i.toNat - 1 + 2 by omega, show i.toNat + 3 - 1 = i.toNat - 1 + 3 by omega]
/-! the words of a block; `Cells b w s`: `b` begins with the words `w`, and has the hash `s` in its cells 64 .. 71 -/
def Cells (b : Buf) (w s : List UInt32) : Prop := b.length = 72 ∧ (∀ k, k < w.length → b.getD k 0 = up (w.getD k 0)) ∧ ∀ k, k < 8 → b.getD (64 + k) 0 = up (s.getD k 0)
theorem getD_set (b : Buf) (i j : Nat) (y : UInt64) (h : i < b.length) : (b.set i y).getD j 0 = if i = j then y else b.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]; split <;> simp_all
theorem Cells.more {b w s} (h : Cells b w s) (t : UInt64) (y : UInt32) (ht : t.toNat = w.length) (h64 : w.length < 64) : Cells (bset b t (up y)) (w ++ [y]) s := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [bset, h1], fun k hk => ?_, fun k hk => ?_⟩
  · rw [bset, getD_set _ _ _ _ (by omega), ht]; simp at hk
    by_cases q : w.length = k
    · subst q; simp [List.getD_eq_getElem?_getD]
    · rw [if_neg q, h2 k (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · rw [bset, getD_set _ _ _ _ (by omega), if_neg (by omega)]; exact h3 k hk
theorem fill_last (n : Nat) : ∀ (x : List UInt8) (i e z t : UInt64) (b : Buf) (w s : List UInt32), Cells b w s → t.toNat = w.length → 16 ≤ w.length → w.length + n ≤ 64 → Cells (fill n x i e z t b) (schedule n w) s := by
  induction n with
  | zero => intro x i e z t b w s h _ _ _; exact h
  | succ n ih =>
    intro x i e z t b w s h ht h16 hn
    have g : ∀ k : UInt64, 0 < k.toNat → k.toNat ≤ 16 → bget b (t - k) = up (w.getD (w.length - k.toNat) 0) := fun k k0 k1 => by
      rw [bget, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), ht]; exact h.2.1 _ (by omega)
    rw [fill, if_neg (by rw [lt64]; simp; omega), g 2 (by decide) (by decide), g 7 (by decide) (by decide), g 15 (by decide) (by decide), g 16 (by decide) (by decide), s1_eq, s0_eq, low_eq]
    rw [schedule]
    refine ih _ _ _ _ _ _ _ _ ?_ (by rw [UInt64.toNat_add]; simp; omega) (by simp; omega) (by simp; omega)
    have := h.more t (sigma1 (w.getD (w.length - 2) 0) + w.getD (w.length - 7) 0 + sigma0 (w.getD (w.length - 15) 0) + w.getD (w.length - 16) 0) ht (by omega)
    simpa [up] using this
theorem fill_first (inp x : List UInt8) (i e z : UInt64) (s : List UInt32) (h : Seg x 1 e inp) (hz : z.toNat = 1 + (pad inp).length) (h1 : 1 ≤ i.toNat) (h2 : i.toNat + 64 ≤ z.toNat) (n k : Nat) :
    ∀ (t : UInt64) (b : Buf), t.toNat = k → k ≤ 16 → Cells b ((Fips.words ((pad inp).drop (i.toNat - 1))).take k) s →
      ∃ b', fill (n + (16 - k)) x i e z t b = fill n x i e z 16 b' ∧ Cells b' (Fips.words ((pad inp).drop (i.toNat - 1))) s := by
  have hl := h.le; simp at hl
  have pl := pad_length inp
  have wl : ∀ m, (Fips.words m).length = 16 := fun m => by simp [Fips.words]
  induction hk : 16 - k generalizing k with
  | zero => intro t b ht h16 hc; have : k = 16 := by omega
            subst this; refine ⟨b, by rw [show t = 16 from UInt64.toNat_inj.1 ht]; rfl, ?_⟩; rwa [List.take_of_length_le (by rw [wl]; omega)] at hc
  | succ r ih =>
    intro t b ht h16 hc
    have t4 : (i + 4 * t).toNat = i.toNat + 4 * k := by rw [UInt64.toNat_add, UInt64.toNat_mul, ht]; simp; omega
    rw [← Nat.add_assoc, fill, if_pos (by rw [lt64, ht]; simp; omega), word_eq inp x e z _ h hz (by omega) (by omega)]
    refine ih (k + 1) (by omega) (t + 1) _ (by rw [UInt64.toNat_add, ht]; simp; omega) (by omega) ?_
    have q := hc.more t ((Fips.words ((pad inp).drop (i.toNat - 1))).getD k 0) (by rw [ht]; simp [wl]; omega) (by simp [wl]; omega)
    have e1 : (Fips.words ((pad inp).drop (i.toNat - 1))).take (k + 1) = (Fips.words ((pad inp).drop (i.toNat - 1))).take k ++ [(Fips.words ((pad inp).drop (i.toNat - 1))).getD k 0] := by
      rw [List.take_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [wl]; omega)]; rfl
    rw [e1]
    have e2 : (Fips.words ((pad inp).drop (i.toNat - 1))).getD k 0 = Fips.word ((pad inp).getD ((i + 4 * t).toNat - 1) 0) ((pad inp).getD ((i + 4 * t).toNat - 1 + 1) 0) ((pad inp).getD ((i + 4 * t).toNat - 1 + 2) 0) ((pad inp).getD ((i + 4 * t).toNat - 1 + 3) 0) := by
      rw [t4, Fips.words, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [show i.toNat + 4 * k - 1 = i.toNat - 1 + 4 * k by omega]; simp only [Nat.add_assoc]
    rw [e2] at q ⊢; exact q
/-! the rounds -/
theorem Cells.set {b w s} (h : Cells b w s) (c : UInt64) (j : Nat) (y : UInt32) (hs : s.length = 8) (hw : w.length ≤ 64) (hj : j < 8) (hc : c.toNat = 64 + j) : Cells (bset b c (up y)) w (s.set j y) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [bset, h1], fun k hk => ?_, fun k hk => ?_⟩
  · rw [bset, getD_set _ _ _ _ (by omega), if_neg (by omega)]; exact h2 k hk
  · rw [bset, getD_set _ _ _ _ (by omega), List.getD_eq_getElem?_getD (l := s.set j y), List.getElem?_set]
    by_cases q : j = k
    · subst q; rw [if_pos (by omega), if_pos rfl, if_pos (by omega)]; rfl
    · rw [if_neg (by omega), if_neg q, h3 k hk, List.getD_eq_getElem?_getD]
theorem rounds_eq (w : List UInt32) (b : Buf) (s0 s1 s2 s3 s4 s5 s6 s7 : UInt32) (hc : Cells b w [s0, s1, s2, s3, s4, s5, s6, s7]) (hw : w.length = 64) (x : List UInt8) (n : Nat) :
    ∀ (t : UInt64) (a b' c d e f g h : UInt32), t.toNat + n = 64 → ∃ r, r = List.zipWith (· + ·) [s0, s1, s2, s3, s4, s5, s6, s7] (((K.zip w).drop t.toNat).foldl (fun s (k, w) => round s k w) [a, b', c, d, e, f, g, h]) ∧ r.length = 8 ∧
      Cells (rounds n x t (up a) (up b') (up c) (up d) (up e) (up f) (up g) (up h) b) w r := by
  have kl : K.length = 64 := rfl
  induction n with
  | zero =>
    intro t a b' c d e f g h ht
    rw [List.drop_of_length_le (by simp [kl, hw]; omega)]
    refine ⟨_, rfl, rfl, ?_⟩
    have g64 : ∀ (c : UInt64) (j : Nat) (y : UInt32), j < 8 → c.toNat = 64 + j → low (bget b c + up y) = up ([s0, s1, s2, s3, s4, s5, s6, s7].getD j 0 + y) := fun c j y hj h => by rw [bget, h, hc.2.2 j hj, low_eq]; simp [up]
    rw [rounds, g64 64 0 _ (by decide) rfl, g64 65 1 _ (by decide) rfl, g64 66 2 _ (by decide) rfl, g64 67 3 _ (by decide) rfl, g64 68 4 _ (by decide) rfl, g64 69 5 _ (by decide) rfl, g64 70 6 _ (by decide) rfl, g64 71 7 _ (by decide) rfl]
    have w64 := Nat.le_of_eq hw
    exact (((((((hc.set 64 0 (s0 + a) rfl w64 (by decide) rfl).set 65 1 (s1 + b') rfl w64 (by decide) rfl).set 66 2 (s2 + c) rfl w64 (by decide) rfl).set 67 3 (s3 + d) rfl w64 (by decide) rfl).set 68 4 (s4 + e) rfl w64 (by decide) rfl).set 69 5 (s5 + f) rfl w64 (by decide) rfl).set 70 6 (s6 + g) rfl w64 (by decide) rfl).set 71 7 (s7 + h) rfl w64 (by decide) rfl
  | succ n ih =>
    intro t a b' c d e f g h ht
    have lk : t.toNat < K.length := by omega
    have lw : t.toNat < w.length := by omega
    have t1 : (t + 1).toNat = t.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [List.drop_eq_getElem_cons (by simp; omega), List.foldl_cons, List.getElem_zip]
    rw [rounds, S1_eq, S0_eq, ch_eq, maj_eq, key_eq t (by omega), bget, hc.2.1 _ lw, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lk, List.getElem?_eq_getElem lw]
    simp only [Option.getD_some]
    rw [show ∀ k w, round [a, b', c, d, e, f, g, h] k w = [h + Sigma1 e + ch e f g + k + w + (Sigma0 a + maj a b' c), a, b', c, d + (h + Sigma1 e + ch e f g + k + w), e, f, g] from fun _ _ => rfl]
    have := ih (t + 1) (h + Sigma1 e + ch e f g + K[t.toNat] + w[t.toNat] + (Sigma0 a + maj a b' c)) a b' c (d + (h + Sigma1 e + ch e f g + K[t.toNat] + w[t.toNat])) e f g (by omega)
    rw [t1] at this
    simpa only [low_eq, UInt64.toUInt32_add, UInt32.toUInt32_toUInt64] using this
/-! the blocks -/
theorem eight (s : List UInt32) (h : s.length = 8) : ∃ s0 s1 s2 s3 s4 s5 s6 s7, s = [s0, s1, s2, s3, s4, s5, s6, s7] := by
  match s, h with
  | [s0, s1, s2, s3, s4, s5, s6, s7], _ => exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩
theorem schedule_length (n : Nat) : ∀ w : List UInt32, (schedule n w).length = w.length + n := by
  induction n with
  | zero => intro w; rfl
  | succ n ih => intro w; rw [schedule, ih]; simp; omega
theorem words_take (m : List UInt8) : Fips.words (m.take 64) = Fips.words m := by
  rw [Fips.words, Fips.words]; apply List.map_congr_left; intro i hi; have := List.mem_range.1 hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
theorem blocks_eq (inp x : List UInt8) (e z : UInt64) (h : Seg x 1 e inp) (hz : z.toNat = 1 + (pad inp).length) (n : Nat) : ∀ (i : UInt64) (b : Buf) (s : List UInt32) (k : Nat), Cells b [] s → s.length = 8 → 1 ≤ i.toNat → i.toNat + 64 * k = z.toNat → k ≤ n →
    Cells (blocks n x i e z b) [] (Fips.blocks s ((pad inp).drop (i.toNat - 1))) ∧ (Fips.blocks s ((pad inp).drop (i.toNat - 1))).length = 8 := by
  have hl := h.le; simp at hl
  have pl := pad_length inp
  have stop : ∀ (n : Nat) (i : UInt64) (b : Buf) (s : List UInt32), i.toNat = z.toNat → blocks n x i e z b = b ∧ Fips.blocks s ((pad inp).drop (i.toNat - 1)) = s := fun n i b s q => by
    constructor
    · cases n with
      | zero => rfl
      | succ n => rw [blocks, if_neg (by rw [lt64]; omega)]
    · rw [List.drop_of_length_le (by omega), Fips.blocks]; rfl
  induction n with
  | zero => intro i b s k hc hs h1 h2 h3; have q := stop 0 i b s (by omega); rw [q.1, q.2]; exact ⟨hc, hs⟩
  | succ n ih =>
    intro i b s k hc hs h1 h2 h3
    cases k with
    | zero => have q := stop (n + 1) i b s (by omega); rw [q.1, q.2]; exact ⟨hc, hs⟩
    | succ k =>
      have i64 : (i + 64).toNat = i.toNat + 64 := by rw [UInt64.toNat_add]; simp; omega
      obtain ⟨b', f1, f2⟩ := fill_first inp x i e z s h hz h1 (by omega) 48 0 0 b rfl (by decide) (by simpa using hc)
      have f3 := fill_last 48 x i e z 16 b' _ s f2 (by simp [Fips.words]) (by simp [Fips.words]) (by simp [Fips.words])
      rw [blocks, if_pos (by rw [lt64]; omega), show fill 64 x i e z 0 b = fill 48 x i e z 16 b' from f1]
      generalize hW : schedule 48 (Fips.words ((pad inp).drop (i.toNat - 1))) = W at f3
      have lW : W.length = 64 := by rw [← hW, schedule_length]; simp [Fips.words]
      generalize fill 48 x i e z 16 b' = u at f3
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := eight s hs
      have g : ∀ (c : UInt64) (j : Nat), j < 8 → c.toNat = 64 + j → bget u c = up ([s0, s1, s2, s3, s4, s5, s6, s7].getD j 0) := fun c j hj h => by rw [bget, h]; exact f3.2.2 j hj
      obtain ⟨r, r1, r2, r3⟩ := rounds_eq W u s0 s1 s2 s3 s4 s5 s6 s7 f3 lW x 64 0 s0 s1 s2 s3 s4 s5 s6 s7 rfl
      dsimp only
      rw [g 64 0 (by decide) rfl, g 65 1 (by decide) rfl, g 66 2 (by decide) rfl, g 67 3 (by decide) rfl, g 68 4 (by decide) rfl, g 69 5 (by decide) rfl, g 70 6 (by decide) rfl, g 71 7 (by decide) rfl]
      have := ih (i + 64) _ r k ⟨r3.1, fun _ q => absurd q (Nat.not_lt_zero _), r3.2.2⟩ r2 (by omega) (by omega) (by omega)
      rw [Fips.blocks, dif_neg (fun q => by have := List.drop_eq_nil_iff.1 q; omega), Fips.block, words_take, hW, List.drop_drop]
      rw [i64, show i.toNat + 64 - 1 = i.toNat - 1 + 64 by omega] at this
      rw [r1] at this; exact this
/-! the digits, and all together -/
theorem digit_eq (a : UInt64) (h : a.toNat < 16) : (digit a).toUInt8 = Hex.digit a.toNat := by
  have : ∀ k : Fin 16, (digit (UInt64.ofNat k.1)).toUInt8 = Hex.digit k.1 := by decide +kernel
  have := this ⟨a.toNat, h⟩; simpa using this
theorem hexa_eq (n : Nat) (x : List UInt8) : ∀ (a : UInt64) (o : List UInt8), hexa n x a o = o ++ (List.range n).map fun i => Hex.digit (a.toNat / 16 ^ (n - 1 - i) % 16) := by
  induction n with
  | zero => intro a o; simp [hexa]
  | succ n ih =>
    intro a o
    have e1 : (a >>> 4).toNat = a.toNat / 16 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have e2 : (a &&& 15).toNat = a.toNat % 16 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod a.toNat 4
    rw [hexa, ih, put_eq, digit_eq _ (by rw [e2]; omega), e1, e2, List.range_succ, List.map_append, List.append_assoc]
    congr 2
    · apply List.map_congr_left; intro i hi; have := List.mem_range.1 hi
      rw [Nat.div_div_eq_div_mul, show n + 1 - 1 - i = n - 1 - i + 1 by omega, Nat.pow_succ, Nat.mul_comm 16]
    · simp
/-- **`sha256sum` is right**, for every input -/
theorem sha256sum_correct : Correct m Fips.spec 0 := by
  intro args fs inp hf h
  have hb := block_at h
  rw [List.length_eq_zero_iff.1 hf] at h hb ⊢
  obtain ⟨h1, h2, h3⟩ := hb
  generalize block args [] inp = x at *
  rw [m, Fips.spec]
  cases args with
  | nil =>
    have hr : rd x 0 = 0 := UInt64.toNat_inj.1 h3
    rw [← h1.nil_eq] at h2
    have h2 : Seg x 1 (len x) inp := h2
    have hl := h2.le; simp at hl
    have pl := pad_length inp
    have hz : (1 + (len x + 71) / 64 * 64).toNat = 1 + (pad inp).length := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add]; simp; omega
    rw [if_neg (by simp [hr]), if_pos rfl]
    dsimp only
    rw [show zeros 64 x bnew = List.replicate 64 0 from rfl]
    have start : Cells (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (List.replicate 64 0) 0x6a09e667) 0xbb67ae85) 0x3c6ef372) 0xa54ff53a) 0x510e527f) 0x9b05688c) 0x1f83d9ab) 0x5be0cd19) [] H0 :=
      ⟨rfl, fun _ q => absurd q (Nat.not_lt_zero _), by decide +kernel⟩
    obtain ⟨c1, c2⟩ := blocks_eq inp x (len x) _ h2 hz (len' x) 1 _ H0 ((inp.length + 72) / 64) start rfl (by decide) (by rw [hz, pl]; simp; omega) (by have := h2.fuel; unfold len' at *; omega)
    rw [show (1 : UInt64).toNat - 1 = 0 from rfl, List.drop_zero] at c1 c2
    generalize blocks _ _ _ _ _ _ = b at c1 ⊢
    rw [Fips.hash]
    generalize Fips.blocks H0 (pad inp) = s at c1 c2 ⊢
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := eight s c2
    have g : ∀ (c : UInt64) (j : Nat), j < 8 → c.toNat = 64 + j → bget b c = up ([s0, s1, s2, s3, s4, s5, s6, s7].getD j 0) := fun c j hj h => by rw [bget, h]; exact c1.2.2 j hj
    rw [g 64 0 (by decide) rfl, g 65 1 (by decide) rfl, g 66 2 (by decide) rfl, g 67 3 (by decide) rfl, g 68 4 (by decide) rfl, g 69 5 (by decide) rfl, g 70 6 (by decide) rfl, g 71 7 (by decide) rfl]
    have d : ∀ w : UInt32, ((List.range 8).map fun i => Hex.digit ((up w).toNat / 16 ^ (8 - 1 - i) % 16)) = Fips.digits w := fun w => by rw [Fips.digits, UInt32.toNat_toUInt64]
    simp only [hexa_eq, d, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    simp [put]
  | cons a as =>
    have hr : ¬ rd x 0 = 0 := fun q => by rw [q] at h3; simp at h3
    rw [if_pos (by simpa using hr), if_neg (by simp)]; rfl
end Tool.sha256sum
