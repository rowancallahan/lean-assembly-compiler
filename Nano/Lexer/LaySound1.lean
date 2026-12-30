/- Nano/Lexer/LaySound1: C's layout scanners = `LaySpec`'s (part 1: bytes, word end, byte search, comment bodies,
the doc-opener skip).  Every C value is the `toUInt64` of the spec's Nat, for texts shorter than 2^32 bytes. -/
import Nano.Lexer.Lay
import Nano.Lexer.LaySpec
import Nano.Lexer.Lex2Sound
namespace LaySpec
open C

theorem ub (a b : UInt64) : (a == b) = (a.toNat == b.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toNat_inj]

theorem ult (a b : UInt64) : (a < b) = (a.toNat < b.toNat) := by
  simp [UInt64.lt_iff_toNat_lt]

theorem usub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)

theorem u64_of (n : Nat) (h : n < 2 ^ 64) : (n.toUInt64).toNat = n := by simp; omega

theorem rd_toNat (x : List UInt8) (i : UInt64) : (rd x i).toNat = byte x i.toNat := by
  simp [rd, byte]

theorem byte_lt (x : List UInt8) (i : Nat) : byte x i < 256 := by
  unfold byte; exact (x.getD i 0).toNat_lt

theorem byte_pos {x : List UInt8} {j : Nat} (h : byte x j ≠ 0) : j < x.length := by
  apply Classical.byContradiction; intro hj; apply h
  unfold byte; simp [List.getD, List.getElem?_eq_none (show x.length ≤ j by omega)]

theorem lt_len' {x : List UInt8} {i : UInt64} (hx : x.length < 2 ^ 32) : (i < len x) ↔ (i.toNat < x.length) :=
  LexSpec.lt_len hx

theorem inc {i : UInt64} (k : Nat) (h : i.toNat + k < 2 ^ 64) (hk : k < 2 ^ 64) :
    (i + k.toUInt64).toNat = i.toNat + k := by
  rw [U64.toNat_add _ _ (by simp; omega)]; simp; omega

theorem inc1 {i : UInt64} (h : i.toNat + 1 < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := inc 1 h (by omega)
theorem inc2 {i : UInt64} (h : i.toNat + 2 < 2 ^ 64) : (i + 2).toNat = i.toNat + 2 := inc 2 h (by omega)
theorem inc3 {i : UInt64} (h : i.toNat + 3 < 2 ^ 64) : (i + 3).toNat = i.toNat + 3 := inc 3 h (by omega)

theorem rdb (x : List UInt8) (i k : UInt64) : (rd x i == k) = (byte x i.toNat == k.toNat) := by
  rw [ub, rd_toNat]

theorem l2_eq (b : Nat) (hb : b < 256) : (l2 b.toUInt64).toNat = cw b := by
  unfold l2 cw
  have h1 : (127 < b.toUInt64) = (127 < b) := by rw [ult]; simp; omega
  have h2 : (b.toUInt64 < 192) = (b < 192) := by rw [ult]; simp; omega
  simp only [h1, h2]; repeat' split
  all_goals simp

theorem rd_eq' (x : List UInt8) (i : UInt64) : rd x i = (byte x i.toNat).toUInt64 := by
  apply UInt64.toNat_inj.1; rw [rd_toNat, u64_of _ (by have := byte_lt x i.toNat; omega)]

/-- `s12` (the lexer's byte search) is `findB` -/
theorem s12_eq' : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (b : Nat), x.length < 2 ^ 32 → i.toNat ≤ x.length + 3 →
    b < 256 → (s12 n x i b.toUInt64).toNat = findB n x i.toNat b
  | 0, x, i, b, _, _, _ => by simp [s12, findB]
  | n + 1, x, i, b, hx, hi, hb => by
      simp only [s12, findB]
      by_cases h : i.toNat < x.length
      · rw [ite_eq_left ((lt_len' hx).2 h), ite_eq_left h, ub, rd_toNat, u64_of b (by omega)]
        by_cases e : (byte x i.toNat == b) = true
        · rw [ite_eq_left e, ite_eq_left e]
        · rw [ite_eq_right e, ite_eq_right e, s12_eq' n x (i + 1) b hx (by rw [inc1 (by omega)]; omega) hb,
            inc1 (by omega)]
      · rw [ite_eq_right (fun e => h ((lt_len' hx).1 e)), ite_eq_right h]

theorem findB_ge : ∀ (n : Nat) (x : List UInt8) (i b : Nat), i ≤ findB n x i b
  | 0, _, _, _ => by simp [findB]
  | n + 1, x, i, b => by
      simp only [findB]; split
      · split
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_succ i) (findB_ge n x (i + 1) b)
      · exact Nat.le_refl _

theorem findB_le : ∀ (n : Nat) (x : List UInt8) (i b : Nat), i ≤ x.length → findB n x i b ≤ x.length
  | 0, _, _, _, h => by simp [findB]; exact h
  | n + 1, x, i, b, h => by
      simp only [findB]; split
      · split
        · exact h
        · exact findB_le n x (i + 1) b (by omega)
      · exact h

/-- `l33` is `quo` -/
theorem l33_eq : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (q : Nat), x.length < 2 ^ 32 → i.toNat ≤ x.length + 1 → q < 256 → (l33 n x i q.toUInt64).toNat = quo n x i.toNat q
  | 0, x, i, q, _, _, _ => by simp [l33, quo]
  | n + 1, x, i, q, hx, hi, hq => by
      simp only [l33, quo]
      by_cases h : i.toNat < x.length
      · rw [ite_eq_left ((lt_len' hx).2 h), ite_eq_left h, rdb x i 92, ub (rd x i) q.toUInt64, rd_toNat, u64_of q (by omega)]
        by_cases b : (byte x i.toNat == 92) = true
        · rw [ite_eq_left b, ite_eq_left (by simpa using b), l33_eq n x (i + 2) q hx (by rw [inc2 (by omega)]; omega) hq, inc2 (by omega)]
        rw [ite_eq_right b, ite_eq_right (by simpa using b)]
        by_cases e : (byte x i.toNat == q) = true
        · rw [ite_eq_left e, ite_eq_left e, inc1 (by omega)]
        · rw [ite_eq_right e, ite_eq_right e, l33_eq n x (i + 1) q hx (by rw [inc1 (by omega)]; omega) hq, inc1 (by omega)]
      · rw [ite_eq_right (fun e => h ((lt_len' hx).1 e)), ite_eq_right h]

theorem quo_ge : ∀ (n : Nat) (x : List UInt8) (i q : Nat), i ≤ quo n x i q
  | 0, _, _, _ => by simp [quo]
  | n + 1, x, i, q => by
      have h1 := quo_ge n x (i + 1) q
      have h2 := quo_ge n x (i + 2) q
      simp only [quo]; repeat' split
      all_goals omega

theorem quo_le : ∀ (n : Nat) (x : List UInt8) (i q : Nat), i ≤ x.length + 1 → quo n x i q ≤ x.length + 1
  | 0, _, _, _, h => by simp [quo]; exact h
  | n + 1, x, i, q, h => by
      have h1 := quo_le n x (i + 1) q
      have h2 := quo_le n x (i + 2) q
      simp only [quo]; repeat' split
      all_goals omega

theorem l34_eq (x : List UInt8) (i : UInt64) : (l34 (rd x i) == 1) = (byte x i.toNat == 34 || byte x i.toNat == 39) := by
  unfold l34; rw [rdb, rdb]
  cases h : byte x i.toNat == 34 <;> cases g : byte x i.toNat == 39 <;> simp_all

/-- `s1` (the lexer's word end) is `wordEnd` -/
theorem s1_eq' : ∀ (n : Nat) (x : List UInt8) (i : UInt64), x.length < 2 ^ 32 → i.toNat ≤ x.length + 3 →
    (s1 n x i).toNat = wordEnd n x i.toNat
  | 0, x, i, _, _ => by simp [s1, wordEnd]
  | n + 1, x, i, hx, hi => by
      simp only [s1, wordEnd]
      by_cases h : i.toNat < x.length
      · rw [ite_eq_left ((lt_len' hx).2 h), ite_eq_left h, LexSpec.rd_eq, LexSpec.s0_eq]
        by_cases e : LexSpec.isW (x.getD i.toNat 0) = true
        · rw [ite_eq_left e, ite_eq_left (by rfl), ite_eq_left e, s1_eq' n x (i + 1) hx (by rw [inc1 (by omega)]; omega),
            inc1 (by omega)]
        · rw [ite_eq_right e, ite_eq_right e]; simp
      · rw [ite_eq_right (fun e => h ((lt_len' hx).1 e)), ite_eq_right h]

theorem wordEnd_le : ∀ (n : Nat) (x : List UInt8) (i : Nat), i ≤ x.length → wordEnd n x i ≤ x.length
  | 0, _, _, h => by simp [wordEnd]; exact h
  | n + 1, x, i, h => by
      simp only [wordEnd]; split
      · split
        · exact wordEnd_le n x (i + 1) (by omega)
        · exact h
      · exact h

theorem wordEnd_gt : ∀ (n : Nat) (x : List UInt8) (i : Nat), i < x.length → LexSpec.isW (x.getD i 0) = true →
    i < wordEnd (n + 1) x i := by
  intro n x i h hw
  simp only [wordEnd, ite_eq_left h, ite_eq_left hw]
  have : ∀ (m : Nat) (j : Nat), j ≤ wordEnd m x j := by
    intro m; induction m with
    | zero => intro j; simp [wordEnd]
    | succ m ih =>
      intro j; simp only [wordEnd]; split
      · split
        · exact Nat.le_trans (Nat.le_succ j) (ih (j + 1))
        · exact Nat.le_refl _
      · exact Nat.le_refl _
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (this n (i + 1))

/-- a C triple of a spec triple -/
def tri (r : Nat × Nat × Bool) : UInt64 × (UInt64 × UInt64) := (r.1.toUInt64, (r.2.1.toUInt64, if r.2.2 then 1 else 0))

theorem tri_id (i c w : UInt64) (hw : w = 0 ∨ w = 1) : tri (i.toNat, c.toNat, w == 1) = (i, (c, w)) := by
  rcases hw with rfl | rfl <;> simp [tri]

theorem bw (w : UInt64) (hw : w = 0 ∨ w = 1) : (if (w == 1) = true then (1 : UInt64) else 0) = w := by
  rcases hw with rfl | rfl <;> decide

/-- the comment body scanner `l3` is `blk` -/
theorem l3_eq : ∀ (n : Nat) (x : List UInt8) (i d c w : UInt64), x.length < 2 ^ 32 → i.toNat ≤ x.length + 2 →
    d.toNat ≤ i.toNat → c.toNat ≤ i.toNat → (w = 0 ∨ w = 1) →
    l3 n x i d c w = tri (blk n x i.toNat d.toNat c.toNat (w == 1))
  | 0, x, i, d, c, w, _, _, _, _, hw => by
      simp only [l3, blk]; exact (tri_id i c w hw).symm
  | n + 1, x, i, d, c, w, hx, hi, hd, hc, hw => by
      have hb0 := byte_lt x i.toNat
      have hb1 := byte_lt x (i.toNat + 1)
      have i1 : (i + 1).toNat = i.toNat + 1 := inc1 (by omega)
      have i2 : (i + 2).toNat = i.toNat + 2 := inc2 (by omega)
      have c1 : (c + 1).toNat = c.toNat + 1 := inc1 (by omega)
      have c2 : (c + 2).toNat = c.toNat + 2 := inc2 (by omega)
      have d1 : (d + 1).toNat = d.toNat + 1 := inc1 (by omega)
      simp only [l3, blk]
      by_cases h : i.toNat < x.length
      · rw [ite_eq_left ((lt_len' hx).2 h), ite_eq_left h]; simp only [rdb, i1]
        simp only [UInt64.reduceToNat]
        by_cases e45 : (byte x i.toNat == 45) = true
        · rw [ite_eq_left e45, ite_eq_left e45]
          by_cases e47 : (byte x (i.toNat + 1) == 47) = true
          · rw [ite_eq_left e47, ite_eq_left e47, ub d 0]
            simp only [UInt64.reduceToNat]
            by_cases ed : (d.toNat == 0) = true
            · rw [ite_eq_left ed, ite_eq_left ed]; simp only [tri]; rw [bw w hw]
              simp
            · rw [ite_eq_right ed, ite_eq_right ed]
              have dd : (d - 1).toNat = d.toNat - 1 := usub (by simp at ed; simp; omega)
              rw [l3_eq n x (i + 2) (d - 1) (c + 2) w hx (by rw [i2]; omega) (by rw [i2, dd]; omega) (by rw [i2, c2]; omega) hw, i2, dd, c2]
          · rw [ite_eq_right e47, ite_eq_right e47, l3_eq n x (i + 1) d (c + 1) w hx (by rw [i1]; omega) (by rw [i1]; omega) (by rw [i1, c1]; omega) hw, i1, c1]
        · rw [ite_eq_right e45, ite_eq_right e45]
          by_cases e47 : (byte x i.toNat == 47) = true
          · rw [ite_eq_left e47, ite_eq_left e47]
            by_cases e45' : (byte x (i.toNat + 1) == 45) = true
            · rw [ite_eq_left e45', ite_eq_left e45', l3_eq n x (i + 2) (d + 1) (c + 2) w hx (by rw [i2]; omega) (by rw [i2, d1]; omega) (by rw [i2, c2]; omega) hw,
                i2, d1, c2]
            · rw [ite_eq_right e45', ite_eq_right e45', l3_eq n x (i + 1) d (c + 1) w hx (by rw [i1]; omega) (by rw [i1]; omega) (by rw [i1, c1]; omega) hw, i1, c1]
          · rw [ite_eq_right e47, ite_eq_right e47]
            by_cases e10 : (byte x i.toNat == 10) = true
            · rw [ite_eq_left e10, ite_eq_left e10, l3_eq n x (i + 1) d 0 1 hx (by rw [i1]; omega) (by rw [i1]; omega) (by simp) (Or.inr rfl), i1]
              simp
            · rw [ite_eq_right e10, ite_eq_right e10]
              have hcw : cw (byte x i.toNat) ≤ 1 := by unfold cw; split <;> (try split) <;> simp
              have l2e : (l2 (rd x i)).toNat = cw (byte x i.toNat) := by rw [rd_eq']; exact l2_eq _ hb0
              have cc : (c + l2 (rd x i)).toNat = c.toNat + cw (byte x i.toNat) := by rw [U64.toNat_add _ _ (by omega), l2e]
              rw [l3_eq n x (i + 1) d (c + l2 (rd x i)) w hx (by rw [i1]; omega) (by rw [i1]; omega) (by rw [i1, cc]; omega) hw, i1, cc]
      · rw [ite_eq_right (fun e => h ((lt_len' hx).1 e)), ite_eq_right h]; simp only [tri]; rw [bw w hw]
        simp

/-- `blk`'s result: the column stays at or below the position, the position below the end + 2 -/
theorem blk_bnd : ∀ (n : Nat) (x : List UInt8) (i d c : Nat) (nl : Bool), i ≤ x.length + 2 → c ≤ i →
    (blk n x i d c nl).2.1 ≤ (blk n x i d c nl).1 ∧ (blk n x i d c nl).1 ≤ x.length + 2 ∧ i ≤ (blk n x i d c nl).1
  | 0, _, _, _, _, _, h1, h2 => by simp [blk]; omega
  | n + 1, x, i, d, c, nl, h1, h2 => by
      simp only [blk]
      have hcw : cw (byte x i) ≤ 1 := by unfold cw; split <;> (try split) <;> simp
      repeat' split
      all_goals first
        | (have := blk_bnd n x (i + 2) (d - 1) (c + 2) nl (by omega) (by omega); omega)
        | (have := blk_bnd n x (i + 2) (d + 1) (c + 2) nl (by omega) (by omega); omega)
        | (have := blk_bnd n x (i + 1) d (c + 1) nl (by omega) (by omega); omega)
        | (have := blk_bnd n x (i + 1) d 0 true (by omega) (by omega); omega)
        | (have := blk_bnd n x (i + 1) d (c + cw (byte x i)) nl (by omega) (by omega); omega)
        | (simp only; omega)

/-- the doc-opener skip `l4` is `pre` -/
theorem l4_eq : ∀ (n : Nat) (x : List UInt8) (i c w : UInt64), x.length < 2 ^ 32 → i.toNat ≤ x.length + 2 →
    c.toNat ≤ i.toNat → (w = 0 ∨ w = 1) →
    l4 n x i c w = tri (pre n x i.toNat c.toNat (w == 1))
  | 0, x, i, c, w, _, _, _, hw => by
      simp only [l4, pre]; exact (tri_id i c w hw).symm
  | n + 1, x, i, c, w, hx, hi, hc, hw => by
      have i1 : (i + 1).toNat = i.toNat + 1 := inc1 (by omega)
      have i2 : (i + 2).toNat = i.toNat + 2 := inc2 (by omega)
      have c1 : (c + 1).toNat = c.toNat + 1 := inc1 (by omega)
      have c2 : (c + 2).toNat = c.toNat + 2 := inc2 (by omega)
      have fin : tri (i.toNat, c.toNat, w == 1) = (i, (c, w)) := tri_id i c w hw
      simp only [l4, pre]
      by_cases h : i.toNat < x.length
      · rw [ite_eq_left ((lt_len' hx).2 h), ite_eq_left h]; simp only [rdb, i1, i2]
        simp only [UInt64.reduceToNat]
        by_cases e32 : (byte x i.toNat == 32) = true
        · rw [ite_eq_left e32, ite_eq_left e32, l4_eq n x (i + 1) (c + 1) w hx (by omega) (by omega) hw, i1, c1]
        rw [ite_eq_right e32, ite_eq_right e32]
        by_cases e13 : (byte x i.toNat == 13) = true
        · rw [ite_eq_left e13, ite_eq_left e13, l4_eq n x (i + 1) (c + 1) w hx (by omega) (by omega) hw, i1, c1]
        rw [ite_eq_right e13, ite_eq_right e13]
        by_cases e10 : (byte x i.toNat == 10) = true
        · rw [ite_eq_left e10, ite_eq_left e10, l4_eq n x (i + 1) 0 1 hx (by omega) (by simp) (Or.inr rfl), i1]; simp
        rw [ite_eq_right e10, ite_eq_right e10]
        by_cases e45 : (byte x i.toNat == 45) = true
        · rw [ite_eq_left e45, ite_eq_left e45]
          by_cases e45' : (byte x (i.toNat + 1) == 45) = true
          · rw [ite_eq_left e45', ite_eq_left e45']
            have hs : (s12 x.length x (i + 2) 10).toNat = findB x.length x (i.toNat + 2) 10 := by
              have := s12_eq' x.length x (i + 2) 10 hx (by omega) (by omega); rw [i2] at this; exact this
            have hle := findB_le x.length x (i.toNat + 2) 10 (by
              have := byte_pos (x := x) (j := i.toNat + 1) (by simp at e45'; omega); omega)
            have hge := findB_ge x.length x (i.toNat + 2) 10
            rw [show len' x = x.length from rfl] at *
            rw [l4_eq n x _ c w hx (by rw [hs]; omega) (by rw [hs]; omega) hw, hs]
          · rw [ite_eq_right e45', ite_eq_right e45', fin]
        rw [ite_eq_right e45, ite_eq_right e45]
        by_cases e47 : (byte x i.toNat == 47) = true
        · rw [ite_eq_left e47, ite_eq_left e47]
          by_cases e45' : (byte x (i.toNat + 1) == 45) = true
          · rw [ite_eq_left e45', ite_eq_left e45']
            by_cases a : (byte x (i.toNat + 2) == 45) = true
            · rw [ite_eq_left a, ite_eq_left a, fin]
            rw [ite_eq_right a, ite_eq_right a]
            by_cases b : (byte x (i.toNat + 2) == 33) = true
            · rw [ite_eq_left b, ite_eq_left b, fin]
            rw [ite_eq_right b, ite_eq_right b]
            rw [show len' x = x.length from rfl, l3_eq x.length x (i + 2) 0 (c + 2) w hx (by omega) (by simp) (by omega) hw, i2, c2]; simp only [UInt64.reduceToNat]
            have hbd := blk_bnd x.length x (i.toNat + 2) 0 (c.toNat + 2) (w == 1) (by omega) (by omega)
            rcases h3 : blk x.length x (i.toNat + 2) 0 (c.toNat + 2) (w == 1) with ⟨r1, r2, r3⟩
            try rw [h3] at hbd
            simp only at hbd
            simp only [tri]
            rw [l4_eq n x _ _ _ hx (by simp; omega) (by simp; omega) (by split <;> (try split) <;> simp)]
            simp [u64_of _ (show r1 < 2 ^ 64 by omega), u64_of _ (show r2 < 2 ^ 64 by omega)]
            cases r3 <;> simp [tri]
          · rw [ite_eq_right e45', ite_eq_right e45', fin]
        · rw [ite_eq_right e47, ite_eq_right e47, fin]
      · rw [ite_eq_right (fun e => h ((lt_len' hx).1 e)), ite_eq_right h, fin]

theorem pre_bnd : ∀ (n : Nat) (x : List UInt8) (i c : Nat) (nl : Bool), i ≤ x.length + 2 → c ≤ i →
    (pre n x i c nl).2.1 ≤ (pre n x i c nl).1 ∧ (pre n x i c nl).1 ≤ x.length + 2 ∧ i ≤ (pre n x i c nl).1
  | 0, _, _, _, _, h1, h2 => by simp [pre]; omega
  | n + 1, x, i, c, nl, h1, h2 => by
      simp only [pre]
      by_cases h : i < x.length
      · rw [ite_eq_left h]
        by_cases e32 : (byte x i == 32) = true
        · rw [ite_eq_left e32]; have := pre_bnd n x (i + 1) (c + 1) nl (by omega) (by omega); omega
        rw [ite_eq_right e32]
        by_cases e13 : (byte x i == 13) = true
        · rw [ite_eq_left e13]; have := pre_bnd n x (i + 1) (c + 1) nl (by omega) (by omega); omega
        rw [ite_eq_right e13]
        by_cases e10 : (byte x i == 10) = true
        · rw [ite_eq_left e10]; have := pre_bnd n x (i + 1) 0 true (by omega) (by omega); omega
        rw [ite_eq_right e10]
        by_cases e45 : (byte x i == 45) = true
        · rw [ite_eq_left e45]
          by_cases e45' : (byte x (i + 1) == 45) = true
          · rw [ite_eq_left e45']
            have hl : i + 1 < x.length := byte_pos (by simp at e45'; omega)
            have hle := findB_le x.length x (i + 2) 10 (by omega)
            have hge := findB_ge x.length x (i + 2) 10
            have := pre_bnd n x _ c nl (show findB x.length x (i + 2) 10 ≤ x.length + 2 by omega) (show c ≤ findB x.length x (i + 2) 10 by omega); omega
          · rw [ite_eq_right e45']; exact ⟨h2, h1, Nat.le_refl _⟩
        rw [ite_eq_right e45]
        by_cases e47 : (byte x i == 47) = true
        · rw [ite_eq_left e47]
          by_cases e45' : (byte x (i + 1) == 45) = true
          · rw [ite_eq_left e45']
            by_cases a : (byte x (i + 2) == 45) = true
            · rw [ite_eq_left a]; exact ⟨h2, h1, Nat.le_refl _⟩
            rw [ite_eq_right a]
            by_cases b : (byte x (i + 2) == 33) = true
            · rw [ite_eq_left b]; exact ⟨h2, h1, Nat.le_refl _⟩
            rw [ite_eq_right b]
            have hb := blk_bnd x.length x (i + 2) 0 (c + 2) nl (by omega) (by omega)
            have := pre_bnd n x _ _ (blk x.length x (i + 2) 0 (c + 2) nl).2.2 hb.2.1 hb.1; omega
          · rw [ite_eq_right e45']; exact ⟨h2, h1, Nat.le_refl _⟩
        · rw [ite_eq_right e47]; exact ⟨h2, h1, Nat.le_refl _⟩
      · rw [ite_eq_right h]; exact ⟨h2, h1, Nat.le_refl _⟩

end LaySpec
