-- SPDX-License-Identifier: GPL-2.0-only
import ProgramList
import ProgramTree
import ProgramPath
import ProgramOnce
import ProgramSwap
import ProgramDrive
import Chains
/-! # How long the outputs of `drive`, `swap` and the six disk programs can be: never over nano's limit of 2^21 bytes, so they never give up -/
namespace Lengths
theorem u64 (a b : UInt64) : (a < b) = (a.toNat < b.toNat) := propext UInt64.lt_iff_toNat_lt
theorem rd_small (x : List UInt8) (p : UInt64) : (rd x p).toNat < 256 := by unfold rd; rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
end Lengths
namespace Entries.Long
open Lengths
/-! ## `list`, for any input -/
/-- a number below 10 ^ k has at most k digits -/
theorem dec_len (k : Nat) : ∀ (n : Nat) (x : List UInt8) (a : UInt64) (o : List UInt8), a.toNat < 10 ^ k → 1 ≤ k → (dec n x a o).length ≤ o.length + k := by
  induction k with
  | zero => intro n x a o _ h; omega
  | succ k ih =>
    intro n x a o h _; cases n with
    | zero => exact Nat.le_add_right _ _
    | succ n =>
      rw [dec]; split
      · simp [put]
      · rename_i q; rw [u64, show UInt64.toNat 10 = 10 from rfl] at q
        have d : (a / 10).toNat = a.toNat / 10 := by rw [UInt64.toNat_div]; rfl
        have p : a.toNat < 10 ^ k * 10 := by rw [← Nat.pow_succ]; exact h
        have := ih n x (a / 10) o (by rw [d]; omega) (by cases k with | zero => simp at p; omega | succ k => omega)
        simp only [put, List.length_append, List.length_singleton]; omega
theorem dec_fuel (n : Nat) : ∀ (x : List UInt8) (a : UInt64) (o : List UInt8), (dec n x a o).length ≤ o.length + n := by
  induction n with
  | zero => intro x a o; exact Nat.le_refl _
  | succ n ih => intro x a o; rw [dec]; split
                 · simp [put]
                 · have := ih x (a / 10) o; simp only [put, List.length_append, List.length_singleton]; omega
/-- a word with at most k letters -/
theorem lit_len (k : Nat) : ∀ (n : Nat) (x : List UInt8) (s : UInt64) (o : List UInt8), s.toNat < 256 ^ k → (lit n x s o).length ≤ o.length + k := by
  induction k with
  | zero => intro n x s o h; have h : s = 0 := UInt64.toNat_inj.1 (by simp at h; simp [h]); subst h; cases n <;> simp [lit]
  | succ k ih =>
    intro n x s o h; cases n with
    | zero => exact Nat.le_add_right _ _
    | succ n =>
      rw [lit]; split
      · omega
      · have d : (s >>> 8).toNat = s.toNat / 256 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
        have := ih n x (s >>> 8) (put o (s &&& 255)) (by rw [d]; rw [Nat.pow_succ] at h; omega)
        simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
/-! the program counts what it writes, and the count is exact -/
theorem dec_count (n : Nat) : ∀ (x : List UInt8) (a : UInt64) (o : List UInt8), n < 2 ^ 32 → (dec n x a o).length = o.length + (digitCount n a).toNat ∧ (digitCount n a).toNat ≤ n := by
  induction n with
  | zero => intro x a o _; exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih => intro x a o h; rw [dec, digitCount]; split
                 · simp [put]
                 · obtain ⟨h1, h2⟩ := ih x (a / 10) o (by omega)
                   have : (digitCount n (a / 10) + 1).toNat = (digitCount n (a / 10)).toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
                   rw [this]; simp only [put, List.length_append, List.length_singleton, h1]; omega
theorem nam_count (n : Nat) : ∀ (x : List UInt8) (i e s : UInt64) (o : List UInt8), s.toNat + 4 * n < 2 ^ 32 →
    (nam n x i e o).length + s.toNat = o.length + (namS n x i e s).toNat ∧ (namS n x i e s).toNat ≤ s.toNat + 4 * n := by
  induction n with
  | zero => intro x i e s o _; exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    intro x i e s o h; rw [nam, namS]; split
    · unfold chr; split
      · have a : (s + 1).toNat = s.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have := ih x (i + 1) e (s + 1) (put o (rd x i)) (by omega); rw [a] at this; simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
      · have a : (s + 4).toNat = s.toNat + 4 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have := ih x (i + 1) e (s + 4) (put (put (put (put o 92) 120) (hexd (rd x i >>> 4))) (hexd (rd x i &&& 15))) (by omega); rw [a] at this; simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
    · omega
theorem full_count (x : List UInt8) (p : UInt64) (o : List UInt8) : (full x p o).length = o.length + (fullS x p).toNat ∧ (fullS x p).toNat ≤ 45 := by
  unfold full fullS; dsimp only
  have a := nam_count 8 x p (las 8 x p (p + 8) (p + 1)) 0 o (by decide); simp only [UInt64.reduceToNat] at a
  generalize nam 8 x p (las 8 x p (p + 8) (p + 1)) o = q at a ⊢; generalize namS 8 x p (las 8 x p (p + 8) (p + 1)) 0 = r at a ⊢; split
  · have e : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have := nam_count 3 x (p + 8) (las 3 x (p + 8) (p + 11) (p + 8)) (r + 1) (put q 46) (by omega); rw [e] at this; simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
  · omega
theorem lon_count (n : Nat) : ∀ (x : List UInt8) (p c e s : UInt64) (o : List UInt8), s.toNat + 6 * n < 2 ^ 32 →
    (lon n x p c e o).length + s.toNat = o.length + (lonS n x p c e s).toNat ∧ (lonS n x p c e s).toNat ≤ s.toNat + 6 * n := by
  induction n with
  | zero => intro x p c e s o _; exact ⟨rfl, Nat.le_refl _⟩
  | succ n ih =>
    intro x p c e s o h; rw [lon, lonS]; split
    · unfold uch; split
      · have a : (s + 1).toNat = s.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have := ih x p (c + 1) e (s + 1) (put o (un x p c)) (by omega); rw [a] at this; simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
      · have a : (s + 6).toNat = s.toNat + 6 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have := ih x p (c + 1) e (s + 6) (put (put (put (put (put (put o 92) 117) (hexd (un x p c >>> 12))) (hexd ((un x p c >>> 8) &&& 15))) (hexd ((un x p c >>> 4) &&& 15))) (hexd (un x p c &&& 15))) (by omega)
        rw [a] at this; simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
    · omega
theorem add_small (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 32) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; omega
/-- a line has exactly this many bytes, and never more than 1605 -/
theorem ent_count (x : List UInt8) (p h l : UInt64) (o : List UInt8) : (ent x p h l o).length = o.length + (siz x p h l).toNat ∧ (siz x p h l).toNat ≤ 1605 := by
  unfold ent siz; dsimp only
  have L : ∀ (n : Nat) (s : UInt64) (r : List UInt8), (lit n x s r).length = r.length + (lit n x s []).length := by
    intro n; induction n with
    | zero => intro s r; simp [lit]
    | succ n ih => intro s r; rw [lit, lit]; split
                   · simp
                   · rw [ih, ih _ (put [] _)]; simp [put]; omega
  have K : ∀ (n : Nat) (s : UInt64) (y : List UInt8), lit n x s [] = lit n y s [] := by
    intro n; suffices ∀ (s : UInt64) (y r : List UInt8), lit n x s r = lit n y s r from fun s y => this s y []
    induction n with
    | zero => intro s y r; rfl
    | succ n ih => intro s y r; rw [lit, lit, ih _ y]
  have q : (if rd x (p + 11) &&& 16 == 0 then full x p (put (dec 20 x (l4 x (p + 28)) o) 32) else put (full x p (lit 8 x 0x20726964 o)) 47).length = o.length + (fullS x p + (if rd x (p + 11) &&& 16 == 0 then digitCount 20 (l4 x (p + 28)) + 1 else 5)).toNat ∧ (fullS x p + (if rd x (p + 11) &&& 16 == 0 then digitCount 20 (l4 x (p + 28)) + 1 else 5)).toNat ≤ 66 := by
    split
    · obtain ⟨a1, a2⟩ := dec_count 20 x (l4 x (p + 28)) o (by decide); obtain ⟨b1, b2⟩ := full_count x p (put (dec 20 x (l4 x (p + 28)) o) 32)
      have e := add_small (digitCount 20 (l4 x (p + 28))) 1 (by simp only [UInt64.reduceToNat]; omega); simp only [UInt64.reduceToNat] at e
      rw [add_small _ _ (by omega), e, b1]; simp only [put, List.length_append, List.length_singleton]; omega
    · obtain ⟨b1, b2⟩ := full_count x p (lit 8 x 0x20726964 o)
      rw [add_small _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [put, List.length_append, List.length_singleton, UInt64.reduceToNat]
      rw [b1, L, K _ _ [], show (lit 8 [] 0x20726964 []).length = 4 by decide +kernel]; omega
  generalize (if rd x (p + 11) &&& 16 == 0 then full x p (put (dec 20 x (l4 x (p + 28)) o) 32) else put (full x p (lit 8 x 0x20726964 o)) 47) = r at q ⊢
  generalize fullS x p + (if rd x (p + 11) &&& 16 == 0 then digitCount 20 (l4 x (p + 28)) + 1 else 5) = f at q ⊢
  split
  · rw [add_small _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [put, List.length_append, List.length_singleton, UInt64.reduceToNat]; omega
  · split
    · rw [add_small _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [put, List.length_append, List.length_singleton, UInt64.reduceToNat]
      rw [L, L _ _ (lit _ _ _ _), L _ _ r, K _ 0x6465 [], K _ 0x67616d616420656d [], K _ 0x616e20676e6f6c20 [], show (lit 8 [] 0x6465 []).length = 2 by decide +kernel, show (lit 8 [] 0x67616d616420656d []).length = 8 by decide +kernel, show (lit 8 [] 0x616e20676e6f6c20 []).length = 8 by decide +kernel]; omega
    · have e := add_small f 9 (by simp only [UInt64.reduceToNat]; omega); simp only [UInt64.reduceToNat] at e
      have := lon_count 255 x p 0 l (f + 9) (lit 8 x 0x2720676e6f6c20 r) (by omega)
      rw [L, K _ _ [], show (lit 8 [] 0x2720676e6f6c20 []).length = 7 by decide +kernel] at this; simp only [put, List.length_append, List.length_singleton]; omega
/-- it stops at the first line behind 900000 bytes -/
theorem go_len (x : List UInt8) (n : Nat) : ∀ (p h k u z : UInt64) (o : List UInt8), z.toNat = o.length → o.length ≤ 901700 → (go n x p h k u z o).length ≤ 902000 := by
  induction n with
  | zero => intro p h k u z o _ b; rw [go]; omega
  | succ n ih =>
    intro p h k u z o e b; rw [go]
    have line : ∀ (h l h' k' u' : UInt64), ¬900000 < z → (go n x (p + 32) h' k' u' (z + siz x p h l) (ent x p h l o)).length ≤ 902000 := fun h l h' k' u' s => by
      obtain ⟨a1, a2⟩ := ent_count x p h l o
      rw [u64, show UInt64.toNat 900000 = 900000 from rfl] at s
      exact ih _ _ _ _ _ _ (by rw [add_small _ _ (by omega), a1, e]) (by omega)
    by_cases s : 900000 < z
    · rw [if_pos s]; omega
    rw [if_neg s]
    by_cases q : p < len x
    · rw [if_pos q]; split
      · exact ih _ _ _ _ _ _ e b
      · split
        · split <;> exact ih _ _ _ _ _ _ e b
        · split
          · split <;> exact line _ _ _ _ _ s
          · exact ih _ _ _ _ _ _ e b
    · rw [if_neg q]; split
      · omega
      · have a1 := dec_fuel 20 x (u + h) o
        have L : ∀ s r, (lit 8 x s r).length ≤ r.length + 8 := fun s r => lit_len 8 8 x s r (Nat.lt_of_lt_of_le s.toNat_lt (by decide))
        have a2 := L 0x2073656365697020 (dec 20 x (u + h) o); generalize lit 8 x 0x2073656365697020 (dec 20 x (u + h) o) = r2 at *
        have a3 := L 0x20676e6f6c20666f r2; generalize lit 8 x 0x20676e6f6c20666f r2 = r3 at *
        have a4 := L 0x65622073656d616e r3; generalize lit 8 x 0x65622073656d616e r3 = r4 at *
        have a5 := L 0x206f7420676e6f6c r4; generalize lit 8 x 0x206f7420676e6f6c r4 = r5 at *
        have a6 := L 0x676e6968746f6e r5
        simp only [put, List.length_append, List.length_singleton]; omega
/-- **the output of `list`** is within the limit, whatever the directory is -/
theorem m_len (x : List UInt8) : (m x).length ≤ 902000 := go_len x (len' x) 0 0 0 0 0 [] rfl (by decide)
end Entries.Long
namespace Tree.Long
open Lengths
/-! ## `tree`, if it has at most 500000 bytes of room; `drive` never gives it more -/
/-- a word with at most k letters -/
theorem lit_len (k : Nat) : ∀ (n : Nat) (x : List UInt8) (s : UInt64) (o : List UInt8), s.toNat < 256 ^ k → (lit n x s o).length ≤ o.length + k := by
  induction k with
  | zero => intro n x s o h; have h : s = 0 := UInt64.toNat_inj.1 (by simp at h; simp [h]); subst h; cases n <;> simp [lit]
  | succ k ih =>
    intro n x s o h; cases n with
    | zero => exact Nat.le_add_right _ _
    | succ n =>
      rw [lit]; split
      · omega
      · have d : (s >>> 8).toNat = s.toNat / 256 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
        have := ih n x (s >>> 8) (put o (s &&& 255)) (by rw [d]; rw [Nat.pow_succ] at h; omega)
        simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
theorem len_nat (x : List UInt8) (hx : x.length ≤ 2 ^ 20) : (len x).toNat = x.length := by simp only [len, UInt64.toNat_ofNat']; omega
theorem next (i : UInt64) (h : i.toNat < 2 ^ 63) : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem copy_len (n : Nat) : ∀ (x : List UInt8) (i e : UInt64) (o : List UInt8), e.toNat < 2 ^ 63 → (copy n x i e o).length ≤ o.length + (e.toNat - i.toNat) := by
  induction n with
  | zero => intro x i e o _; exact Nat.le_add_right _ _
  | succ n ih =>
    intro x i e o he; rw [copy]; split
    · rename_i q; rw [u64] at q; have := ih x (i + 1) e (put o (rd x i)) he; rw [next i (by omega)] at this; simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
    · omega
/-- the place that was looked for: not before the beginning, and not behind the end; if the beginning lies there, it is the beginning -/
theorem upto_place (n : Nat) : ∀ (x : List UInt8) (c i e : UInt64), e.toNat < 2 ^ 63 → i.toNat ≤ (upto n x c i e).toNat ∧ (i.toNat ≤ e.toNat → (upto n x c i e).toNat ≤ e.toNat) ∧ (e.toNat ≤ i.toNat → upto n x c i e = i) := by
  induction n with
  | zero => intro x c i e _; exact ⟨Nat.le_refl _, id, fun _ => rfl⟩
  | succ n ih =>
    intro x c i e he; rw [upto]; split
    · rename_i q; rw [u64] at q; split
      · exact ⟨Nat.le_refl _, fun h => h, fun _ => rfl⟩
      · obtain ⟨a, b, _⟩ := ih x c (i + 1) e he; rw [next i (by omega)] at a b; exact ⟨by omega, fun _ => b (by omega), fun h => by omega⟩
    · exact ⟨Nat.le_refl _, fun h => h, fun _ => rfl⟩
/-- a line: `i` its beginning, `j` its end, `r` behind the first space, or behind its end -/
structure Within (x : List UInt8) (e i j : UInt64) : Prop where
  e6 : 6 ≤ e.toNat
  e' : e.toNat ≤ 2 ^ 21
  ij : i.toNat ≤ j.toNat
  j' : j.toNat ≤ 2 ^ 20
theorem nam_place {x e i j} (A : Within x e i j) : i.toNat + 1 ≤ (nam x i j).toNat ∧ (nam x i j).toNat ≤ j.toNat + 1 := by
  have := A.j'; obtain ⟨a, b, _⟩ := upto_place (len' x) x 32 i j (by omega); have b := b A.ij; unfold nam; rw [next _ (by omega)]; omega
theorem size_nat {x e i j} (A : Within x e i j) : (size x e i j).toNat = j.toNat - i.toNat + (e.toNat - 6) + (if rd x (nam x i j) == 112 then 2 else if rd x i == 100 && dir x e i j == 0 then 17 else 1) := by
  have a := A.e6; have b := A.e'; have c := A.ij; have d := A.j'
  have e1 : (j - i).toNat = j.toNat - i.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 c)
  have e2 : (e - 6).toNat = e.toNat - 6 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 a)
  have s : ∀ k : UInt64, k.toNat < 100 → (j - i + (e - 6) + k).toNat = j.toNat - i.toNat + (e.toNat - 6) + k.toNat := fun k hk => by rw [UInt64.toNat_add, UInt64.toNat_add, e1, e2]; omega
  unfold size; split
  · exact s 2 (by decide)
  · split
    · exact s 17 (by decide)
    · exact s 1 (by decide)
/-- the new line is as long as `size` says, or one byte longer: `ls` never writes a line without a space, but we do not say so here -/
theorem line_len {x e i j} (A : Within x e i j) (o : List UInt8) : (line x e i j o).length ≤ o.length + (size x e i j).toNat + 1 := by
  have a := A.e6; have b := A.e'; have c := A.ij; have d := A.j'; obtain ⟨n1, n2⟩ := nam_place A
  have C := fun i e o (h : e.toNat < 2 ^ 63) => copy_len (len' x) x i e o h
  rw [size_nat A]; unfold line; split
  · have c1 := C 6 e o (by omega); have c2 := C i j (put (copy (len' x) x 6 e o) 32) (by omega)
    simp only [put, List.length_append, List.length_singleton, show UInt64.toNat 6 = 6 from rfl] at *; omega
  · dsimp only
    have c1 := C i (nam x i j) o (by omega); have c2 := C 6 e (copy (len' x) x i (nam x i j) o) (by omega)
    have c3 := C (nam x i j) j (copy (len' x) x 6 e (copy (len' x) x i (nam x i j) o)) (by omega)
    generalize copy (len' x) x (nam x i j) j (copy (len' x) x 6 e (copy (len' x) x i (nam x i j) o)) = q at *
    rw [show UInt64.toNat 6 = 6 from rfl] at c2
    split
    · have L : ∀ s r, (lit 8 x s r).length ≤ r.length + 8 := fun s r => lit_len 8 8 x s r (Nat.lt_of_lt_of_le s.toNat_lt (by decide))
      have l1 := L 0x6f6f6c20746f6e20 q; have l2 := L 0x6f746e692064656b (lit 8 x 0x6f6f6c20746f6e20 q)
      simp only [put, List.length_append, List.length_singleton]; omega
    · simp only [put, List.length_append, List.length_singleton]; omega
/-- a directory that is to come is not longer than its line -/
theorem path_len {x e i j} (A : Within x e i j) (hj : rd x i ≠ 10 → i.toNat < j.toNat) (h : (dir x e i j == 0) = false) (o : List UInt8) :
    (put (put (copy (len' x) x (nam x i j) (dir x e i j) (copy (len' x) x 6 e o)) 47) 10).length ≤ o.length + (size x e i j).toNat := by
  have a := A.e6; have b := A.e'; have c := A.ij; have d := A.j'; obtain ⟨n1, n2⟩ := nam_place A
  have k : rd x i = 100 ∧ dir x e i j = upto (len' x) x 47 (nam x i j) j := by
    unfold dir at h ⊢; dsimp only at h ⊢; split at h
    · rename_i q; rw [if_pos q]; simp only [Bool.and_eq_true, beq_iff_eq] at q; exact ⟨q.1.1, rfl⟩
    · cases h
  have hj := hj (by rw [k.1]; decide)
  obtain ⟨p1, p2, p3⟩ := upto_place (len' x) x 47 (nam x i j) j (by omega); rw [← k.2] at p1 p2 p3
  have p4 : (dir x e i j).toNat - (nam x i j).toNat ≤ j.toNat - i.toNat - 1 := by
    by_cases q : (nam x i j).toNat ≤ j.toNat
    · have := p2 q; omega
    · rw [p3 (by omega)]; omega
  have p5 : (dir x e i j).toNat ≤ j.toNat + 1 := by
    by_cases q : (nam x i j).toNat ≤ j.toNat
    · have := p2 q; omega
    · rw [p3 (by omega)]; omega
  have c1 := copy_len (len' x) x 6 e o (by omega); have c2 := copy_len (len' x) x (nam x i j) (dir x e i j) (copy (len' x) x 6 e o) (by omega)
  have s : j.toNat - i.toNat + (e.toNat - 6) + 1 ≤ (size x e i j).toNat := by rw [size_nat A]; split <;> (try split) <;> omega
  rw [show UInt64.toNat 6 = 6 from rfl] at c1
  simp only [put, List.length_append, List.length_singleton]; omega
/-- the next line of the text -/
theorem next_line {x : List UInt8} (hx : x.length ≤ 2 ^ 20) {e i : UInt64} (h6 : 6 ≤ e.toNat) (he : e.toNat ≤ 2 ^ 21) (h : i < len x) :
    Within x e i (upto (len' x) x 10 i (len x)) ∧ (upto (len' x) x 10 i (len x)).toNat ≤ x.length ∧ (rd x i ≠ 10 → i.toNat < (upto (len' x) x 10 i (len x)).toNat) := by
  have ln := len_nat x hx; rw [u64, ln] at h
  obtain ⟨a, b, _⟩ := upto_place (len' x) x 10 i (len x) (by omega); rw [ln] at b; have b := b (by omega)
  refine ⟨⟨h6, he, a, by omega⟩, b, fun z => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, len' x = n + 1 := ⟨len' x - 1, by simp only [len'] at *; omega⟩
  rw [hn, upto, if_pos (by rw [u64, ln]; exact h), if_neg (by simpa using z)]
  have := (upto_place n x 10 (i + 1) (len x) (by omega)).1; rw [next i (by omega)] at this; omega
theorem dirs_len {x : List UInt8} (hx : x.length ≤ 2 ^ 20) {e : UInt64} (h6 : 6 ≤ e.toNat) (he : e.toNat ≤ 2 ^ 21) (n : Nat) : ∀ (i s : UInt64) (o : List UInt8), s.toNat + (x.length + 1 - i.toNat) * 2 ^ 22 ≤ 2 ^ 50 →
    (dirs n x e i o).length + s.toNat ≤ o.length + (sum n x e i s).toNat := by
  induction n with
  | zero => intro i s o _; exact Nat.le_refl _
  | succ n ih =>
    intro i s o hs; rw [dirs, sum]; split
    · rename_i q; obtain ⟨A, b, c⟩ := next_line hx h6 he q; dsimp only
      generalize upto (len' x) x 10 i (len x) = j at *
      have a := A.ij; have z := size_nat A
      have z1 : (size x e i j).toNat < 2 ^ 22 := by rw [z]; split <;> (try split) <;> omega
      have e1 : (j + 1).toNat = j.toNat + 1 := next j (by omega)
      have e2 : (s + size x e i j).toNat = s.toNat + (size x e i j).toNat := by rw [UInt64.toNat_add]; omega
      split
      · have := ih (j + 1) (s + size x e i j) o (by rw [e1, e2]; omega); omega
      · rename_i w; have := path_len A c (by simpa using w) o; have := ih (j + 1) (s + size x e i j) (put (put (copy (len' x) x (nam x i j) (dir x e i j) (copy (len' x) x 6 e o)) 47) 10) (by rw [e1, e2]; omega); omega
    · exact Nat.le_refl _
theorem lines_len {x : List UInt8} (hx : x.length ≤ 2 ^ 20) {e : UInt64} (h6 : 6 ≤ e.toNat) (he : e.toNat ≤ 2 ^ 21) (n : Nat) : ∀ (i r : UInt64) (o : List UInt8),
    (lines n x e i r o).length ≤ o.length + r.toNat + (x.length + 1 - i.toNat) := by
  induction n with
  | zero => intro i r o; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | succ n ih =>
    intro i r o; rw [lines]; split
    · rename_i q; obtain ⟨A, b, c⟩ := next_line hx h6 he q; dsimp only
      generalize upto (len' x) x 10 i (len x) = j at *
      have a := A.ij; have e1 : (j + 1).toNat = j.toNat + 1 := next j (by omega)
      split
      · rename_i w; have w' := UInt64.le_iff_toNat_le.1 w; have := ih (j + 1) (r - size x e i j) (line x e i j o); rw [UInt64.toNat_sub_of_le _ _ w] at this
        have := line_len A o; omega
      · omega
    · omega
theorem lits (x : List UInt8) (s : UInt64) (r : List UInt8) : (lit 8 x s r).length ≤ r.length + 8 := lit_len 8 8 x s r (Nat.lt_of_lt_of_le s.toNat_lt (by decide))
theorem stop_len (x o : List UInt8) : (stop x o).length ≤ o.length + 65 := by
  unfold stop
  have a := lits x 0x20646570706f7473 o; generalize lit 8 x 0x20646570706f7473 o = r at *
  have a := lits x 0x6f6d203a65726568 r; generalize lit 8 x 0x6f6d203a65726568 r = r at *
  have a := lits x 0x206e616874206572 r; generalize lit 8 x 0x206e616874206572 r = r at *
  have a := lits x 0x6220303030303035 r; generalize lit 8 x 0x6220303030303035 r = r at *
  have a := lits x 0x726f202c73657479 r; generalize lit 8 x 0x726f202c73657479 r = r at *
  have a := lits x 0x6964203030303120 r; generalize lit 8 x 0x6964203030303120 r = r at *
  have a := lits x 0x6569726f74636572 r; generalize lit 8 x 0x6569726f74636572 r = r at *
  have a := lits x 0x73 r
  simp only [put, List.length_append, List.length_singleton]; omega
theorem lost_len (x : List UInt8) (e : UInt64) (o : List UInt8) (he : e.toNat < 2 ^ 63) : (lost x e o).length ≤ o.length + (e.toNat - 6) + 57 := by
  unfold lost; have a := copy_len (len' x) x 6 e o he; rw [show UInt64.toNat 6 = 6 from rfl] at a; generalize copy (len' x) x 6 e o = r at *
  have a := lits x 0x6f6f6c20746f6e20 r; generalize lit 8 x 0x6f6f6c20746f6e20 r = r at *
  have a := lits x 0x6f746e692064656b r; generalize lit 8 x 0x6f746e692064656b r = r at *
  have a := lits x 0x746f6e6e6163203a r; generalize lit 8 x 0x746f6e6e6163203a r = r at *
  have a := lits x 0x6e65706f20656220 r; generalize lit 8 x 0x6e65706f20656220 r = r at *
  have a := lits x 0x7420726f202c6465 r; generalize lit 8 x 0x7420726f202c6465 r = r at *
  have a := lits x 0x6f6f742073656b61 r; generalize lit 8 x 0x6f6f742073656b61 r = r at *
  have a := lits x 0x676e6f6c20 r
  simp only [put, List.length_append, List.length_singleton]; omega
/-- the output: the directories that are to come, those of this text, and its lines; the last two are each at most as long as the room, but for one byte for each line -/
theorem m_len (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (hr : (rd x 3 * 65536 + rd x 4 * 256 + rd x 5).toNat ≤ 500000) : (m x).length ≤ 2 ^ 21 := by
  have ln := len_nat x hx
  unfold m; dsimp only; generalize rd x 3 * 65536 + rd x 4 * 256 + rd x 5 = room at *
  have he : (upto (len' x) x 10 6 (len x)).toNat ≤ max 6 x.length ∧ 6 ≤ (upto (len' x) x 10 6 (len x)).toNat := by
    obtain ⟨a, b, c⟩ := upto_place (len' x) x 10 6 (len x) (by omega); rw [ln, show UInt64.toNat 6 = 6 from rfl] at b c; refine ⟨?_, a⟩
    by_cases q : 6 ≤ x.length
    · have := b q; omega
    · rw [c (by omega)]; exact Nat.le_max_left _ _
  generalize upto (len' x) x 10 6 (len x) = e at *
  have hf : (upto (len' x) x 0 e (len x)).toNat ≤ max 6 x.length ∧ e.toNat ≤ (upto (len' x) x 0 e (len x)).toNat := by
    obtain ⟨a, b, c⟩ := upto_place (len' x) x 0 e (len x) (by omega); rw [ln] at b c; refine ⟨?_, a⟩
    by_cases q : e.toNat ≤ x.length
    · have := b q; omega
    · rw [c (by omega)]; exact he.1
  generalize upto (len' x) x 0 e (len x) = f at *
  have e1 := next e (by omega); have f1 := next f (by omega)
  have c1 := copy_len (len' x) x (e + 1) f [] (by omega); generalize copy (len' x) x (e + 1) f [] = c at *
  simp only [List.length_nil] at c1
  have sm := fun r => stop_len x r
  have ls := fun r => lines_len hx he.2 (by omega) (len' x) (f + 1) room r
  have p : ∀ (r : List UInt8) b, (put r b).length = r.length + 1 := fun r b => by simp [put]
  split
  · split
    · rename_i q; rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_sub_of_le e 6 (UInt64.le_iff_toNat_le.2 he.2), show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 54 = 54 from rfl] at q
      split
      · have := lost_len x e (put c 0) (by omega); rw [p] at this; omega
      · have := lost_len x e (put [] 0) (by omega); have := sm (lost x e (put [] 0)); rw [p] at *; simp only [List.length_nil] at *; omega
    · have := sm (put [] 0); rw [p] at this; simp only [List.length_nil] at this; omega
  · split
    · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq] at q; have q := UInt64.le_iff_toNat_le.1 q.1
      have d := dirs_len hx he.2 (by omega) (len' x) (f + 1) 0 c (by simp only [UInt64.toNat_zero]; omega); rw [show UInt64.toNat 0 = 0 from rfl] at d
      have := ls (put (dirs (len' x) x e (f + 1) c) 0); rw [p] at this; omega
    · have := ls (put [] 0); have := sm (lines (len' x) x e (f + 1) room (put [] 0)); rw [p] at *; simp only [List.length_nil] at *; omega
end Tree.Long
/-! ## The others -/
namespace Long
/-- `l` is at most `k` bytes longer than `o` -/
def Adds (k : Nat) (l o : List UInt8) : Prop := l.length ≤ o.length + k
theorem Adds.refl {o} : Adds 0 o o := Nat.le_refl _
theorem Adds.put {k l o v} (h : Adds k l o) : Adds (k + 1) (put l v) o := by unfold Adds at *; simp only [_root_.put, List.length_append, List.length_singleton]; omega
theorem Adds.weak {k k' l o} (h : Adds k l o) (hk : k ≤ k') : Adds k' l o := Nat.le_trans h (by omega)
theorem Adds.then {a b l m o} (h : Adds a l m) (h' : Adds b m o) : Adds (b + a) l o := by unfold Adds at *; omega
end Long
namespace Drive.Long
open _root_.Long
/-- not empty -/
def Some (l : List UInt8) : Prop := l ≠ []
/-- one step back in what `drive` has written: for its length, and for the claim that it is something -/
syntax "one_back" : tactic
syntax "is_some" : tactic
macro "recs" : tactic => `(tactic| ((repeat' split) <;> (apply Adds.weak; (repeat first | with_reducible exact Adds.refl | with_reducible assumption | one_back); omega)))
macro "some!" : tactic => `(tactic| ((repeat' split) <;> is_some))
theorem w4_a {x a o m k} (h : Adds k o m) : Adds (k + 4) (w4 x a o) m := h.put.put.put.put
theorem rcd_a {x p a b c o m k} (h : Adds k o m) : Adds (k + 16) (rcd x p a b c o) m := w4_a (w4_a (w4_a (w4_a h)))
theorem rcd_s {x p a b c o} : Some (rcd x p a b c o) := by unfold rcd w4 put Some; simp
theorem nxt_s {x f a n o} : Some (nxt x f a n o) := rcd_s
theorem halt_s {x o} : Some (halt x o) := rcd_s
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply rcd_a)
theorem cp_a {x a b c o m k} (h : Adds k o m) : Adds (k + 16) (cp x a b c o) m := rcd_a h
theorem pk_a {x a s o m k} (h : Adds k o m) : Adds (k + 16) (pk x a s o) m := rcd_a h
theorem ce_a {x a s o m k} (h : Adds k o m) : Adds (k + 16) (ce x a s o) m := rcd_a h
theorem run_a {x a s o m k} (h : Adds k o m) : Adds (k + 16) (run x a s o) m := rcd_a h
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply cp_a)
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply pk_a)
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply ce_a)
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply run_a)
theorem nxt_a {x f a n o m k} (h : Adds k o m) : Adds (k + 64) (nxt x f a n o) m := rcd_a (rcd_a (rcd_a (rcd_a h)))
theorem halt_a {x o m k} (h : Adds k o m) : Adds (k + 64) (halt x o) m := (rcd_a h).weak (by omega)
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply nxt_a)
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply halt_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact nxt_s)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact halt_s)
theorem step_a {x n s o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 200) (step x n s o) l0 := by
  unfold step; (try dsimp only); recs
theorem step_s {x n s o} : Some (step x n s o) := by unfold step; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply step_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact step_s)
theorem tell_a {x b o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 300) (tell x b o) l0 := by
  unfold tell; (try dsimp only); recs
theorem tell_s {x b o} : Some (tell x b o) := by unfold tell; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply tell_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact tell_s)
theorem came_a {x n o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 300) (came x n o) l0 := by
  unfold came; (try dsimp only); recs
theorem came_s {x n o} : Some (came x n o) := by unfold came; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply came_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact came_s)
theorem tool_a {x t n o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 200) (tool x t n o) l0 := by
  unfold tool; (try dsimp only); recs
theorem tool_s {x t n o} : Some (tool x t n o) := by unfold tool; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply tool_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact tool_s)
theorem look_a {x n w m t o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 300) (look x n w m t o) l0 := by
  unfold look; (try dsimp only); recs
theorem look_s {x n w m t o} : Some (look x n w m t o) := by unfold look; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply look_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact look_s)
theorem dirs_a {x n o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 200) (dirs x n o) l0 := by
  unfold dirs; (try dsimp only); recs
theorem dirs_s {x n o} : Some (dirs x n o) := by unfold dirs; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply dirs_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact dirs_s)
theorem tree_a {x y n o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 500) (tree x y n o) l0 := by
  unfold tree; (try dsimp only); recs
theorem tree_s {x y n o} : Some (tree x y n o) := by unfold tree; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply tree_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact tree_s)
theorem fail_a {x c o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 700) (fail x c o) l0 := by
  unfold fail; (try dsimp only); recs
theorem fail_s {x c o} : Some (fail x c o) := by unfold fail; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply fail_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact fail_s)
theorem begin'_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 600) (begin' x o) l0 := by
  unfold begin'; (try dsimp only); recs
theorem begin'_s {x o} : Some (begin' x o) := by unfold begin'; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply begin'_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact begin'_s)
theorem found_a {x n o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 800) (found x n o) l0 := by
  unfold found; (try dsimp only); recs
theorem found_s {x n o} : Some (found x n o) := by unfold found; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply found_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact found_s)
theorem big_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 800) (big x o) l0 := by
  unfold big; (try dsimp only); recs
theorem big_s {x o} : Some (big x o) := by unfold big; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply big_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact big_s)
theorem ask_a {x p n k t c o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1100) (ask x p n k t c o) l0 := by
  unfold ask; (try dsimp only); recs
theorem ask_s {x p n k t c o} : Some (ask x p n k t c o) := by unfold ask; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply ask_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact ask_s)
theorem name_a {x i o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1300) (name x i o) l0 := by
  unfold name; (try dsimp only); recs
theorem name_s {x i o} : Some (name x i o) := by unfold name; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply name_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact name_s)
theorem got_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1500) (got x o) l0 := by
  unfold got; (try dsimp only); recs
theorem got_s {x o} : Some (got x o) := by unfold got; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply got_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact got_s)
theorem more_a {x s c o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1300) (more x s c o) l0 := by
  unfold more; (try dsimp only); recs
theorem more_s {x s c o} : Some (more x s c o) := by unfold more; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply more_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact more_s)
theorem sect_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1500) (sect x o) l0 := by
  unfold sect; (try dsimp only); recs
theorem sect_s {x o} : Some (sect x o) := by unfold sect; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply sect_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact sect_s)
theorem sent_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1500) (sent x o) l0 := by
  unfold sent; (try dsimp only); recs
theorem sent_s {x o} : Some (sent x o) := by unfold sent; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply sent_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact sent_s)
theorem part_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1100) (part x o) l0 := by
  unfold part; (try dsimp only); recs
theorem part_s {x o} : Some (part x o) := by unfold part; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply part_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact part_s)
theorem draw_a {x a z o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 200) (draw x a z o) l0 := by
  unfold draw; (try dsimp only); recs
theorem draw_s {x a z o} : Some (draw x a z o) := by unfold draw; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply draw_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact draw_s)
theorem key_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 200) (key x o) l0 := by
  unfold key; (try dsimp only); recs
theorem key_s {x o} : Some (key x o) := by unfold key; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply key_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact key_s)
theorem show'_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 600) (show' x o) l0 := by
  unfold show'; (try dsimp only); recs
theorem show'_s {x o} : Some (show' x o) := by unfold show'; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply show'_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact show'_s)
theorem around_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 200) (around x o) l0 := by
  unfold around; (try dsimp only); recs
theorem around_s {x o} : Some (around x o) := by unfold around; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply around_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact around_s)
theorem paint_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 200) (paint x o) l0 := by
  unfold paint; (try dsimp only); recs
theorem paint_s {x o} : Some (paint x o) := by unfold paint; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply paint_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact paint_s)
theorem dev_a {x i n s o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 400) (dev x i n s o) l0 := by
  unfold dev; (try dsimp only); recs
theorem dev_s {x i n s o} : Some (dev x i n s o) := by unfold dev; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply dev_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact dev_s)
theorem wipe_a {x h w m} (n : Nat) : ∀ {y o k}, Adds k o m → Adds (k + 16 * n) (wipe n x y h w o) m := by
  induction n with
  | zero => intro y o k h; exact h
  | succ n ih => intro y o k h; rw [wipe]; split; exact (ih (rcd_a h)).weak (by omega); exact h.weak (by omega)
theorem file_a {x e z m} (n : Nat) : ∀ {p a o k}, Adds k o m → Adds (k + 32 * n) (file n x p e a z o) m := by
  induction n with
  | zero => intro p a o k h; exact h
  | succ n ih => intro p a o k h; rw [file]; split; exact (ih (rcd_a (rcd_a h))).weak (by omega); exact h.weak (by omega)
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply wipe_a)
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply file_a)
theorem screen_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 18000) (screen x o) l0 := by
  unfold screen; (try dsimp only); recs
theorem screen_s {x o} : Some (screen x o) := by unfold screen; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply screen_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact screen_s)
theorem device_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 900) (device x o) l0 := by
  unfold device; (try dsimp only); recs
theorem device_s {x o} : Some (device x o) := by unfold device; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply device_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact device_s)
theorem volume_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 900) (volume x o) l0 := by
  unfold volume; (try dsimp only); recs
theorem volume_s {x o} : Some (volume x o) := by unfold volume; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply volume_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact volume_s)
theorem open'_a {x n o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 900) (open' x n o) l0 := by
  unfold open'; (try dsimp only); recs
theorem open'_s {x n o} : Some (open' x n o) := by unfold open'; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply open'_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact open'_s)
theorem start_a {x n o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 700) (start x n o) l0 := by
  unfold start; (try dsimp only); recs
theorem start_s {x n o} : Some (start x n o) := by unfold start; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply start_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact start_s)
theorem wants_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1500) (wants x o) l0 := by
  unfold wants; (try dsimp only); recs
theorem wants_s {x o} : Some (wants x o) := by unfold wants; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply wants_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact wants_s)
theorem lines_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 900) (lines x o) l0 := by
  unfold lines; (try dsimp only); recs
theorem lines_s {x o} : Some (lines x o) := by unfold lines; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply lines_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact lines_s)
theorem ended_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 700) (ended x o) l0 := by
  unfold ended; (try dsimp only); recs
theorem ended_s {x o} : Some (ended x o) := by unfold ended; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply ended_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact ended_s)
theorem meant_a {x o l0 k0} (h : Adds k0 o l0) : Adds (k0 + 1500) (meant x o) l0 := by
  unfold meant; (try dsimp only); recs
theorem meant_s {x o} : Some (meant x o) := by unfold meant; (try dsimp only); some!
macro_rules | `(tactic| one_back) => `(tactic| with_reducible apply meant_a)
macro_rules | `(tactic| is_some) => `(tactic| with_reducible exact meant_s)
theorem ite_a {c : Prop} [Decidable c] {a b m k} (h1 : Adds k a m) (h2 : Adds k b m) : Adds k (if c then a else b) m := by split <;> assumption
theorem ite_s {c : Prop} [Decidable c] {a b} (h1 : Some a) (h2 : Some b) : Some (if c then a else b) := by split <;> assumption
theorem m_a (x : List UInt8) : Adds 100000 (m x) [] := by
  unfold m; (try dsimp only); (repeat' with_reducible apply ite_a) <;> (apply Adds.weak; (repeat first | with_reducible exact Adds.refl | one_back); omega)
/-- **the output of `drive`** is never long, and never empty -/
theorem m_len (x : List UInt8) : (m x).length ≤ 2 ^ 21 := by have := m_a x; unfold Adds at this; simp only [List.length_nil] at this; omega
theorem m_some (x : List UInt8) : m x ≠ [] := by show Some (m x); unfold m; (try dsimp only); (repeat' with_reducible apply ite_s) <;> is_some
end Drive.Long
namespace Once.Long
theorem m_len (x : List UInt8) : (m x).length ≤ 2 ^ 21 := by unfold m; split <;> simp [put]
end Once.Long
namespace Swap.Long
theorem go_len (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (n : Nat) : ∀ (p : UInt64) (o : List UInt8), (go n x p o).length ≤ o.length + 4 * ((x.length + 3 - p.toNat) / 4) := by
  have ln : (len x).toNat = x.length := by simp only [len, UInt64.toNat_ofNat']; omega
  induction n with
  | zero => intro p o; exact Nat.le_add_right _ _
  | succ n ih =>
    intro p o; rw [go]; split
    · rename_i h; rw [UInt64.lt_iff_toNat_lt, ln] at h
      have a : (p + 4).toNat = p.toNat + 4 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have := ih (p + 4) (put (put (put (put o (rd x (p + 2))) (rd x (p + 1))) (rd x p)) (rd x (p + 3))); rw [a] at this
      simp only [put, List.length_append, List.length_singleton] at *; omega
    · exact Nat.le_add_right _ _
theorem m_len (x : List UInt8) (hx : x.length ≤ 2 ^ 20) : (m x).length ≤ 2 ^ 21 := Nat.le_trans (go_len x hx _ 0 []) (by simp; omega)
end Swap.Long
namespace Fat.Long
theorem p4_len (x o : List UInt8) (a : UInt64) : (p4 x o a).length = o.length + 4 := by simp [p4, put]
theorem fi_len (n : Nat) : ∀ (x : List UInt8) (b c k : UInt64) (o : List UInt8), (fi n x b c k o).length ≤ o.length + 4 * n + 5 := by
  induction n with
  | zero => intro x b c k o; rw [fi]; split; unfold fin; split <;> simp [put]; simp [put]
  | succ n ih =>
    intro x b c k o; rw [fi]; (try dsimp only)
    have := ih x b (nx x b c >>> 2) (k - 1) (p4 x o (fst x b c)); rw [p4_len] at this
    (repeat' split) <;> first | omega | (unfold fin; split <;> simp [put]; done) | (simp [p4, put]; done) | (unfold fin; split <;> simp [put] <;> omega) | (simp [p4, put]; omega)
theorem m_len (x : List UInt8) : (m x).length ≤ 2 ^ 21 := by
  unfold m; (try dsimp only)
  have f := fun (c k a : UInt64) => fi_len 65536 x (sec x 0) c k (p4 x (put (put [] 2) (spc x (sec x 0))) a)
  simp only [p4_len, put, List.length_append, List.length_nil, List.length_singleton] at f
  (repeat' split) <;> first | exact Nat.le_trans (f _ _ _) (by decide) | (simp [p4, put]; done)
/-- an answer that starts with 2 says `s` clusters' size next -/
def Unit' (s : UInt8) (l : List UInt8) : Prop := l.getD 0 0 = 2 → l.getD 1 0 = s
theorem fi_unit (s : UInt8) (n : Nat) : ∀ (x : List UInt8) (b c k : UInt64) (t : List UInt8), Unit' s (fi n x b c k (2 :: s :: t)) := by
  have z : Unit' s (put [] 0) := fun h => absurd h (by decide)
  have f : ∀ c x t, Unit' s (fin c x (2 :: s :: t)) := fun c x t => by unfold fin; split; exact z; exact fun _ => rfl
  induction n with
  | zero => intro x b c k t; rw [fi]; split; exact f _ _ _; exact z
  | succ n ih =>
    intro x b c k t; rw [fi]; (try dsimp only); (repeat' split)
    · exact f _ _ _
    · exact z
    · exact ih _ _ _ _ _
    · exact fun h => absurd h (by simp [p4, put])
    · exact z
theorem two_power (a : UInt8) (h : a.toUInt64 ≠ 0) (g : a.toUInt64 &&& (a.toUInt64 - 1) = 0) : a.toNat ≤ 128 := by
  revert h g; revert a
  have : ∀ i : Fin 256, (UInt8.ofFin i).toUInt64 ≠ 0 → (UInt8.ofFin i).toUInt64 &&& ((UInt8.ofFin i).toUInt64 - 1) = 0 → (UInt8.ofFin i).toNat ≤ 128 := by decide
  exact fun a => this a.toFin
/-- **a cluster has at most 128 sectors**, whatever the disk says: else `fat` finds nothing -/
theorem m_unit (x : List UInt8) (h : (m x).getD 0 0 = 2) : ((m x).getD 1 0).toNat ≤ 128 := by
  have z : ∀ s, Unit' s (put [] 0) := fun s h => absurd h (by decide)
  have o : ∀ s a, Unit' s (p4 x (put [] 1) a) := fun s a h => absurd h (by simp [p4, put])
  have k : Unit' (spc x (sec x 0)).toUInt8 (m x) ∧ (good x (sec x 0) = 0 → Unit' 0 (m x)) := by
    unfold m; dsimp only
    constructor
    · (repeat' split) <;> first | exact z _ | exact o _ _ | exact fun _ => rfl | exact fi_unit _ _ _ _ _ _ _
    · intro g; rw [g]; split; exact o _ _; exact z _
  by_cases g : good x (sec x 0) = 0
  · rw [k.2 g h]; decide
  rw [k.1 h]
  unfold good at g; split at g
  · split at g
    · exact absurd rfl g
    rename_i a; split at g
    · rename_i b
      obtain ⟨y, hy⟩ : ∃ y : UInt8, spc x (sec x 0) = y.toUInt64 := ⟨_, rfl⟩
      rw [hy] at a b ⊢; rw [UInt8.toUInt8_toUInt64]
      exact two_power y (by simpa using a) (by simpa using b)
    · exact absurd rfl g
  · exact absurd rfl g
end Fat.Long
namespace Path.Long
theorem caps_len (k : Nat) : ∀ (x : List UInt8) (i e : UInt64) (o : List UInt8), (caps k x i e o).length = o.length + k := by
  induction k with
  | zero => intro x i e o; rfl
  | succ k ih => intro x i e o; rw [caps]; (repeat' split) <;> (rw [ih]; simp [put]; omega)
theorem write_len (n : Nat) : ∀ (x : List UInt8) (i e : UInt64) (o : List UInt8), (write n x i e o).length ≤ o.length + 11 * n := by
  induction n with
  | zero => intro x i e o; exact Nat.le_refl _
  | succ n ih =>
    intro x i e o; rw [write]; split
    · refine Nat.le_trans (ih _ _ _ _) ?_; rw [caps_len, caps_len]; omega
    · rw [caps_len, caps_len]; omega
open _root_.Long
theorem dec_a {x} (n : Nat) : ∀ {v o m k}, Adds k o m → Adds (k + n) (dec n x v o) m := by
  induction n with
  | zero => intro v o m k h; exact h
  | succ n ih => intro v o m k h; rw [dec]; split; exact h.put.weak (by omega); exact (ih h).put
theorem lit_a {x} (n : Nat) : ∀ {s o m k}, Adds k o m → Adds (k + n) (lit n x s o) m := by
  induction n with
  | zero => intro s o m k h; exact h
  | succ n ih => intro s o m k h; rw [lit]; split; exact h.weak (by omega); exact (ih h.put).weak (by omega)
theorem state_a {x p o m k} (h : Adds k o m) : Adds (k + 80) (state x p o) m := by
  unfold state; dsimp only; (repeat' split) <;> (apply Adds.weak; (repeat first | with_reducible assumption | with_reducible apply lit_a | with_reducible apply dec_a); omega)
theorem list_a {x} (n : Nat) : ∀ {i o m k}, Adds k o m → Adds (k + 200 * n) (list n x i o) m := by
  induction n with
  | zero => intro i o m k h; exact h
  | succ n ih =>
    intro i o m k h; rw [list]; (repeat' split)
    · exact (ih (state_a (dec_a 20 h).put.put.put).put).weak (by omega)
    · exact (lit_a 8 (lit_a 8 (lit_a 8 (lit_a 8 h.put)))).weak (by omega)
    · exact h.weak (by omega)
theorem short_ite {c : Prop} [Decidable c] {a b : List UInt8} (h1 : a.length ≤ 2 ^ 21) (h2 : b.length ≤ 2 ^ 21) : (if c then a else b).length ≤ 2 ^ 21 := by split <;> assumption
/-- for a question of up to 128 KiB; `drive` asks with less than 5000 bytes -/
theorem m_len (x : List UInt8) (hx : x.length ≤ 2 ^ 17) : (m x).length ≤ 2 ^ 21 := by
  have w : ∀ i e a b c d, (write (len' x) x i e (put (put (put (put [] a) b) c) d)).length ≤ 2 ^ 21 := fun i e a b c d => Nat.le_trans (write_len ..) (by simp only [put, len', List.length_append, List.length_nil, List.length_singleton]; omega)
  have l : (list 256 x 0 (put [] 2)).length ≤ 2 ^ 21 := Nat.le_trans (list_a (x := x) 256 (i := 0) (Adds.refl (o := put [] 2))) (by simp [put])
  have p : ∀ a, (put [] a).length ≤ 2 ^ 21 := fun a => by simp [put]
  unfold m; dsimp only; (repeat' with_reducible apply short_ite) <;> first | with_reducible exact l | with_reducible exact p _ | with_reducible exact w _ _ _ _ _ _ | simp [put]
end Path.Long
namespace Dir.Long
theorem cl_len (x : List UInt8) (b : UInt64) (n : Nat) : ∀ c, dry n x b c = 2 → ∃ l, Ends x b c l ∧ ∀ o : List UInt8, (cl n x b c o).length ≤ o.length + 512 * (l.length * per x b) + 65536 := by
  induction n with
  | zero => intro c h; rw [dry] at h; cases h
  | succ n ih =>
    intro c h; rw [dry] at h
    by_cases h1 : c < 2
    · rw [if_pos h1] at h; cases h
    by_cases h2 : c < Fat.lim x b
    case neg => rw [if_neg h1, if_neg h2] at h; cases h
    rw [if_neg h1, if_pos h2] at h; dsimp only at h
    obtain ⟨f1, f2⟩ := fst_nat x b c h1 h2; have sp : (Fat.spc x b).toNat < 256 := rd_lt x (b + 13)
    have es : (Fat.fst x b c + Fat.spc x b).toNat = (Fat.fst x b c).toNat + (Fat.spc x b).toNat := by rw [UInt64.toNat_add]; omega
    have w := fun o => wr_len x 128 (Fat.fst x b c) (Fat.fst x b c + Fat.spc x b) o (by omega)
    simp only [es, Nat.add_sub_cancel_left] at w; change ∀ o, _ ≤ _ + 512 * per x b at w
    have per1 : per x b ≤ 128 := Nat.min_le_left _ _
    by_cases r2 : (zs 128 x (Fat.fst x b c) (Fat.fst x b c + Fat.spc x b) == 2) = true
    · refine ⟨[], .here (by simpa using r2), fun o => ?_⟩
      rw [cl, if_neg h1, if_pos h2]; dsimp only; rw [if_pos r2]; have := w o; simp only [List.length_nil]; omega
    rw [if_neg r2] at h
    by_cases r3 : (zs 128 x (Fat.fst x b c) (Fat.fst x b c + Fat.spc x b) == 3) = true
    case neg => rw [if_neg r3] at h; exact absurd (by simpa using h) r2
    rw [if_pos r3] at h; have full : Full x b c := ⟨h1, h2, by simpa using r3⟩
    by_cases k0 : (Fat.nx x b c &&& 3 == 0) = true
    case neg =>
      rw [if_neg k0] at h; exfalso; have h := congrArg UInt64.toNat h; unfold Fat.nx at h; dsimp only at h; split at h <;> simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at h <;> omega
    rw [if_pos k0] at h
    by_cases k1 : Fat.nx x b c >>> 2 < 0x0FFFFFF8
    · rw [if_pos k1] at h; obtain ⟨l, e, go⟩ := ih _ h
      refine ⟨c :: l, .go full k1 e, fun o => ?_⟩
      rw [cl, if_neg h1, if_pos h2]; dsimp only; rw [if_neg r2, if_pos r3, if_pos k0, if_pos k1]
      have a := go (wr 128 x (Fat.fst x b c) (Fat.fst x b c + Fat.spc x b) o); have := w o
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    · refine ⟨[c], .last full k1, fun o => ?_⟩
      rw [cl, if_neg h1, if_pos h2]; dsimp only; rw [if_neg r2, if_pos r3, if_pos k0, if_neg k1]
      have := w o; simp only [List.length_singleton]; omega
theorem m_len (x : List UInt8) (hx : x.length ≤ 2 ^ 20) : (m x).length ≤ 2 ^ 21 := by
  unfold m; dsimp only; (repeat' split) <;> first | (simp [Fat.p4, put]; done) | skip
  rename_i t; obtain ⟨l, e, go⟩ := cl_len x _ _ _ (by simpa using t); have f := e.fit x _ hx
  refine Nat.le_trans (go _) ?_; simp only [put, List.nil_append, List.length_singleton]; omega
end Dir.Long
