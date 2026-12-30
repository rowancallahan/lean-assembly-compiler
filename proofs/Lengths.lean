-- SPDX-License-Identifier: GPL-2.0-only
import ProgramList
import ProgramTree
/-! # How long the outputs of `list` and `tree` can be: never over nano's limit of 2^21 bytes, so they never give up -/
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
theorem chr_len (x : List UInt8) (b : UInt64) (o : List UInt8) : (chr x b o).length ≤ o.length + 4 := by unfold chr; split <;> simp [put]
theorem nam_len (n : Nat) : ∀ (x : List UInt8) (i e : UInt64) (o : List UInt8), (nam n x i e o).length ≤ o.length + 4 * n := by
  induction n with
  | zero => intro x i e o; exact Nat.le_refl _
  | succ n ih => intro x i e o; rw [nam]; split
                 · have := ih x (i + 1) e (chr x (rd x i) o); have := chr_len x (rd x i) o; omega
                 · omega
theorem full_len (x : List UInt8) (p : UInt64) (o : List UInt8) : (full x p o).length ≤ o.length + 45 := by
  unfold full; dsimp only; have a := nam_len 8 x p (las 8 x p (p + 8) p) o; generalize nam 8 x p (las 8 x p (p + 8) p) o = q at a ⊢; split
  · have := nam_len 3 x (p + 8) (las 3 x (p + 8) (p + 11) (p + 8)) (put q 46); simp only [put, List.length_append, List.length_singleton] at this ⊢; omega
  · omega
theorem l4_small (x : List UInt8) (p : UInt64) : (l4 x p).toNat < 10 ^ 10 := by
  have a := rd_small x p; have b := rd_small x (p + 1); have c := rd_small x (p + 2); have d := rd_small x (p + 3)
  unfold l4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
/-- a line has at most 57 bytes, or 67 with a long name -/
theorem ent_len (x : List UInt8) (p y : UInt64) (o : List UInt8) : (ent x p y o).length ≤ o.length + (if y == 1 then 67 else 57) := by
  unfold ent; dsimp only
  have h : (if rd x (p + 11) &&& 16 == 0 then full x p (put (dec 20 x (l4 x (p + 28)) o) 32) else put (full x p (lit 8 x 0x20726964 o)) 47).length ≤ o.length + 56 := by
    split
    · have := full_len x p (put (dec 20 x (l4 x (p + 28)) o) 32); have := dec_len 10 20 x _ o (l4_small x (p + 28)) (by decide)
      simp only [put, List.length_append, List.length_singleton] at *; omega
    · have := full_len x p (lit 8 x 0x20726964 o); have := lit_len 4 8 x 0x20726964 o (by decide); simp only [put, List.length_append, List.length_singleton]; omega
  generalize (if rd x (p + 11) &&& 16 == 0 then full x p (put (dec 20 x (l4 x (p + 28)) o) 32) else put (full x p (lit 8 x 0x20726964 o)) 47) = q at h ⊢
  split
  · have e1 : ∀ r, (lit 8 x 0x6e20676e6f6c20 r).length ≤ r.length + 7 := fun r => lit_len 7 8 x _ r (by decide)
    have e2 : ∀ r, (lit 8 x 0x656d61 r).length ≤ r.length + 3 := fun r => lit_len 3 8 x _ r (by decide)
    have := e1 q; have := e2 (lit 8 x 0x6e20676e6f6c20 q); simp only [put, List.length_append, List.length_singleton] at *; omega
  · simp only [put, List.length_append, List.length_singleton]; omega
/-- 57 bytes for each entry of 32; a long name has an entry of its own, which pays for its 10 bytes -/
theorem go_len (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (n : Nat) : ∀ (p h k u : UInt64) (o : List UInt8),
    (go n x p h k u o).length ≤ o.length + 57 * ((x.length + 31 - p.toNat) / 32) + (if h == 0 then 0 else 10) + 70 := by
  have ln : (len x).toNat = x.length := by simp only [len, UInt64.toNat_ofNat']; omega
  induction n with
  | zero => intro p h k u o; rw [go]; omega
  | succ n ih =>
    intro p h k u o; rw [go]; split
    · rename_i q; rw [u64, ln] at q
      have a : (p + 32).toNat = p.toNat + 32 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have s : (x.length + 31 - p.toNat) / 32 = (x.length + 31 - (p + 32).toNat) / 32 + 1 := by rw [a]; omega
      rw [s]; have z : ∀ b : Bool, (if b = true then 0 else 10) ≤ 10 := fun b => by cases b <;> decide
      have E1 := ent_len x p 1 o; have E0 := ent_len x p 0 o; simp only [beq_self_eq_true, if_true, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false] at E1 E0
      have z0 : ∀ k u o, (go n x (p + 32) 0 k u o).length ≤ o.length + 57 * ((x.length + 31 - (p + 32).toNat) / 32) + 70 := fun k u o => by have := ih (p + 32) 0 k u o; simpa using this
      split
      · have := z0 0 (u + h) o; omega
      · split
        · split
          · have := ih (p + 32) (h + 1) (rd x (p + 13)) u o; have := z (h + 1 == 0); omega
          · have := ih (p + 32) 1 (rd x (p + 13)) (u + h) o; have := z ((1 : UInt64) == 0); omega
        · split
          · split
            · rename_i w; have := z0 0 u (ent x p 1 o)
              have hz : (h == 0) = false := by simp only [Bool.and_eq_true, bne_iff_ne] at w; simpa using w.1
              rw [hz]; simp only [Bool.false_eq_true, if_false]; omega
            · have := z0 0 (u + h) (ent x p 0 o); omega
          · have := z0 0 (u + h) o; omega
    · split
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
theorem m_len (x : List UInt8) (hx : x.length ≤ 2 ^ 20) : (m x).length ≤ 2 ^ 21 := by
  have := go_len x hx (len' x) 0 0 0 0 []; simp at this; exact Nat.le_trans this (by omega)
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
