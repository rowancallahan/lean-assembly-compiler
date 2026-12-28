-- uses: Word
/-- the first `k` lines -/
def firstLines : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, b :: t => if b = 10 then 10 :: firstLines k t else b :: firstLines (k + 1) t
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (i a : UInt64) (o : List UInt8), x.length ≤ i.toNat + n → go n x i a o = o ++ firstLines a.toNat (x.drop i.toNat) := by
  have nil : ∀ k, firstLines k [] = [] := fun k => by cases k <;> rfl
  induction n with
  | zero => intro i a o h; rw [go, List.drop_eq_nil_of_le (by omega), nil, List.append_nil]
  | succ n ih =>
    intro i a o h
    rw [go]
    by_cases ha : a = 0
    · subst ha; simp [firstLines]
    · have hp : 0 < a.toNat := by rcases Nat.eq_zero_or_pos a.toNat with q | q; exact absurd (UInt64.toNat_inj.1 q) ha; exact q
      rw [if_neg (by simpa using ha)]
      by_cases hi : i.toNat < x.length
      · have e := suc x i hi hx
        have ea : (a - 1).toNat = a.toNat - 1 := by rw [UInt64.toNat_sub_of_le a 1 (UInt64.le_iff_toNat_le.2 hp)]; rfl
        rw [if_pos ((lt_len x i hx).2 hi), rd_at x i hi, drop_at x i hi hx, show a.toNat = (a.toNat - 1) + 1 by omega, firstLines]
        by_cases hb : x[i.toNat] = 10
        · rw [if_pos (by rw [hb]; rfl), if_pos hb, ih _ _ _ (by omega), ea, put, List.append_assoc]; rfl
        · rw [if_neg (by simpa using fun q => hb ((u64_eq _ 10).1 q)), if_neg hb, ih _ _ _ (by omega), put, u8, List.append_assoc, show a.toNat = (a.toNat - 1) + 1 by omega]; rfl
      · rw [if_neg (fun q => hi ((lt_len x i hx).1 q)), List.drop_eq_nil_of_le (by omega), nil, List.append_nil]
def step (a : Nat) (d : UInt8) : Nat := a * 10 + (d.toNat - 48)
theorem step_le (l : List UInt8) : ∀ a, a ≤ l.foldl step a := by
  induction l with
  | nil => intro a; exact Nat.le_refl a
  | cons d l ih => intro a; exact Nat.le_trans (by unfold step; omega) (ih (step a d))
theorem nr_eq (w s x : List UInt8) (hd : ∀ d ∈ w, 48 ≤ d.toNat) (hx : x = w ++ 0 :: s) (hl : x.length < 2 ^ 64) (n : Nat) : ∀ i a : UInt64, i.toNat ≤ w.length → w.length ≤ i.toNat + n →
    (w.drop i.toNat).foldl step a.toNat < 2 ^ 64 → (nr n x i a).toNat = (w.drop i.toNat).foldl step a.toNat := by
  have h0 : 0 ∉ w := fun h => by have := hd 0 h; simp at this
  have hw : w.length < x.length := by rw [hx]; simp
  induction n with
  | zero => intro i a h1 h2 _; rw [nr, List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro i a h1 h2 h3
    rw [nr]
    by_cases h : i.toNat = w.length
    · rw [if_pos (by simpa using (word_end w s x h0 hx hl i h1).2 h), List.drop_eq_nil_of_le (by omega)]; rfl
    · rw [if_neg (by simpa using fun q => h ((word_end w s x h0 hx hl i h1).1 q))]
      have hi : i.toNat < w.length := by omega
      have e := suc x i (by omega) hl
      have hwi : w.drop i.toNat = w[i.toNat] :: w.drop (i + 1).toNat := by rw [e]; exact List.drop_eq_getElem_cons hi
      have hg : x[i.toNat]'(by omega) = w[i.toNat] := by subst hx; exact List.getElem_append_left hi
      have h48 := hd _ (List.getElem_mem hi)
      rw [hwi, List.foldl_cons] at h3 ⊢
      have hs := Nat.lt_of_le_of_lt (step_le _ _) h3
      have ev : (a * 10 + (rd x i - 48)).toNat = step a.toNat w[i.toNat] := by
        have q : (rd x i - 48).toNat = w[i.toNat].toNat - 48 := by
          rw [rd_at x i (by omega), hg, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simpa using h48))]; simp
        unfold step at hs ⊢
        rw [UInt64.toNat_add, UInt64.toNat_mul, q]; simp only [UInt64.reduceToNat]; omega
      rw [ih _ _ (by omega) (by omega) (by rw [ev]; exact h3), ev]
/-- `headn N` gives the first N lines. (The input block is the digits `w` of N, a 0 byte and then the text.) -/
theorem headn_lines (w s : List UInt8) (hd : ∀ d ∈ w, 48 ≤ d.toNat ∧ d.toNat ≤ 57) (hv : w.foldl step 0 < 2 ^ 64) (hl : (w ++ 0 :: s).length < 2 ^ 64) :
    m (w ++ 0 :: s) = firstLines (w.foldl step 0) s := by
  have h0 : 0 ∉ w := fun h => by have := (hd 0 h).1; simp at this
  have hw : (wd (len' (w ++ 0 :: s)) (w ++ 0 :: s) 0).toNat = w.length := wd_eq w s _ h0 rfl hl _ 0 (by simp) (by simp [len'])
  have h1 : (wd (len' (w ++ 0 :: s)) (w ++ 0 :: s) 0 + 1).toNat = w.length + 1 := by rw [UInt64.toNat_add, hw]; simp only [UInt64.reduceToNat]; simp at hl; omega
  have h2 := nr_eq w s _ (fun d h => (hd d h).1) rfl hl (len' (w ++ 0 :: s)) 0 0 (by simp) (by simp [len']) (by simpa using hv)
  rw [m, go_eq _ _ hl _ _ _ (by simp [len']), h1, h2, show (w ++ 0 :: s).drop (w.length + 1) = s by simp [← List.drop_drop]]; rfl
