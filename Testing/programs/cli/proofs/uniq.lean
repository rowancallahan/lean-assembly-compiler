-- uses: Copy
/-- a list without the elements that equal the one before them; `p` is the one before the first -/
def dedup (p : Option (List UInt8)) : List (List UInt8) → List (List UInt8)
  | [] => []
  | l :: t => if p = some l then dedup p t else l :: dedup (some l) t
/-- the bytes a .. b - 1 -/
def piece (x : List UInt8) (a b : UInt64) : List UInt8 := (x.drop a.toNat).take (b.toNat - a.toNat)
theorem piece_nil (x : List UInt8) (a b : UInt64) (h : b.toNat ≤ a.toNat) : piece x a b = [] := by unfold piece; rw [show b.toNat - a.toNat = 0 by omega]; rfl
theorem piece_cons (x : List UInt8) (hx : x.length < 2 ^ 64) (a b : UInt64) (h : a.toNat < b.toNat) (hb : b.toNat ≤ x.length) : piece x a b = x[a.toNat] :: piece x (a + 1) b := by
  unfold piece; rw [drop_at x a (by omega) hx, suc x a (by omega) hx, show b.toNat - a.toNat = (b.toNat - (a.toNat + 1)) + 1 by omega, List.take_succ_cons]
theorem piece_snoc (x : List UInt8) (hx : x.length < 2 ^ 64) (a i : UInt64) (h : a.toNat ≤ i.toNat) (hi : i.toNat < x.length) : piece x a (i + 1) = piece x a i ++ [x[i.toNat]] := by
  unfold piece; rw [suc x i hi hx, show i.toNat + 1 - a.toNat = (i.toNat - a.toNat) + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega)]
  simp [show a.toNat + (i.toNat - a.toNat) = i.toNat by omega]
theorem eq_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ i e j d : UInt64, e.toNat ≤ x.length → d.toNat ≤ x.length → e.toNat - i.toNat < n →
    (eq n x i e j d == 1) = decide (piece x i e = piece x j d) := by
  induction n with
  | zero => intro i e j d _ _ h; omega
  | succ n ih =>
    intro i e j d he hd h
    rw [eq]
    by_cases hi : i.toNat < e.toNat
    · rw [if_pos (UInt64.lt_iff_toNat_lt.2 hi), piece_cons x hx i e hi he]
      have q := suc x i (by omega) hx
      by_cases hj : j.toNat < d.toNat
      · rw [if_pos (UInt64.lt_iff_toNat_lt.2 hj), piece_cons x hx j d hj hd, rd_at x i (by omega), rd_at x j (by omega)]
        by_cases hb : x[i.toNat] = x[j.toNat]
        · rw [if_pos (by rw [hb]; simp), ih _ _ _ _ he hd (by omega), hb]; simp
        · rw [if_neg (by simpa using fun q => hb ((u64_eq _ _).1 q))]; simp [hb]
      · rw [if_neg (fun q => hj (UInt64.lt_iff_toNat_lt.1 q)), piece_nil x j d (by omega)]; simp
    · rw [if_neg (fun q => hi (UInt64.lt_iff_toNat_lt.1 q)), piece_nil x i e (by omega)]
      by_cases hj : j.toNat < d.toNat
      · rw [if_pos (UInt64.lt_iff_toNat_lt.2 hj), piece_cons x hx j d hj hd]; simp
      · rw [if_neg (fun q => hj (UInt64.lt_iff_toNat_lt.1 q)), piece_nil x j d (by omega)]; simp
/-- what p and q say about the line before -/
def Before (x : List UInt8) (p q : UInt64) (P : Option (List UInt8)) : Prop := (q < p ∧ P = none) ∨ (¬ q < p ∧ q.toNat < x.length ∧ P = some (piece x p q))
theorem same (x : List UInt8) (hx : x.length < 2 ^ 64) (p q s i : UInt64) (P : Option (List UInt8)) (hP : Before x p q P) (hi : i.toNat ≤ x.length) :
    ((if q < p then 0 else eq (len' x) x p q s i) == 1) = decide (P = some (piece x s i)) := by
  rcases hP with ⟨h, rfl⟩ | ⟨h, h2, rfl⟩
  · rw [if_pos h]; simp
  · rw [if_neg h, eq_eq _ x hx p q s i (by omega) hi (by simp [len']; omega)]; simp
def out (l : List (List UInt8)) : List UInt8 := l.flatMap (· ++ [10])
theorem go_eq (n : Nat) (x : List UInt8) (hx : x.length < 2 ^ 64) : ∀ (p q s i : UInt64) (o : List UInt8) (P : Option (List UInt8)), Before x p q P → s.toNat ≤ i.toNat → i.toNat + n = x.length →
    go n x p q s i o = o ++ out (dedup P (linesOf (piece x s i) (x.drop i.toNat))) := by
  have cpy : ∀ (s i : UInt64) (o : List UInt8), i.toNat ≤ x.length → cp (len' x) x s i o = o ++ piece x s i := fun s i o h => cp_eq _ x hx s i o h (by simp [len']; omega)
  have last : ∀ (p q s i : UInt64) (o : List UInt8) (P : Option (List UInt8)), Before x p q P → s.toNat ≤ i.toNat → i.toNat = x.length →
      ls x p q s i o = o ++ out (dedup P (linesOf (piece x s i) [])) := by
    intro p q s i o P hP h1 h2
    rw [ls, linesOf]
    by_cases hs : s.toNat < i.toNat
    · have hne : piece x s i ≠ [] := by rw [piece_cons x hx s i hs (by omega)]; simp
      rw [if_pos (UInt64.lt_iff_toNat_lt.2 hs), if_neg hne, same x hx p q s i P hP (by omega), cpy s i o (by omega)]
      by_cases h : P = some (piece x s i) <;> simp [h, dedup, out, put]
    · rw [if_neg (fun q => hs (UInt64.lt_iff_toNat_lt.1 q)), piece_nil x s i (by omega)]; simp [dedup, out]
  induction n with
  | zero => intro p q s i o P hP h1 h2; rw [go, last p q s i o P hP h1 (by omega), List.drop_eq_nil_of_le (by omega)]
  | succ n ih =>
    intro p q s i o P hP h1 h2
    have hi : i.toNat < x.length := by omega
    have e := suc x i hi hx
    rw [go, if_pos ((lt_len x i hx).2 hi), rd_at x i hi, drop_at x i hi hx, linesOf]
    by_cases hb : x[i.toNat] = 10
    · have hB : Before x s i (some (piece x s i)) := .inr ⟨fun q => by have := UInt64.lt_iff_toNat_lt.1 q; omega, hi, rfl⟩
      have z : piece x (i + 1) (i + 1) = [] := piece_nil _ _ _ (Nat.le_refl _)
      rw [if_pos (by rw [hb]; rfl), if_pos hb, same x hx p q s i P hP (by omega), cpy s i o (by omega), ih _ _ _ _ _ _ hB (Nat.le_refl _) (by omega), ih _ _ _ _ _ _ hB (Nat.le_refl _) (by omega), z]
      by_cases h : P = some (piece x s i)
      · subst h; simp [dedup]
      · simp [dedup, h, out, put]
    · rw [if_neg (by simpa using fun q => hb ((u64_eq _ 10).1 q)), if_neg hb, ih _ _ _ _ _ _ hP (by omega) (by omega), piece_snoc x hx s i h1 hi]
/-- `uniq` prints the lines, without those that equal the line before. -/
theorem uniq_dedup (x : List UInt8) (hx : x.length < 2 ^ 64) : m x = (dedup none (linesOf [] x)).flatMap (· ++ [10]) := by
  rw [m, go_eq _ x hx 1 0 0 0 [] none (.inl ⟨by decide, rfl⟩) (Nat.le_refl _) (by simp [len'])]; simp [out, piece]
/-- After `dedup` no line equals the one before it. -/
theorem dedup_no_twins (l : List (List UInt8)) : ∀ p, (∀ a t, dedup p l = a :: t → p ≠ some a) ∧ ∀ u a b v, dedup p l = u ++ a :: b :: v → a ≠ b := by
  induction l with
  | nil => intro p; exact ⟨by simp [dedup], by simp [dedup]⟩
  | cons l t ih =>
    intro p
    rw [dedup]
    by_cases h : p = some l
    · rw [if_pos h]; exact ih p
    · rw [if_neg h]
      obtain ⟨h1, h3⟩ := ih (some l)
      refine ⟨fun a t e => by simp at e; rw [← e.1]; exact h, fun u a b v e => ?_⟩
      cases u with
      | nil => simp at e; intro q; exact h1 b v e.2 (by rw [e.1, q])
      | cons c u => simp at e; exact h3 u a b v e.2
