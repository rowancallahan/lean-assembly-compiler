-- uses: Args
/-- a path without the slashes at its end (47 is `/`) -/
def noSlashes (p : List UInt8) : List UInt8 := (p.reverse.dropWhile (· == 47)).reverse
/-- what stands behind the last slash, and what stands before that -/
def lastPart (p : List UInt8) : List UInt8 := (p.reverse.takeWhile (· != 47)).reverse
def dirPart (p : List UInt8) : List UInt8 := (p.reverse.dropWhile (· != 47)).reverse
theorem noSlash_eq (r : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e r.reverse → r.length ≤ n → Seg x i (noSlash n x i e) (r.dropWhile (· == 47)).reverse := by
  induction r with
  | nil => intro n x i e h _; cases n with
    | zero => exact h
    | succ n => rw [noSlash, if_neg (by simp [Seg.nil h])]; exact h
  | cons b r ih =>
    intro n x i e h hn
    rw [List.reverse_cons] at h
    obtain ⟨h1, h2, h3⟩ := h.snoc
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [noSlash]
      by_cases hb : b = 47
      · rw [if_pos (by simp [h1, h2, hb]), List.dropWhile_cons_of_pos (by simp [hb])]; exact ih n x i _ h3 (by simpa using hn)
      · rw [if_neg (by simp [h2, eqn, hb]), List.dropWhile_cons_of_neg (by simp [hb]), List.reverse_cons]; exact h
theorem lastName_eq (r : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e r.reverse → r.length ≤ n →
    Seg x i (lastName n x i e) (r.dropWhile (· != 47)).reverse ∧ Seg x (lastName n x i e) e (r.takeWhile (· != 47)).reverse := by
  induction r with
  | nil => intro n x i e h _; have := h.le; cases n with
    | zero => exact ⟨h, Seg.none h.1 (by simp [lastName]; omega)⟩
    | succ n => rw [lastName, if_neg (by simp [Seg.nil h])]; exact ⟨h, Seg.none h.1 (by omega)⟩
  | cons b r ih =>
    intro n x i e h hn
    rw [List.reverse_cons] at h
    obtain ⟨h1, h2, h3⟩ := h.snoc
    have := h.le
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [lastName]
      by_cases hb : b = 47
      · rw [if_neg (by simp [h2, hb]), List.dropWhile_cons_of_neg (by simp [hb]), List.takeWhile_cons_of_neg (by simp [hb]), List.reverse_cons]; exact ⟨h, Seg.none h.1 (by omega)⟩
      · rw [if_pos (by simp [h1, h2, eqn, hb]), List.dropWhile_cons_of_pos (by simp [hb]), List.takeWhile_cons_of_pos (by simp [hb]), List.reverse_cons]
        obtain ⟨g1, g2⟩ := ih n x i _ h3 (by simpa using hn)
        obtain ⟨k, k1, k2⟩ := h.append
        cases (h3.end_unique k1)
        exact ⟨g1, g2.join k2⟩
theorem noSlash_seg {x i e a} (h : Seg x i e a) : Seg x i (noSlash (len' x) x i e) (noSlashes a) :=
  noSlash_eq a.reverse _ x i e (by simpa using h) (by simpa using h.fuel)
theorem lastName_seg {x i e a} (h : Seg x i e a) : Seg x i (lastName (len' x) x i e) (dirPart a) ∧ Seg x (lastName (len' x) x i e) e (lastPart a) :=
  lastName_eq a.reverse _ x i e (by simpa using h) (by simpa using h.fuel)
