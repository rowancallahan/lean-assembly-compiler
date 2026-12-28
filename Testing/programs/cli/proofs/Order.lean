-- uses: Seg
/-- `a < b` on lists is the order of the dictionary, byte by byte -/
theorem order_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e j d : UInt64) (b : List UInt8), Seg x i e a → Seg x j d b → a.length ≤ n → order n x i e j d = if a = b then 1 else if a < b then 0 else 2 := by
  induction a with
  | nil =>
    intro n x i e j d b h h' _
    cases b with
    | nil => cases n <;> simp [order, h.nil, h'.nil]
    | cons c b => cases n <;> simp [order, h.nil, h'.cons.1]
  | cons c a ih =>
    intro n x i e j d b h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      cases b with
      | nil => simp [order, h1, h'.nil]
      | cons c' b =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        rw [order, if_pos (by simp [h1, g1]), h2, g2, ih n x _ e _ d b h3 g3 (by simpa using hn)]
        simp only [lt8, List.cons_lt_cons_iff, List.cons.injEq]
        by_cases q1 : c < c'
        · have : c ≠ c' := fun q => by subst q; exact absurd q1 (UInt8.lt_irrefl c)
          simp [q1, this]
        · by_cases q2 : c' < c
          · have : c ≠ c' := fun q => by subst q; exact absurd q2 (UInt8.lt_irrefl c)
            simp [q1, q2, this]
          · have : c = c' := UInt8.le_antisymm (UInt8.not_lt.1 q2) (UInt8.not_lt.1 q1)
            simp [this, UInt8.lt_irrefl]
theorem order_seg {x i e j d a b} (h : Seg x i e a) (h' : Seg x j d b) : order (len' x) x i e j d = if a = b then 1 else if a < b then 0 else 2 := order_eq a _ x i e j d b h h' h.fuel
