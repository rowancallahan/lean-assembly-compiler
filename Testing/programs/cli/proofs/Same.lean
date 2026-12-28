-- uses: Seg
theorem same_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e j d : UInt64) (b : List UInt8), Seg x i e a → Seg x j d b → a.length ≤ n → same n x i e j d = if a = b then 1 else 0 := by
  induction a with
  | nil =>
    intro n x i e j d b h h' _
    cases b with
    | nil => cases n <;> simp [same, h.nil, h'.nil]
    | cons c b => cases n <;> simp [same, h.nil, h'.cons.1]
  | cons c a ih =>
    intro n x i e j d b h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      cases b with
      | nil => simp [same, h1, h'.nil]
      | cons c' b =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        rw [same, if_pos (by simp [h1, g1]), h2, g2, ih n x _ e _ d b h3 g3 (by simpa using hn)]
        by_cases hc : c = c' <;> simp [hc, u8c]
theorem same_seg {x i e j d a b} (h : Seg x i e a) (h' : Seg x j d b) : same (len' x) x i e j d = if a = b then 1 else 0 := same_eq a _ x i e j d b h h' h.fuel
