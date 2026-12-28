-- uses: Text NumOpt
/-- a character that can be seen, a space or a tab -/
def printable (b : UInt8) : Bool := b == 9 || 32 ≤ b && b < 127
/-- the pieces of a text between the other characters -/
def pieces (p : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [p]
  | b :: l => if printable b then pieces (p ++ [b]) l else p :: pieces [] l
/-- 110 is `n`, 97 `a` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [97] [110] [] args) with
  | none => (1, [])
  | some l => match numberTo (2 ^ 40) 4 (valueOf 110 l) with
    | none => (1, [])
    | some k => (0, ((pieces [] inp).filter fun p => k ≤ p.length).flatMap (· ++ [10]))
theorem printable_eq : ∀ b : UInt8, (b.toUInt64 == 9 || decide (32 ≤ b.toUInt64) && decide (b.toUInt64 < 127)) = printable b := allBytes (by decide)
/-- a text is printable to the end, or up to a character that is not -/
theorem cases_eq (l : List UInt8) : l.all printable ∨ ∃ a c b, l = a ++ c :: b ∧ a.all printable ∧ ¬ printable c := by
  induction l with
  | nil => exact .inl rfl
  | cons c l ih =>
    by_cases hc : printable c
    · rcases ih with h | ⟨a, d, b, h1, h2, h3⟩
      · exact .inl (by simp [hc] at h ⊢; exact h)
      · exact .inr ⟨c :: a, d, b, by simp [h1], by simp [hc] at h2 ⊢; exact h2, h3⟩
    · exact .inr ⟨[], c, l, rfl, rfl, hc⟩
theorem pieces_all (a : List UInt8) (h : a.all printable) : ∀ p, pieces p a = [p ++ a] := by
  induction a with
  | nil => intro p; simp [pieces]
  | cons b a ih => intro p; simp at h; rw [pieces, if_pos h.1, ih (by simpa using h.2)]; simp
theorem pieces_cut (a : List UInt8) (c : UInt8) (b : List UInt8) (h : a.all printable) (hc : ¬ printable c) : ∀ p, pieces p (a ++ c :: b) = (p ++ a) :: pieces [] b := by
  induction a with
  | nil => intro p; simp [pieces, hc]
  | cons d a ih => intro p; simp at h; rw [List.cons_append, pieces, if_pos h.1, ih (by simpa using h.2)]; simp
theorem textEnd_eq (a : List UInt8) (ha : a.all printable) : ∀ (n : Nat) (x : List UInt8) (i j e : UInt64), Seg x i j a → (j = e ∨ j < e ∧ ∃ c, rd x j = c.toUInt64 ∧ ¬ printable c) → a.length ≤ n → textEnd n x i e = j := by
  induction a with
  | nil =>
    intro n x i j e h h' _; cases h.nil_eq
    cases n with
    | zero => rfl
    | succ n =>
      rcases h' with rfl | ⟨h1, c, h2, h3⟩
      · simp [textEnd]
      · rw [textEnd, if_neg (by rw [h2, printable_eq]; simp [h3])]
  | cons b a ih =>
    intro n x i j e h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hie : i < e := by rcases h' with rfl | ⟨h4, _⟩ <;> simp only [lt64] at * <;> omega
      simp only [List.all_cons, Bool.and_eq_true] at ha
      rw [textEnd, if_pos (by rw [h2, printable_eq]; simp [hie, ha.1]), ih ha.2 n x _ j e h3 h' (by simpa using hn)]
theorem go_eq (k : UInt64) (hk : 0 < k.toNat) (N : Nat) : ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n →
    go n x k i e o = o ++ ((pieces [] l).filter fun p => k.toNat ≤ p.length).flatMap (· ++ [10]) := by
  have none : ∀ (n x i o), go n x k i i o = o := fun n x i o => by cases n <;> simp [go]
  induction N with
  | zero =>
    intro l hl n x i e o h _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases h.nil_eq; rw [none]; simp [pieces]; omega
  | succ N ih =>
    intro l hl n x i e o h hn
    by_cases h0 : l = []
    · subst h0; cases h.nil_eq; rw [none]; simp [pieces]; omega
    · cases n with
      | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h0
      | succ n =>
        rw [go, if_pos (h.pos h0)]
        have one : ∀ j a, Seg x i j a → (if j - i < k then o else put (copy (len' x) x i j o) 10) = o ++ ([a].filter fun p => k.toNat ≤ p.length).flatMap (· ++ [10]) := by
          intro j a ha
          have : j - i < k ↔ ¬ k.toNat ≤ a.length := by rw [lt64, ha.size]; omega
          rw [copy_all ha]; by_cases q : k.toNat ≤ a.length <;> simp [this, q, put]
        rcases cases_eq l with ha | ⟨a, c, b, rfl, ha, hc⟩
        · have hj := textEnd_eq l ha (len' x) x i e e h (.inl rfl) h.fuel
          simp only [hj, one e l h, pieces_all l ha, nextLine, show ¬ e < e by simp [lt64], if_false, none, List.nil_append]
        · obtain ⟨j, j1, j2⟩ := h.append
          obtain ⟨g1, g2, g3, _⟩ := j2.cons
          have hj := textEnd_eq a ha (len' x) x i j e j1 (.inr ⟨g1, c, g2, hc⟩) j1.fuel
          simp only [hj, one j a j1, pieces_cut a c b ha hc, nextLine, g1, if_true, List.nil_append]
          simp at hl hn
          rw [ih b (by omega) n x _ e _ g3 (by omega), filter_flat _ _ a (pieces [] b), ← List.append_assoc]
theorem strings_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := opt_eq (f := 0x61) (w := 0x6e) (F := [97]) (W := [110]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 110
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ⊢
    have hn := numOpt_eq 110 4 (by decide) op
    simp only [show UInt8.toUInt64 110 = 110 from rfl] at hn h1
    simp only [h1, bne_self_eq_false, Bool.false_or, only]
    rcases numberTo_eq (M := 1099511627776) (by decide) hn with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
    · rw [a4, show numberTo (2 ^ 40) 4 (valueOf 110 l) = _ from a1, if_neg (by simp), go_eq _ a2 _ inp (Nat.le_refl _) _ x _ _ _ hi hi.fuel]; rfl
    · rw [a2, show numberTo (2 ^ 40) 4 (valueOf 110 l) = _ from a1]; rfl
  · rw [show UInt8.toUInt64 110 = 110 from rfl] at h1
    rw [if_pos (by simp only [h1, Bool.true_or]), h2]; rfl
