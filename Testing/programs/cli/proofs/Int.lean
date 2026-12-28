-- uses: Num
/-- a whole number, maybe with a sign (45 is `-`, 43 `+`), less than 2^40 away from 0 -/
def integer (a : List UInt8) : Option Int :=
  match number (if a.head? = some 45 ∨ a.head? = some 43 then a.drop 1 else a) with
  | some n => if n < 2 ^ 40 then some (if a.head? = some 45 then -(n : Int) else n) else none
  | none => none
/-- `int` gives 2^41 + the number, or 0 -/
theorem int_eq {x i j a} (ha : 0 ∉ a) (h : Seg x i j a) (h0 : rd x j = 0) :
    match integer a with
    | some k => ((int x i).toNat : Int) = 2199023255552 + k ∧ -1099511627776 < k ∧ k < 1099511627776
    | none => int x i = 0 := by
  have key : ∀ (b : List UInt8) (p : UInt64) (m : Bool), 0 ∉ b → Seg x p j b → (rd x i == 45) = m → num x (if rd x i == 45 || rd x i == 43 then i + 1 else i) = num x p →
      match (match number b with | some n => if n < 2 ^ 40 then some (if m then -(n : Int) else n) else none | none => none) with
      | some k => ((int x i).toNat : Int) = 2199023255552 + k ∧ -1099511627776 < k ∧ k < 1099511627776
      | none => int x i = 0 := by
    intro b p m hb hp hm hn
    have hq := num_eq hb hp h0
    have hi : int x i = if 1099511627776 ≤ num x p then 0 else if m then 2199023255552 - num x p else 2199023255552 + num x p := by simp only [int]; rw [hn, hm]
    rw [hi]
    cases hv : number b with
    | none => rw [hv] at hq; simp at hq; simp only []; rw [if_pos (by rw [UInt64.le_iff_toNat_le, hq]; decide)]
    | some n =>
      rw [hv] at hq; simp at hq; simp only []
      by_cases hl : n < 2 ^ 40
      · rw [if_pos hl, if_neg (show ¬ 1099511627776 ≤ num x p by rw [UInt64.le_iff_toNat_le, hq]; simp; omega)]
        cases m
        · simp only [Bool.false_eq_true, if_false, UInt64.toNat_add, hq]; simp; omega
        · simp only [if_true]; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hq]; simp; omega)), hq]; simp; omega
      · rw [if_neg hl, if_pos (show 1099511627776 ≤ num x p by rw [UInt64.le_iff_toNat_le, hq]; simp; omega)]
  cases a with
  | nil => exact key [] i false (by simp) h (by rw [h.nil_eq, h0]; rfl) (by rw [h.nil_eq, h0]; rfl)
  | cons b a =>
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    have ha' : 0 ∉ a := by simp at ha; exact ha.2
    by_cases b1 : b = 45
    · subst b1; exact key a (i + 1) true ha' g3 (by rw [g2]; rfl) (by rw [g2]; rfl)
    · by_cases b2 : b = 43
      · subst b2; exact key a (i + 1) false ha' g3 (by rw [g2]; rfl) (by rw [g2]; rfl)
      · have := key (b :: a) i false ha h (by rw [g2]; simp [eqn, b1]) (by rw [g2]; simp [eqn, b1, b2])
        simp only [integer, List.head?_cons, Option.some.injEq, b1, b2, or_self, if_false, Bool.false_eq_true] at this ⊢; exact this
