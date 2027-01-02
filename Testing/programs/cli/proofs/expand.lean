-- uses: Text NumOpt Print
/-- `c` is the column. 9 is a tab, 10 a newline, 8 a backspace -/
def expanded (t : Nat) (c : Nat) : List UInt8 → List UInt8
  | [] => []
  | b :: l =>
    if b = 9 then List.replicate (t - c % t) 32 ++ expanded t (c + (t - c % t)) l
    else b :: expanded t (if b = 10 then 0 else if b = 8 then c - 1 else c + 1) l
/-- 116 is `t`; N is 1 to 4096 -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [] [116] [] args) with
  | none => (1, [])
  | some l => match numberTo 4096 8 (valueOf 116 l) with
    | none => (1, [])
    | some t => (0, expanded t 0 inp)
theorem go_eq (t : UInt64) (h0 : 0 < t.toNat) (h1 : t.toNat ≤ 4096) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e c : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → c.toNat + l.length * 4096 < 2 ^ 50 →
    go n x t i e c o = o ++ expanded t.toNat c.toNat l := by
  induction l with
  | nil => intro n x i e c o h _ _; cases n <;> simp [go, h.nil, expanded]
  | cons b l ih =>
    intro n x i e c o h hn hc
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.length_cons] at hc hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [go, if_pos g1, expanded]; simp only [g2]
      by_cases b9 : b = 9
      · have hm : (c % t).toNat = c.toNat % t.toNat := UInt64.toNat_mod _ _
        have hlt := Nat.mod_lt c.toNat h0
        have hs : (t - c % t).toNat = t.toNat - c.toNat % t.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hm]
        have ha : (c + (t - c % t)).toNat = c.toNat + (t.toNat - c.toNat % t.toNat) := by rw [UInt64.toNat_add, hs]; omega
        rw [if_pos (by simp [b9]), if_pos b9, ih n x _ e _ _ g3 (by omega) (by rw [ha]; omega), fill_eq _ x 32 _ _ (by rw [hs]; omega), hs, ha]; simp
      · have hv : (if b.toUInt64 == 10 then 0 else if b.toUInt64 == 8 then (if c == 0 then 0 else c - 1) else c + 1).toNat = if b = 10 then 0 else if b = 8 then c.toNat - 1 else c.toNat + 1 := by
          have hp := num_succ c (by omega)
          have hq : (if c == 0 then 0 else c - 1).toNat = c.toNat - 1 := by
            by_cases q : c = 0
            · simp [q]
            · rw [if_neg (by simpa using q), (pred_nat c q).1]
          by_cases b10 : b = 10
          · simp [b10]
          · by_cases b8 : b = 8
            · simp only [b8, show (UInt8.toUInt64 8 == 10) = false from rfl, show (UInt8.toUInt64 8 == 8) = true from rfl, if_true, Bool.false_eq_true, if_false, hq]; simp
            · simp [eqn, b10, b8, hp]
        rw [if_neg (by simp [eqn, b9]), if_neg b9, ih n x _ e _ _ g3 (by omega) (by rw [hv]; split <;> (try split) <;> omega), hv]; simp [put]
theorem expand_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := opt_eq (f := 0) (w := 0x74) (F := []) (W := [116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 116
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ⊢
    have hn := numOpt_eq 116 8 (by simp) op
    simp only [show UInt8.toUInt64 116 = 116 from rfl] at hn h1
    simp only [h1, bne_self_eq_false, Bool.false_or, only]
    rcases numberTo_eq (M := 4096) (by decide) hn with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
    · rw [a4, show numberTo 4096 8 (valueOf 116 l) = _ from a1, if_neg (by simp), go_eq _ a2 a3 inp _ x _ _ 0 _ hi hi.fuel (by have := hi.le; simp; omega)]; rfl
    · rw [a2, show numberTo 4096 8 (valueOf 116 l) = _ from a1]; rfl
  · rw [show UInt8.toUInt64 116 = 116 from rfl] at h1
    rw [if_pos (by simp only [h1, Bool.true_or]), h2]; rfl
