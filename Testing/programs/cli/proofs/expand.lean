-- uses: Text NumOpt Print Tabs
/-- `c` is the column, `s` the tab stops. 9 is a tab, 10 a newline, 8 a backspace -/
def expanded (s : List Nat) (c : Nat) : List UInt8 → List UInt8
  | [] => []
  | b :: l =>
    if b = 9 then match stopOf s c with
      | some d => List.replicate (d - c) 32 ++ expanded s d l
      | none => 32 :: expanded s (c + 1) l
    else b :: expanded s (if b = 10 then 0 else if b = 8 then c - 1 else c + 1) l
/-- 116 is `t`; without it there is a stop every 8 columns -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [] [116] [] args) with
  | none => (1, [])
  | some l => match (match valueOf 116 l with | none => some [8] | some a => tabsOf a) with
    | none => (1, [])
    | some s => (0, expanded s 0 inp)
theorem go_eq (x : List UInt8) (t p : UInt64) (s : List Nat) (h : Stops x t p s) (l : List UInt8) : ∀ (n : Nat) (i e c : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → c.toNat + l.length * 65536 < 2 ^ 50 →
    go n x t p i e c o = o ++ expanded s c.toNat l := by
  induction l with
  | nil => intro n i e c o h _ _; cases n <;> simp [go, h.nil, expanded]
  | cons b l ih =>
    intro n i e c o h' hn hc
    obtain ⟨g1, g2, g3, _⟩ := h'.cons
    simp only [List.length_cons] at hc hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [go, if_pos g1, expanded]; simp only [g2]
      by_cases b9 : b = 9
      · obtain ⟨s1, s2⟩ := stopAfter_eq h c (by omega)
        rw [if_pos (by simp [b9]), if_pos b9]
        cases q : stopOf s c.toNat with
        | none =>
          have z : stopAfter x t p c = 0 := UInt64.toNat_inj.1 (by rw [s1, q]; rfl)
          have e1 := num_succ c (by omega)
          rw [if_pos (by simp [z]), ih n _ e _ _ g3 (by omega) (by rw [e1]; omega), e1]; simp [put]
        | some d =>
          obtain ⟨d1, d2⟩ := s2 d q
          rw [q] at s1; simp only [Option.getD_some] at s1
          have nz : ¬ stopAfter x t p c = 0 := fun z => by rw [z] at s1; simp at s1; omega
          have sub : (stopAfter x t p c - c).toNat = d - c.toNat := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), s1]
          rw [if_neg (by simpa using nz), ih n _ e _ _ g3 (by omega) (by rw [s1]; omega), fill_eq _ x 32 _ _ (by rw [sub]; omega), sub, s1]; simp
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
        rw [if_neg (by simp [eqn, b9]), if_neg b9, ih n _ e _ _ g3 (by omega) (by rw [hv]; split <;> (try split) <;> omega), hv]; simp [put]
theorem expand_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := opt_eq (f := 0) (w := 0x74) (F := []) (W := [116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) 116
  have hi := stdin_at hf h
  have hb := (block_at h).1
  have hx := h.size
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ⊢
    simp only [show UInt8.toUInt64 116 = 116 from rfl] at h1
    have run : ∀ (v : UInt64) (s : List Nat), Stops x (single x v) v s → go (len' x) x (single x v) v (argsEnd x) (len x) 0 (put [] 0) = 0 :: expanded s 0 inp := by
      intro v s st
      rw [go_eq x _ _ s st inp _ _ _ 0 _ hi hi.fuel (by have := hi.le; simp; omega)]; rfl
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, if_false, only]
    cases hv : valueOf 116 l with
    | none =>
      have z : (optOf x 0 0x74 116).val = 0 := by simpa using (op.given.2 hv)
      simp only [z, beq_self_eq_true, if_true]
      rw [if_neg (by decide)]
      exact run 0 [8] (stops_none x)
    | some a =>
      obtain ⟨z1, z2, j, z3, z4⟩ := op.value hv (by decide)
      simp only [show UInt8.toUInt64 116 = 116 from rfl] at z1 z3
      generalize (optOf x 0 0x74 116).val = v at *
      have v0 : 0 < v.toNat := by rcases Nat.eq_zero_or_pos v.toNat with q | q
                                  · exact absurd (UInt64.toNat_inj.1 q) z1
                                  · exact q
      have g := stops_given ⟨z3, z4, z2⟩ v0 hx
      simp only [if_neg (show ¬ (v == 0) = true by simpa using z1)]
      cases ht : tabsOf a with
      | none => rw [ht] at g; simp only [g, beq_self_eq_true, if_true]; rfl
      | some s =>
        rw [ht] at g
        obtain ⟨g1, g2⟩ := g
        rw [if_neg (by simpa using g1)]
        have := run v s g2
        rw [single, if_neg (by simpa using z1)] at this
        exact this
  · rw [show UInt8.toUInt64 116 = 116 from rfl] at h1
    rw [if_pos h1, h2]; rfl
