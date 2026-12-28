-- uses: Text NumOpt Print
def isBlank (b : UInt8) : Bool := b == 32 || b == 9
/-- the column after some blanks, from column `c` on -/
def after (t c : Nat) (r : List UInt8) : Nat := r.foldl (fun c b => if b = 9 then c + (t - c % t) else c + 1) c
/-- the blanks `r` from column `c` to `d` as tabs and then spaces; as they are, if no tab stop is between, or for one single space inside a line -/
def squeezed (t c d : Nat) (start : Bool) (r : List UInt8) : List UInt8 :=
  if c / t = d / t ∨ start = false ∧ r = [32] then r else List.replicate (d / t - c / t) 9 ++ List.replicate (d % t) 32
/-- where blanks are changed: nowhere, inside a line, at its start -/
inductive Place | no | inside | start
deriving DecidableEq
/-- `a`: anywhere, not only at the start of a line. 10 is a newline, 8 a backspace -/
def unexpanded (a : Bool) (t : Nat) (c : Nat) (p : Place) : List UInt8 → List UInt8
  | [] => []
  | b :: l =>
    if p ≠ .no ∧ isBlank b then
      let r := b :: l.takeWhile isBlank
      squeezed t c (after t c r) (p = .start) r ++ unexpanded a t (after t c r) (if a then .inside else .no) (l.dropWhile isBlank)
    else b :: unexpanded a t (if b = 10 then 0 else if b = 8 then c - 1 else c + 1) (if b = 10 then .start else if a then .inside else .no) l
termination_by l => l.length
decreasing_by
  · simp; exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le
  · simp
/-- 116 is `t`, 97 `a`; -t means -a too -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [97] [116] [] args) with
  | none => (1, [])
  | some l => match numberTo 4096 8 (valueOf 116 l) with
    | none => (1, [])
    | some t => (0, unexpanded (has 116 l || has 97 l) t 0 .start inp)
theorem blank_eq : ∀ b : UInt8, (b.toUInt64 == 32 || b.toUInt64 == 9) = isBlank b := allBytes (by decide)
def code : Place → UInt64 | .no => 0 | .inside => 1 | .start => 2
theorem blankEnd_eq (a : List UInt8) (ha : a.all isBlank) : ∀ (n : Nat) (x : List UInt8) (i j e : UInt64), Seg x i j a → (j = e ∨ j < e ∧ ∃ c, rd x j = c.toUInt64 ∧ ¬ isBlank c) → a.length ≤ n → blankEnd n x i e = j := by
  induction a with
  | nil =>
    intro n x i j e h h' _; cases h.nil_eq
    cases n with
    | zero => rfl
    | succ n =>
      rcases h' with rfl | ⟨h1, c, h2, h3⟩
      · simp [blankEnd]
      · rw [blankEnd, if_neg (by rw [h2, blank_eq]; simp [h3])]
  | cons b a ih =>
    intro n x i j e h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hie : i < e := by rcases h' with rfl | ⟨h4, _⟩ <;> simp only [lt64] at * <;> omega
      simp only [List.all_cons, Bool.and_eq_true] at ha
      rw [blankEnd, if_pos (by rw [h2, blank_eq]; simp [hie, ha.1]), ih ha.2 n x _ j e h3 h' (by simpa using hn)]
theorem blankCol_eq (t : UInt64) (h0 : 0 < t.toNat) (h1 : t.toNat ≤ 4096) (r : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j c : UInt64), Seg x i j r → r.length ≤ n → c.toNat + r.length * 4096 < 2 ^ 50 →
    (blankCol n x t i j c).toNat = after t.toNat c.toNat r ∧ after t.toNat c.toNat r ≤ c.toNat + r.length * 4096 := by
  induction r with
  | nil => intro n x i j c h _ _; cases n <;> simp [blankCol, h.nil, after]
  | cons b r ih =>
    intro n x i j c h hn hc
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.length_cons] at hc hn
    cases n with
    | zero => omega
    | succ n =>
      have hm : (c % t).toNat = c.toNat % t.toNat := UInt64.toNat_mod _ _
      have hlt := Nat.mod_lt c.toNat h0
      have hs : (t - c % t).toNat = t.toNat - c.toNat % t.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hm]
      have ha : (c + (t - c % t)).toNat = c.toNat + (t.toNat - c.toNat % t.toNat) := by rw [UInt64.toNat_add, hs]; omega
      have hv : (if b.toUInt64 == 9 then c + (t - c % t) else c + 1).toNat = if b = 9 then c.toNat + (t.toNat - c.toNat % t.toNat) else c.toNat + 1 := by
        by_cases q : b = 9
        · simp [q, ha]
        · rw [if_neg (by simp [eqn, q]), if_neg q, num_succ c (by omega)]
      obtain ⟨k1, k2⟩ := ih n x (i + 1) j _ g3 (by omega) (by rw [hv]; split <;> omega)
      rw [hv] at k1 k2
      rw [blankCol, if_pos g1, g2, k1]
      refine ⟨rfl, Nat.le_trans k2 ?_⟩
      simp only [List.length_cons]; split <;> omega
theorem blanks_eq (t : UInt64) (h0 : 0 < t.toNat) (h1 : t.toNat ≤ 4096) (p : Place) {x i j r} (c d : UInt64) (o : List UInt8) (h : Seg x i j r) (hr : r ≠ []) (hd : d.toNat ≤ c.toNat + r.length * 4096) (hf : d.toNat / t.toNat - c.toNat / t.toNat ≤ len' x) (hcd : c.toNat ≤ d.toNat) :
    blanks x t (code p) i j c d o = o ++ squeezed t.toNat c.toNat d.toNat (p = .start) r := by
  have e1 : (c / t = d / t) ↔ c.toNat / t.toNat = d.toNat / t.toNat := by rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_div]
  have e2 : (code p != 2) = !decide (p = .start) := by cases p <;> rfl
  have e3 : ((j == i + 1) && (rd x i == 32)) = decide (r = [32]) := by
    match r, hr with
    | b :: r, _ =>
      obtain ⟨g1, g2, g3, g4⟩ := h.cons
      have := g3.empty_iff'
      rw [Bool.eq_iff_iff]; simp [this, g2, eqn, and_comm]
  have e4 : (d / t - c / t).toNat = d.toNat / t.toNat - c.toNat / t.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [UInt64.toNat_div, UInt64.toNat_div]; exact Nat.div_le_div_right hcd)), UInt64.toNat_div, UInt64.toNat_div]
  have e5 : (d % t).toNat = d.toNat % t.toNat := UInt64.toNat_mod _ _
  have hlt := Nat.mod_lt d.toNat h0
  rw [blanks, e2, Bool.and_assoc, e3, copy_all h, fill_eq _ x 9 _ _ (by rw [e4]; exact hf), fill_eq _ x 32 _ _ (by rw [e5]; omega), e4, e5, squeezed]
  by_cases q1 : c.toNat / t.toNat = d.toNat / t.toNat
  · simp [e1, q1]
  · simp [e1, q1]; split <;> simp
theorem after_div (t : Nat) (h0 : 0 < t) (r : List UInt8) : ∀ c, after t c r / t ≤ c / t + r.length ∧ c ≤ after t c r := by
  induction r with
  | nil => intro c; simp [after]
  | cons b r ih =>
    intro c
    have hm := Nat.div_add_mod c t
    have hlt := Nat.mod_lt c h0
    have key : ∀ d, d ≤ c + (t - c % t) → d / t ≤ c / t + 1 := by
      intro d hd
      have : c + (t - c % t) = (c / t + 1) * t := by rw [Nat.add_mul, Nat.mul_comm (c / t) t]; omega
      rw [this] at hd; exact Nat.le_trans (Nat.div_le_div_right hd) (Nat.le_of_eq (Nat.mul_div_cancel _ h0))
    have : after t c (b :: r) = after t (if b = 9 then c + (t - c % t) else c + 1) r := rfl
    rw [this]
    obtain ⟨k1, k2⟩ := ih (if b = 9 then c + (t - c % t) else c + 1)
    have k3 := key (if b = 9 then c + (t - c % t) else c + 1) (by split <;> omega)
    simp only [List.length_cons]; exact ⟨by omega, Nat.le_trans (by split <;> omega) k2⟩
theorem go_eq (a : Bool) (t : UInt64) (h0 : 0 < t.toNat) (h1 : t.toNat ≤ 4096) (N : Nat) : ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (x : List UInt8) (i e c : UInt64) (p : Place) (o : List UInt8), Seg x i e l → l.length ≤ n → c.toNat + l.length * 4096 < 2 ^ 50 →
    go n x t (if a then 1 else 0) i e c (code p) o = o ++ unexpanded a t.toNat c.toNat p l := by
  have hcode : (if a then 1 else 0 : UInt64) = code (if a then .inside else .no) := by cases a <;> rfl
  induction N with
  | zero =>
    intro l hl n x i e c p o h _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases n <;> simp [go, h.nil, unexpanded]
  | succ N ih =>
    intro l hl n x i e c p o h hn hc
    match l with
    | [] => cases n <;> simp [go, h.nil, unexpanded]
    | b :: l =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      simp only [List.length_cons] at hc hn hl
      cases n with
      | zero => omega
      | succ n =>
        have hp : (code p != 0) = decide (p ≠ .no) := by cases p <;> rfl
        rw [go, if_pos g1, unexpanded]; simp only [g2, blank_eq, hp]
        by_cases q : p ≠ .no ∧ isBlank b
        · rw [if_pos (by simpa using q), if_pos q]
          have hs : b :: l = (b :: l.takeWhile isBlank) ++ l.dropWhile isBlank := by rw [List.cons_append, List.takeWhile_append_dropWhile]
          have hls := congrArg List.length hs; simp only [List.length_cons, List.length_append] at hls
          obtain ⟨j, j1, j2⟩ := (h.of_eq hs).append
          have hj : blankEnd (len' x) x i e = j := by
            refine blankEnd_eq _ (by simp [q.2]) _ x i j e j1 ?_ j1.fuel
            cases hd : l.dropWhile isBlank with
            | nil => rw [hd] at j2; exact .inl j2.nil_eq
            | cons c' l' =>
              rw [hd] at j2; obtain ⟨k1, k2, _⟩ := j2.cons
              refine .inr ⟨k1, c', k2, ?_⟩
              have := List.head?_dropWhile_not isBlank l; rw [hd] at this; simpa using this
          have hb := blankCol_eq t h0 h1 _ (len' x) x i j c j1 j1.fuel (by simp only [List.length_cons]; omega)
          have hdv := after_div t.toNat h0 (b :: l.takeWhile isBlank) c.toNat
          have hf := j1.fuel
          rw [hj]
          simp only [hcode] at ih ⊢
          rw [ih _ (by omega) n x j e _ _ _ j2 (by omega) (by rw [hb.1]; have := hb.2; simp only [List.length_cons] at this; omega),
            blanks_eq t h0 h1 p c _ o j1 (by simp) (by rw [hb.1]; exact hb.2) (by rw [hb.1]; have := hdv.1; omega) (by rw [hb.1]; exact hdv.2), hb.1, List.append_assoc]
        · rw [if_neg (by simpa using q), if_neg q]
          have hv : (if b.toUInt64 == 10 then 0 else if b.toUInt64 == 8 then (if c == 0 then 0 else c - 1) else c + 1).toNat = if b = 10 then 0 else if b = 8 then c.toNat - 1 else c.toNat + 1 := by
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
          have hw : (if b.toUInt64 == 10 then 2 else if a then 1 else 0 : UInt64) = code (if b = 10 then .start else if a then .inside else .no) := by
            by_cases b10 : b = 10
            · simp [b10, code]
            · rw [if_neg (by simp [eqn, b10]), if_neg b10, hcode]
          rw [hw, ih l (by omega) n x _ e _ _ _ g3 (by omega) (by rw [hv]; split <;> (try split) <;> omega), hv]; simp [put]
theorem unexpand_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have ops := fun q => opt_eq (f := 0x61) (w := 0x74) (F := [97]) (W := [116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have op := ops 116
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ops ⊢
    have hn := numOpt_eq 116 8 (by decide) op
    have f1 : (if (optOf x 0x61 0x74 116).val != 0 || (optOf x 0x61 0x74 97).val != 0 then 1 else 0 : UInt64) = if has 116 l || has 97 l then 1 else 0 := by
      have g1 := op.given; have g2 := (ops 97).given
      simp only [show UInt8.toUInt64 116 = 116 from rfl, show UInt8.toUInt64 97 = 97 from rfl] at g1 g2
      unfold has; cases v1 : valueOf 116 l <;> cases v2 : valueOf 97 l <;> simp only [v1, v2, reduceCtorEq, iff_true, iff_false] at g1 g2 <;> simp [g1, g2]
    simp only [show UInt8.toUInt64 116 = 116 from rfl] at hn h1
    simp only [h1, bne_self_eq_false, Bool.false_or, only, f1]
    rcases numberTo_eq (M := 4096) (by decide) hn with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩
    · rw [a4, show numberTo 4096 8 (valueOf 116 l) = _ from a1, if_neg (by simp)]
      rw [show (2 : UInt64) = code .start from rfl, go_eq _ _ a2 a3 _ inp (Nat.le_refl _) _ x _ _ 0 _ _ hi hi.fuel (by have := hi.le; simp; omega)]; rfl
    · rw [a2, show numberTo 4096 8 (valueOf 116 l) = _ from a1]; rfl
  · rw [show UInt8.toUInt64 116 = 116 from rfl] at h1
    rw [if_pos (by simp only [h1, Bool.true_or]), h2]; rfl
