-- uses: Text Opts Print
/-- `w` stands somewhere in `l` -/
def isIn (w : List UInt8) : List UInt8 → Bool
  | [] => w.isPrefixOf []
  | b :: t => w.isPrefixOf (b :: t) || isIn w t
def lower (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b
def fold (i : Bool) (l : List UInt8) : List UInt8 := if i then l.map lower else l
/-- is the line wanted? `i`: small and capital letters are the same, `x`: the word must be the whole line, `v`: the other lines -/
def wants (i x v : Bool) (w l : List UInt8) : Bool := (if x then fold i w == fold i l else isIn (fold i w) (fold i l)) != v
/-- the wanted lines with their numbers -/
def found (i x v : Bool) (w inp : List UInt8) : List (List UInt8 × Nat) := ((lines inp).zipIdx 1).filter fun p => wants i x v w p.1
/-- 118 is `v`, 99 `c`, 105 `i`, 120 `x`, 110 `n`, 113 `q`, 70 `F`. Status 2: a wrong option, no word, more than one, or a newline in it -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [118, 99, 105, 120, 110, 113, 70] [] [] args with
  | some (l, [w]) =>
    if 10 ∈ w then (2, []) else
    let f := found (has 105 l) (has 120 l) (has 118 l) w inp
    (if f = [] then 1 else 0,
      if has 113 l then [] else if has 99 l then digits f.length ++ [10]
      else f.flatMap fun p => (if has 110 l then digits p.2 ++ [58] else []) ++ p.1 ++ [10])
  | _ => (2, [])
/-- `isIn` is what it should be -/
theorem isIn_iff (w l : List UInt8) : isIn w l = true ↔ ∃ a c, l = a ++ w ++ c := by
  induction l with
  | nil =>
    rw [isIn, List.isPrefixOf_iff_prefix]
    exact ⟨fun ⟨c, h⟩ => ⟨[], c, by simpa using h.symm⟩, fun ⟨a, c, h⟩ => by simp at h; exact ⟨[], by simp [h.2.1]⟩⟩
  | cons b t ih =>
    rw [isIn, Bool.or_eq_true, List.isPrefixOf_iff_prefix, ih]
    constructor
    · rintro (⟨c, h⟩ | ⟨a, c, h⟩)
      · exact ⟨[], c, by simpa using h.symm⟩
      · exact ⟨b :: a, c, by simp [h]⟩
    · rintro ⟨a, c, h⟩
      cases a with
      | nil => exact .inl ⟨c, by simpa using h.symm⟩
      | cons b' a => simp at h; exact .inr ⟨a, c, by simp [h.2]⟩
def lowIf (i : Bool) (b : UInt8) : UInt8 := if i then lower b else b
theorem low_eq (i : Bool) : ∀ b : UInt8, low (if i then 1 else 0) b.toUInt64 = (lowIf i b).toUInt64 := by cases i <;> exact allBytes (by decide)
theorem fold_eq (i : Bool) (l : List UInt8) : fold i l = l.map (lowIf i) := by cases i <;> simp [fold, lowIf]; exact (List.map_id l).symm
theorem wordAt_eq (i : Bool) (w : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q k e : UInt64) (l : List UInt8), Seg x p q w → Seg x k e l → w.length ≤ n →
    wordAt n x (if i then 1 else 0) p q k e = if (fold i w).isPrefixOf (fold i l) then 1 else 0 := by
  induction w with
  | nil => intro n x p q k e l h _ _; cases n <;> simp [wordAt, h.nil, fold_eq]
  | cons c w ih =>
    intro n x p q k e l h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [wordAt, if_pos h1]
      cases l with
      | nil => simp [h'.nil, fold_eq]
      | cons b l =>
        obtain ⟨g1, g2, g3, _⟩ := h'.cons
        rw [h2, g2, low_eq, low_eq, ih n x _ q _ e l h3 g3 (by simpa using hn)]
        by_cases hc : lowIf i c = lowIf i b <;> simp [g1, fold_eq, u8c, hc]
theorem wordIn_eq (i : Bool) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q k e : UInt64) (w : List UInt8), Seg x p q w → Seg x k e l → l.length ≤ n →
    wordIn n x (if i then 1 else 0) p q k e = if isIn (fold i w) (fold i l) then 1 else 0 := by
  induction l with
  | nil =>
    intro n x p q k e w h h' _
    have := wordAt_eq i w (len' x) x p q k e [] h h' h.fuel
    cases n <;> simp only [wordIn, this, h'.nil, fold_eq, isIn, List.map_nil, if_false] <;> split <;> simp_all
  | cons b l ih =>
    intro n x p q k e w h h' hn
    obtain ⟨g1, g2, g3, _⟩ := h'.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [wordIn, wordAt_eq i w (len' x) x p q k e _ h h' h.fuel, if_pos g1, ih n x p q _ e w h g3 (by simpa using hn), fold_eq i (b :: l), List.map_cons, isIn, ← fold_eq]
      cases (fold i w).isPrefixOf (lowIf i b :: fold i l) <;> simp
theorem wanted_eq (i xx v : Bool) {x p q k e w l} (h : Seg x p q w) (h' : Seg x k e l) :
    wanted x (if i then 1 else 0) (if xx then 1 else 0) (if v then 1 else 0) p q k e = if wants i xx v w l then 1 else 0 := by
  have hl : (e - k == q - p) = decide (l.length = w.length) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, h.size, h'.size]
  have he : (if l.length = w.length then (if (fold i w).isPrefixOf (fold i l) then 1 else 0) else 0 : UInt64) = if fold i w == fold i l then 1 else 0 := by
    by_cases hc : l.length = w.length
    · have : (fold i w).isPrefixOf (fold i l) = (fold i w == fold i l) := by
        rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, beq_iff_eq]
        exact ⟨fun q => q.eq_of_length (by simp [fold_eq, hc]), fun q => by rw [q]; exact List.prefix_rfl⟩
      rw [if_pos hc, this]
    · have : fold i w ≠ fold i l := fun q => hc (by have := congrArg List.length q; simpa [fold_eq] using this.symm)
      simp [hc, this]
  simp only [wanted, hl, decide_eq_true_eq, wordAt_eq i w _ x p q k e l h h' h.fuel, wordIn_eq i l _ x p q k e w h h' h'.fuel, he, bit, wants]
  cases xx <;> simp only [Bool.false_eq_true, if_false, if_true]
  · cases isIn (fold i w) (fold i l) <;> cases v <;> simp
  · cases fold i w == fold i l <;> cases v <;> simp
theorem tally_eq (i xx v : Bool) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q k e a : UInt64) (w : List UInt8), Seg x p q w → Seg x k e l → l.length ≤ n → a.toNat + l.length < 2 ^ 32 →
    (tally n x (if i then 1 else 0) (if xx then 1 else 0) (if v then 1 else 0) p q k e a).toNat = a.toNat + ((lines l).filter (wants i xx v w)).length := by
  induction l using byLines with
  | nil => intro n x p q k e a w _ h' _ _; cases n <;> simp [tally, h'.nil, lines_nil]
  | more l hl ih =>
    intro n x p q k e a w h h' hn ha
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨c, b, h1, _, h3, h4, h5, _⟩ := line_step h' hl
      rw [tally, if_pos (h'.pos hl)]
      simp only [wanted_eq i xx v h h4, h1, List.filter_cons]
      cases hw : wants i xx v w c
      · have := ih b h3 n x p q _ e a w h h5 (by omega) (by omega); simpa using this
      · have := ih b h3 n x p q _ e (a + 1) w h h5 (by omega) (by rw [num_succ _ (by omega)]; omega)
        simp only [if_true, this, num_succ _ (show a.toNat + 1 < 2 ^ 64 by omega), List.length_cons]; omega
theorem show1_eq (i xx v g : Bool) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q k e a : UInt64) (w o : List UInt8), Seg x p q w → Seg x k e l → l.length ≤ n → a.toNat + l.length < 2 ^ 33 →
    show1 n x (if i then 1 else 0) (if xx then 1 else 0) (if v then 1 else 0) p q k e a (if g then 1 else 0) o =
      o ++ (((lines l).zipIdx a.toNat).filter fun p => wants i xx v w p.1).flatMap fun p => (if g then digits p.2 ++ [58] else []) ++ p.1 ++ [10] := by
  induction l using byLines with
  | nil => intro n x p q k e a w o _ h' _ _; cases n <;> simp [show1, h'.nil, lines_nil]
  | more l hl ih =>
    intro n x p q k e a w o h h' hn ha
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨c, b, h1, _, h3, h4, h5, _⟩ := line_step h' hl
      have hs := num_succ a (by omega)
      have next := fun o => ih b h3 n x p q _ e (a + 1) w o h h5 (by omega) (by rw [hs]; omega)
      rw [show1, if_pos (h'.pos hl)]
      simp only [wanted_eq i xx v h h4, h1, List.zipIdx_cons, List.filter_cons, bit, next, hs, copy_all h4, dec20, put_eq]
      cases wants i xx v w c <;> cases g <;> simp
theorem found_length (i xx v : Bool) (w inp : List UInt8) : (found i xx v w inp).length = ((lines inp).filter (wants i xx v w)).length := by
  have : ∀ (l : List (List UInt8)) (k : Nat), ((l.zipIdx k).filter fun p => wants i xx v w p.1).length = (l.filter (wants i xx v w)).length := by
    intro l; induction l with
    | nil => intro k; rfl
    | cons a l ih => intro k; rw [List.zipIdx_cons, List.filter_cons, List.filter_cons]; split <;> simp [ih]
  exact this _ _
theorem grep_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x46716e78696376) (w := 0) (F := [118, 99, 105, 120, 110, 113, 70]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h0 := op 0
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  match ho : options [118, 99, 105, 120, 110, 113, 70] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x46716e78696376 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, w :: w' :: ws) =>
    rw [ho] at h0; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 w (by simp))
    have g5 := (arg_step g3 (k2 w' (by simp))).2.2.2
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_pos (by simp; exact .inl fun q => by rw [q, lt64] at g5; omega)]; rfl
  | some (l, [w]) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 w (by simp))
    have hflag : ∀ q : UInt8, flag x q.toUInt64 = if has q l then 1 else 0 := fun q => (op q).flag
    have f1 := hflag 105; have f2 := hflag 120; have f3 := hflag 118; have f4 := hflag 113; have f5 := hflag 99; have f6 := hflag 110
    simp only [show UInt8.toUInt64 105 = 105 from rfl, show UInt8.toUInt64 120 = 120 from rfl, show UInt8.toUInt64 118 = 118 from rfl, show UInt8.toUInt64 113 = 113 from rfl,
      show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 110 = 110 from rfl] at f1 f2 f3 f4 f5 f6
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp)]
    have he : argEnd (len' x) x (optOf x 0x46716e78696376 0 0).ops + 1 = argsEnd x := g3.nil_eq
    have ht := tally_eq (has 105 l) (has 120 l) (has 118 l) inp (len' x) x _ _ _ _ 0 w g1 hi hi.fuel (by have := hi.le; simp; omega)
    have hw := show1_eq (has 105 l) (has 120 l) (has 118 l) (has 110 l) inp (len' x) x _ _ _ _ 1 w (put [] (if found (has 105 l) (has 120 l) (has 118 l) w inp = [] then 1 else 0)) g1 hi hi.fuel (by have := hi.le; simp; omega)
    rw [← found_length] at ht; simp only [UInt64.toNat_zero, Nat.zero_add] at ht
    by_cases hn : 10 ∈ w
    · rw [if_pos (by simp [he]; exact fun q => (lineEnd_iff g1).1 q hn), ]; simp [hn]; rfl
    · have ha : ∀ a : UInt64, a.toNat = (found (has 105 l) (has 120 l) (has 118 l) w inp).length → (a = 0 ↔ found (has 105 l) (has 120 l) (has 118 l) w inp = []) := fun a q => by
        rw [← UInt64.toNat_inj, q]; simp
      simp only [f1, f2, f3, f4, f5, f6, bit, beq_iff_eq, ha _ ht, hw, dec20, ht]
      rw [if_neg (by simp [he]; exact (lineEnd_iff g1).2 hn), if_neg hn]
      have hz : (if found (has 105 l) (has 120 l) (has 118 l) w inp = [] then (1 : UInt64) else 0).toUInt8 = if found (has 105 l) (has 120 l) (has 118 l) w inp = [] then 1 else 0 := by split <;> rfl
      cases has 113 l <;> cases has 99 l <;> simp [put, found, hz] <;> simp [found] at hz <;> simp [hz]
