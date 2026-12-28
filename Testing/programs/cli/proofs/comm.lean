-- uses: Text Opts Order Files
/-- the lines of two sorted texts with their column: 1 only in the first, 2 only in the second, 3 in both. `a < b` is the order of the dictionary -/
def columns : List (List UInt8) → List (List UInt8) → List (Nat × List UInt8)
  | [], [] => []
  | a :: s, [] => (1, a) :: columns s []
  | [], b :: t => (2, b) :: columns [] t
  | a :: s, b :: t => if a = b then (3, a) :: columns s t else if a < b then (1, a) :: columns s (b :: t) else (2, b) :: columns (a :: s) t
termination_by s t => s.length + t.length
/-- the digits 49, 50, 51 are the options `1`, `2`, `3`: a column is left out, and its tab with it -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [49, 50, 51] [] [] args with
  | some (l, []) =>
    (0, ((columns (lines (files.getD 0 [])) (lines (files.getD 1 []))).filter fun c => !(c.1 == 1 && has 49 l || c.1 == 2 && has 50 l || c.1 == 3 && has 51 l)).flatMap fun c =>
      (if 1 < c.1 && !has 49 l then [9] else []) ++ (if 2 < c.1 && !has 50 l then [9] else []) ++ c.2 ++ [10])
  | _ => (1, [])
def shown (a b d : Bool) (l : List (Nat × List UInt8)) : List UInt8 :=
  (l.filter fun c => !(c.1 == 1 && a || c.1 == 2 && b || c.1 == 3 && d)).flatMap fun c => (if 1 < c.1 && !a then [9] else []) ++ (if 2 < c.1 && !b then [9] else []) ++ c.2 ++ [10]
theorem shown_cons (a b d r t) : shown a b d (r :: t) = shown a b d [r] ++ shown a b d t := filter_flat _ _ _ _
theorem emit_eq (a b d : Bool) {x i j w} (h : Seg x i j w) (o : List UInt8) :
    emit x (if a then 1 else 0) (if b then 1 else 0) (if d then 1 else 0) 1 i j o = o ++ shown a b d [(1, w)] ∧
    emit x (if a then 1 else 0) (if b then 1 else 0) (if d then 1 else 0) 2 i j o = o ++ shown a b d [(2, w)] ∧
    emit x (if a then 1 else 0) (if b then 1 else 0) (if d then 1 else 0) 3 i j o = o ++ shown a b d [(3, w)] := by
  simp only [emit, copy_all h]; cases a <;> cases b <;> cases d <;> simp [shown, put]
theorem go_eq (a b d : Bool) (n : Nat) : ∀ (x : List UInt8) (i e k f : UInt64) (s t o : List UInt8), Seg x i e s → Seg x k f t → s.length + t.length ≤ n →
    go n x (if a then 1 else 0) (if b then 1 else 0) (if d then 1 else 0) i e k f o = o ++ shown a b d (columns (lines s) (lines t)) := by
  induction n with
  | zero =>
    intro x i e k f s t o h h' hn
    have h1 : s = [] := List.eq_nil_of_length_eq_zero (by omega); have h2 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; simp [go, lines_nil, columns, shown]
  | succ n ih =>
    intro x i e k f s t o h h' hn
    rw [go]
    by_cases hs : s = []
    · subst hs
      by_cases ht : t = []
      · subst ht; rw [if_pos (by simp [h.nil, h'.nil])]; simp [lines_nil, columns, shown]
      · obtain ⟨w', t', g1, _, g3, g4, g5, _⟩ := line_step h' ht
        have := h'.pos ht
        rw [if_neg (by simp [this])]
        simp only [h.nil, if_false, show ((2 : UInt64) == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, if_true, lines_nil, g1, columns]
        rw [ih x i e _ f [] t' _ h g5 (by simp at hn ⊢; omega), (emit_eq a b d g4 o).2.1, List.append_assoc, ← shown_cons, lines_nil]
    · obtain ⟨w, s', f1, _, f3, f4, f5, _⟩ := line_step h hs
      have p1 := h.pos hs
      rw [if_neg (by simp [p1])]
      by_cases ht : t = []
      · subst ht
        simp only [p1, h'.nil, if_true, if_false, beq_self_eq_true, lines_nil, f1, columns]
        rw [ih x _ e k f s' [] _ f5 h' (by simp at hn ⊢; omega), (emit_eq a b d f4 o).1, List.append_assoc, ← shown_cons, lines_nil]
      · obtain ⟨w', t', g1, _, g3, g4, g5, _⟩ := line_step h' ht
        simp only [p1, h'.pos ht, if_true, order_seg f4 g4, f1, g1, columns]
        by_cases q1 : w = w'
        · simp only [if_pos q1, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, Bool.false_eq_true, if_false]
          rw [ih x _ e _ f s' t' _ f5 g5 (by omega), (emit_eq a b d f4 o).2.2, List.append_assoc, ← shown_cons]
        · by_cases q2 : w < w'
          · simp only [if_neg q1, if_pos q2, beq_self_eq_true, if_true]
            rw [ih x _ e k f s' t _ f5 h' (by omega), (emit_eq a b d f4 o).1, List.append_assoc, ← shown_cons, g1]
          · simp only [if_neg q1, if_neg q2, beq_self_eq_true, if_true, show ((2 : UInt64) == 0) = false from rfl, Bool.false_eq_true, if_false]
            rw [ih x i e _ f s t' _ h g5 (by omega), (emit_eq a b d g4 o).2.1, List.append_assoc, ← shown_cons, f1]
theorem comm_correct : Correct m spec 2 := by
  intro args fs inp hf h
  obtain ⟨f, g, rfl⟩ : ∃ f g, fs = [f, g] := by
    match fs, hf with | [f, g], _ => exact ⟨f, g, rfl⟩
  have op := fun q => opt_eq (f := 0x333231) (w := 0) (F := [49, 50, 51]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  generalize block args [f, g] inp = x at *
  have h1 := (op 0).bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  match ho : options [49, 50, 51] [] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x333231 0 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x333231 0 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at h1 op
    have h1 := h1.2 ⟨l, rfl⟩
    have hflag : ∀ q : UInt8, flag x q.toUInt64 = if has q l then 1 else 0 := fun q => (op q).flag
    have f1 := hflag 49; have f2 := hflag 50; have f3 := hflag 51
    simp only [show UInt8.toUInt64 49 = 49 from rfl, show UInt8.toUInt64 50 = 50 from rfl, show UInt8.toUInt64 51 = 51 from rfl] at f1 f2 f3
    have l1 := p1.le; have l2 := p2.le
    simp only [h1, f1, f2, f3, bne_self_eq_false, Bool.false_eq_true, if_false]
    rw [go_eq _ _ _ _ x _ _ _ _ f g _ p1 p2 (two_fit p1 p2)]; rfl
