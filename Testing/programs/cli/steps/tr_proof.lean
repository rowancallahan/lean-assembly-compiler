
/-! ## `Claim` for tr. The first two parts follow ../proofs/tr.lean line by line, with a state at the start and at the end. -/
/-- the last character, `p` if there is none -/
def lastOf : Option UInt8 → List UInt8 → Option UInt8
  | p, [] => p
  | _, b :: l => lastOf (some b) l
/-- what the arguments mean: which characters go, what the others become, which are not repeated. `none`: they are wrong -/
def cfg (args : List (List UInt8)) : Option ((UInt8 → Bool) × (UInt8 → UInt8) × (UInt8 → Bool)) :=
  match options [99, 67, 100, 115] [] [] args with
  | some (l, v :: ws) =>
    let d := has 100 l
    let s := has 115 l
    if 1 < ws.length ∨ (ws = [] ∧ d = s) ∨ (ws ≠ [] ∧ d ∧ !s) then none else
    match chars v.length v, chars (ws.headD []).length (ws.headD []) with
    | some A, some B =>
      if 65536 < A.length ∨ 65536 < B.length ∨ (ws ≠ [] ∧ !d ∧ B = []) then none else
      let A := if has 99 l || has 67 l then allChars.filter (· ∉ A) else A
      some (fun b => d && b ∈ A, if ws ≠ [] ∧ !d then changed A B else id, fun b => s && b ∈ (if ws = [] then A else B))
    | _, _ => none
  | _ => none
theorem spec_cfg (args : List (List UInt8)) (inp : List UInt8) : spec args [] inp = match cfg args with | none => (1, []) | some (g, f, w) => (0, run g f w none inp) := by
  unfold spec cfg
  match options [99, 67, 100, 115] [] [] args with
  | none => rfl
  | some (_, []) => rfl
  | some (l, v :: ws) =>
    dsimp only
    split
    · rfl
    · cases chars v.length v <;> cases chars (ws.headD []).length (ws.headD []) <;> dsimp only
      split <;> rfl
/-- the output of a step: from the state `p` on, and the new state -/
def result (c : Option ((UInt8 → Bool) × (UInt8 → UInt8) × (UInt8 → Bool))) (p : Option UInt8) (inp : List UInt8) : List UInt8 := match c with
  | none => [] ++ [] ++ [0, 0, 0, 0, 1]
  | some (g, f, w) => run g f w p inp ++ (lastOf p (run g f w p inp)).toList ++ [0, 0, 0, (lastOf p (run g f w p inp)).toList.length.toUInt8, 0]
theorem close_eq (x : List UInt8) (g : UInt8 → Bool) (f : UInt8 → UInt8) (w : UInt8 → Bool) (p : Option UInt8) (inp : List UInt8) :
    (let r : Out := { o := [] ++ run g f w p inp, p := prev (lastOf p (run g f w p inp)) }
     if r.p == 256 then close x 0 0 r.o else close x 1 0 (put r.o r.p)) = result (some (g, f, w)) p inp := by
  dsimp only [result]
  cases lastOf p (run g f w p inp) with
  | none => simp [prev, close, put]
  | some c =>
    have : ¬ (prev (some c) == 256) = true := by rw [beq_iff_eq]; intro q; have := (prev_eq c none).1 q; simp at this
    rw [if_neg this]; simp [prev, close, put]
theorem goOn_eq (d t : Bool) (s : UInt64) (A B : List UInt8) (hA : A.length ≤ 65536) (hB : B.length ≤ 65536) (ht : t = true → B ≠ []) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (p : Option UInt8) (o : List UInt8), Seg x i e l → l.length ≤ n →
    goOn n x (if d then 1 else 0) (if t then 1 else 0) s (nums A) (nums B) i e (prev p) o =
    { o := o ++ run (fun b => d && b ∈ A) (if t then changed A B else id) (twins s A B) p l, p := prev (lastOf p (run (fun b => d && b ∈ A) (if t then changed A B else id) (twins s A B) p l)) } := by
  induction l with
  | nil => intro n x i e p o h _; cases n <;> simp [goOn, h.nil, run, lastOf]
  | cons b l ih =>
    intro n x i e p o h hn
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hNA : (nums A).length < 2 ^ 60 := by simp [nums]; omega
      have hc : (if t then change 65536 x b.toUInt64 0 (nums A) (nums B) b.toUInt64 else b.toUInt64) = ((if t then changed A B else id) b).toUInt64 := by
        cases t with
        | false => rfl
        | true => exact change_eq x A B b (ht rfl) hB hA 65536 0 A b (Slice.all _ hNA) hA
      have next := fun p o => ih n x (i + 1) e p o g3 (by simpa using hn)
      rw [goOn, if_pos g1, run]
      simp only [g2, member A b hA, bit, hc]
      by_cases q : (d && decide (b ∈ A)) = true
      · rw [if_pos q, if_pos q, next]
      · rw [if_neg q, if_neg q]
        generalize (if t then changed A B else id) b = c at *
        have hm : (s != 0 && c.toUInt64 == prev p && (if s == 1 then has1 65536 x c.toUInt64 0 (nums B) else has1 65536 x c.toUInt64 0 (nums A)) == 1) = decide (some c = p ∧ twins s A B c) := by
          have h1 : (c.toUInt64 == prev p) = decide (some c = p) := by rw [Bool.eq_iff_iff]; simp [prev_eq]
          have h2 : ((if s == 1 then has1 65536 x c.toUInt64 0 (nums B) else has1 65536 x c.toUInt64 0 (nums A)) == 1) = (if s = 1 then decide (c ∈ B) else decide (c ∈ A)) := by
            by_cases r : s = 1
            · simp only [r, beq_self_eq_true, if_true, member B c hB]
            · simp only [beq_iff_eq, r, if_false, member A c hA]
          rw [h1, h2, twins]; cases (s != 0) <;> by_cases r : some c = p <;> by_cases r' : s = 1 <;> simp [r, r']
        rw [hm]
        by_cases r : some c = p ∧ twins s A B c
        · rw [if_pos (by simpa using r), if_pos r, next]
        · have h3 := next (some c) (put o c.toUInt64)
          rw [show prev (some c) = c.toUInt64 from rfl] at h3
          rw [if_neg (by simpa using r), if_neg r, h3]; simp [put, lastOf]
/-- what the step gives, for all arguments, every state and every piece -/
theorem step_eq (args : List (List UInt8)) (e : Bool) (p0 : Option UInt8) (inp : List UInt8) (hf : Fine args [] (tailIn e p0.toList inp)) : m (block args [] (tailIn e p0.toList inp)) = result (cfg args) p0 inp := by
  have op := fun q => opt_eq (f := 0x73644363) (w := 0) (F := [99, 67, 100, 115]) (W := []) hf (packed _ _ (by decide)) (packed _ _ (by decide)) q
  obtain ⟨-, hst, hi⟩ := step_at hf (by cases p0 <;> simp)
  generalize block args [] (tailIn e p0.toList inp) = x at *
  have hs0 : (if pieceAt x (argsEnd x) == argsEnd x + 5 then 256 else rd x (argsEnd x + 5)) = prev p0 := by
    cases p0 with
    | none => rw [← hst.nil_eq]; simp [prev]
    | some c => obtain ⟨q1, q2, -, -⟩ := hst.cons; rw [if_neg (by intro q; rw [beq_iff_eq] at q; rw [q, lt64] at q1; omega), q2]; rfl
  have h0 := op 0
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  rw [m, cfg]
  simp only [hs0]
  match ho : options [99, 67, 100, 115] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x73644363 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, v :: ws) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 v (by simp))
    have f1 : flag x 100 = if has 100 l then 1 else 0 := (op 100).flag
    have f2 : flag x 115 = if has 115 l then 1 else 0 := (op 115).flag
    have f3 : flag x 99 = if has 99 l then 1 else 0 := (op 99).flag
    have f4 : flag x 67 = if has 67 l then 1 else 0 := (op 67).flag
    have hp : ¬ ((optOf x 0x73644363 0 0).ops == 0 || (optOf x 0x73644363 0 0).ops == argsEnd x) = true := by simp [k0]; rw [ops_end k1]; simp
    have hq := ops_end g3
    have sA := set_eq (k2 v (by simp)) g1 g2
    simp only [if_neg hp, f1, f2, f3, f4]
    generalize (optOf x 0x73644363 0 0).ops = p at *
    -- the end: both SETs are known
    have fin : ∀ (A B : List UInt8) (two : Bool), A.length ≤ 65536 → B.length ≤ 65536 → (two = true → has 100 l = false → B ≠ []) → (two = false → B = []) →
        (let r := goOn (len' x) x (if has 100 l then 1 else 0) (if two && !has 100 l then 1 else 0) (if has 115 l then 2 - (if two then 1 else 0) else 0) (turned x ((if has 99 l then 1 else 0) + (if has 67 l then 1 else 0)) (nums A) bnew) (nums B) (pieceAt x (argsEnd x)) (len x) (prev p0) []
          if r.p == 256 then close x 0 0 r.o else close x 1 0 (put r.o r.p)) =
        result (some (fun b => has 100 l && b ∈ (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A), (if two && !has 100 l then changed (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) B else id),
          fun b => has 115 l && b ∈ (if two then B else (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A)))) p0 inp := by
      intro A B two hA hB hB1 hB2
      have ht : turned x ((if has 99 l then 1 else 0) + (if has 67 l then 1 else 0)) (nums A) bnew = nums (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) := by
        have ho : others 256 x 0 (nums A) bnew = nums (allChars.filter (· ∉ A)) := (others_eq x A hA 256 0 bnew (by decide)).trans (List.nil_append _)
        have hz : ∀ c k : Bool, (((if c then 1 else 0 : UInt64) + if k then 1 else 0) == 0) = !(c || k) := by decide
        rw [turned, hz]
        cases (has 99 l || has 67 l)
        · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, ho]
      have hA' : (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A).length ≤ 65536 := by
        split
        · exact Nat.le_trans (List.length_filter_le _ _) (by rw [allChars, upFrom_length]; decide)
        · exact hA
      rw [ht, goOn_eq _ _ _ _ B hA' hB (by intro q; simp at q; exact hB1 q.1 q.2) inp _ x _ _ p0 _ hi hi.fuel]
      have hT : twins (if has 115 l then 2 - (if two then 1 else 0) else 0) (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) B = fun b => has 115 l && b ∈ (if two then B else (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A)) := by
        funext b; unfold twins; cases has 115 l <;> cases two <;> simp
      rw [hT]; exact close_eq x _ _ _ _ _
    have big : ∀ A : List UInt8, A.length < 2 ^ 41 → decide (65536 < bsize (nums A)) = decide (65536 < A.length) := by
      intro A h; rw [decide_eq_decide, lt64, bsize_eq _ (by simp [nums]; omega)]; simp [nums]
    have beq : ∀ d s : Bool, ((if d then 1 else 0 : UInt64) == if s then 1 else 0) = (d == s) := by decide
    match ws, k2, g3, hq with
    | [], _, g3, hq =>
      have hq := hq.2 rfl
      simp only [hq, beq_self_eq_true, if_true, second, show ((0 : UInt64) == 1) = false from rfl, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_and, Bool.false_eq_true, if_false, beq, List.length_nil, Nat.not_lt_zero, ne_eq, not_true_eq_false, false_and, or_false, true_and, false_or, List.headD_nil,
        show wrong1 bnew = 0 from rfl, show bsize bnew = 0 from rfl, show decide ((65536 : UInt64) < 0) = false from rfl, chars]
      by_cases hds : has 100 l = has 115 l
      · rw [if_pos (by simpa using hds), if_pos hds]; rfl
      · rw [if_neg (by simpa using hds), if_neg hds]
        cases hA : chars v.length v with
        | none => rw [hA] at sA; simp [sA, put, close, result]
        | some A =>
          rw [hA] at sA; obtain ⟨a1, a2, a3⟩ := sA
          rw [a1, a2, big A a3]
          by_cases hl : 65536 < A.length
          · simp [hl, put, close, result]
          · have := fin A [] false (by omega) (by simp) (by simp) (by simp)
            simp only [Bool.false_and, Bool.false_eq_true, if_false, UInt64.sub_zero] at this
            simp only [hl, decide_false, show ((0 : UInt64) == 1) = false from rfl, Bool.or_self, Bool.false_eq_true, if_false, List.length_nil, Nat.not_lt_zero, or_self]
            have hs0 : (if (if has 115 l then 1 else 0 : UInt64) == 0 then 0 else 2 - 0 : UInt64) = if has 115 l then 2 else 0 := by cases has 115 l <;> rfl
            rw [hs0]; exact this
    | [w], k2, g3, hq =>
      have hq : ¬ argEnd (len' x) x p + 1 = argsEnd x := fun q => by simpa using hq.1 q
      obtain ⟨m1, m2, m3, m4⟩ := arg_step g3 (k2 w (by simp))
      have sB := set_eq (k2 w (by simp)) m1 m2
      have he := m3.nil_eq
      simp only [show (argEnd (len' x) x p + 1 == argsEnd x) = false by simpa using hq, Bool.false_eq_true, if_false, he, bne_self_eq_false, Bool.and_false, second, beq_self_eq_true, if_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_and, Bool.false_or, Bool.true_and,
        List.length_cons, List.length_nil, Nat.lt_irrefl, Nat.zero_add, reduceCtorEq, ne_eq, not_false_eq_true, false_and, true_and, false_or, List.headD_cons]
      cases hd : has 100 l <;> cases hs : has 115 l
      case true.false => rfl
      all_goals
        simp only [hd, hs] at fin ⊢
        cases hA : chars v.length v with
        | none => rw [hA] at sA; simp [sA, put, close, result]
        | some A =>
          rw [hA] at sA; obtain ⟨a1, a2, a3⟩ := sA
          rw [a1, a2, big A a3]
          cases hB : chars w.length w with
          | none => rw [hB] at sB; simp [sB, put, close, result]
          | some B =>
            rw [hB] at sB; obtain ⟨b1, b2, b3⟩ := sB
            rw [b1, b2, big B b3]
            have hz : (bsize (nums B) == 0) = decide (B = []) := by
              rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, bsize_eq _ (show (nums B).length < 2 ^ 60 by simp [nums]; omega)]; simp [nums]
            rw [hz]
            by_cases h1 : 65536 < A.length
            · simp [h1, put, close, result]
            · by_cases h2 : 65536 < B.length
              · simp [h2, put, close, result]
              · by_cases h3 : B = []
                · subst h3; first
                  | (simp [h1, put, close, result]; done)
                  | (have := fin A [] true (by omega) (by simp) (by simp) (by simp); simpa [h1] using this)
                · have := fin A B true (by omega) (by omega) (fun _ _ => h3) (by simp)
                  simpa [h1, h2, h3] using this
    | w :: w' :: ws, k2, g3, hq =>
      have hq : ¬ argEnd (len' x) x p + 1 = argsEnd x := fun q => by simpa using hq.1 q
      obtain ⟨m1, m2, m3, m4⟩ := arg_step g3 (k2 w (by simp))
      have := ops_end m3
      rw [if_pos (by simp [hq, this])]; simp [put, close, result]

/-- `run` can be cut anywhere: the last character is all that must be known -/
theorem run_append (g : UInt8 → Bool) (f : UInt8 → UInt8) (w : UInt8 → Bool) (a b : List UInt8) : ∀ p, run g f w p (a ++ b) = run g f w p a ++ run g f w (lastOf p (run g f w p a)) b := by
  induction a with
  | nil => intro p; simp [run, lastOf]
  | cons c a ih =>
    intro p; rw [List.cons_append, run, run]
    split
    · exact ih p
    · split
      · exact ih p
      · rw [ih]; simp [lastOf]
theorem step_out (args : List (List UInt8)) (e : Bool) (p : Option UInt8) (inp : List UInt8) (hf : Fine args [] (tailIn e p.toList inp)) :
    stepOut (m (stepIn args e p.toList inp)) = match cfg args with | none => (1, [], []) | some (g, f, w) => (0, (lastOf p (run g f w p inp)).toList, run g f w p inp) := by
  rw [show stepIn args e p.toList inp = block args [] (tailIn e p.toList inp) from rfl, step_eq args e p inp hf]
  cases cfg args with
  | none => exact stepOut_eq [] [] 1 (by decide) 0 rfl
  | some q => obtain ⟨g, f, w⟩ := q; exact stepOut_eq _ _ 0 (by cases lastOf p _ <;> simp) _ (by cases lastOf p _ <;> rfl)
theorem claim : Claim := by
  intro args pieces h1 h2 h3 h4 _
  rw [spec_cfg]
  have F := fun e (p : Option UInt8) q hq => fine h1 h2 h3 e p.toList q (by cases p <;> simp) hq
  have hs := fun (s : Option UInt8) q hq => step_out args false s q (F _ s q hq)
  have he := fun (s : Option UInt8) => step_out args true s [] (F _ s [] (by simp))
  cases hc : cfg args with
  | none =>
    simp only [hc] at hs he ⊢
    have stay : ∀ ps : List (List UInt8), (machine args).from' (1, []) ps = [1] := by intro ps; induction ps with | nil => rfl | cons q ps ih => simpa [InPieces.from', machine] using ih
    have := hs none [] (by simp)
    simp only [InPieces.from', machine, Option.toList] at this ⊢; simp only [ne_eq, not_true_eq_false, if_false, this]; simpa [machine] using stay pieces
  | some q =>
    obtain ⟨g, f, w⟩ := q
    simp only [hc] at hs he ⊢
    have go : ∀ (ps : List (List UInt8)) (s : Option UInt8), (∀ q ∈ ps, q.length ≤ 2 ^ 16) → (machine args).from' (0, s.toList) ps = run g f w s ps.flatten ++ [0] := by
      intro ps; induction ps with
      | nil => intro s _; have := he s; simp only [InPieces.from', machine, ne_eq, not_true_eq_false, if_false, this]; simp [run]
      | cons q ps ih =>
        intro s h
        have e1 := hs s q (h q (by simp)); have e2 := ih (lastOf s (run g f w s q)) fun q hq => h q (by simp [hq])
        rw [InPieces.from', List.flatten_cons, run_append, List.append_assoc, ← e2]
        simp only [machine, ne_eq, not_true_eq_false, if_false, e1]
    have := go ([] :: pieces) none (by intro q hq; simp at hq; rcases hq with rfl | hq; · simp
                                       · exact h4 q hq)
    exact this
