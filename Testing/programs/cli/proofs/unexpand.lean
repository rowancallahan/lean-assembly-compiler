-- uses: Text NumOpt Print Tabs
def isBlank (b : UInt8) : Bool := b == 32 || b == 9
/-- the blanks in front of `l`, from column `c` on, as far as a stop follows: they, the column behind them, and the rest -/
def run (s : List Nat) (c : Nat) : List UInt8 → List UInt8 × Nat × List UInt8
  | [] => ([], c, [])
  | b :: l =>
    match stopOf s c with
    | some n => if isBlank b then
        let r := run s (if b = 9 then n else c + 1) l
        (b :: r.1, r.2.1, r.2.2)
      else ([], c, b :: l)
    | none => ([], c, b :: l)
/-- tabs from column `c` to the last stop up to `d`, and spaces from there -/
def tabbed (s : List Nat) (c d : Nat) : List UInt8 :=
  match stopOf s c with
  | some n => if h : c < n ∧ n ≤ d then 9 :: tabbed s n d else List.replicate (d - c) 32
  | none => List.replicate (d - c) 32
termination_by d - c
/-- the blanks `r` from column `c` to `d`: as tabs and spaces; as they are, if no stop lies between, or for one single
space inside a line -/
def squeezed (s : List Nat) (c d : Nat) (start : Bool) (r : List UInt8) : List UInt8 :=
  if (∀ n, stopOf s c = some n → d < n) ∨ start = false ∧ r = [32] then r else tabbed s c d
/-- where blanks are changed: nowhere, inside a line, at its start -/
inductive Place | no | inside | start
deriving DecidableEq
theorem run_len (s : List Nat) (l : List UInt8) : ∀ c, (run s c l).2.2.length ≤ l.length := by
  induction l with
  | nil => intro c; simp [run]
  | cons b l ih =>
    intro c; rw [run]
    split
    · split
      · exact Nat.le_succ_of_le (ih _)
      · exact Nat.le_refl _
    · exact Nat.le_refl _
/-- `a`: anywhere, not only at the start of a line. 10 is a newline, 8 a backspace -/
def unexpanded (a : Bool) (s : List Nat) (c : Nat) (p : Place) : List UInt8 → List UInt8
  | [] => []
  | b :: l =>
    match stopOf s c with
    | some n =>
      if p ≠ .no ∧ isBlank b then
        let r := run s (if b = 9 then n else c + 1) l
        squeezed s c r.2.1 (p = .start) (b :: r.1) ++ unexpanded a s r.2.1 (if a then .inside else .no) r.2.2
      else b :: unexpanded a s (if b = 10 then 0 else if b = 8 then c - 1 else c + 1) (if b = 10 then .start else if a then .inside else .no) l
    | none => b :: unexpanded a s (if b = 10 then 0 else if b = 8 then c - 1 else c + 1) (if b = 10 then .start else if a then .inside else .no) l
termination_by l => l.length
decreasing_by
  · simp; exact Nat.lt_succ_of_le (run_len _ _ _)
  · simp
  · simp
/-- 116 is `t`, 97 `a`; -t means -a too -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [97] [116] [] args) with
  | none => (1, [])
  | some l => match (match valueOf 116 l with | none => some [8] | some a => tabsOf a) with
    | none => (1, [])
    | some s => (0, unexpanded (has 116 l || has 97 l) s 0 .start inp)
theorem blank_eq : ∀ b : UInt8, (b.toUInt64 == 32 || b.toUInt64 == 9) = isBlank b := allBytes (by decide)
def code : Place → UInt64 | .no => 0 | .inside => 1 | .start => 2
/-- the next stop as a number of the program -/
theorem stop_eq {x t p s} (h : Stops x t p s) (c : UInt64) (hc : c.toNat < 2 ^ 60) :
    match stopOf s c.toNat with
    | some n => stopAfter x t p c ≠ 0 ∧ (stopAfter x t p c).toNat = n ∧ c.toNat < n ∧ n ≤ c.toNat + 65536
    | none => stopAfter x t p c = 0 := by
  obtain ⟨s1, s2⟩ := stopAfter_eq h c hc
  cases q : stopOf s c.toNat with
  | none => rw [q] at s1; exact UInt64.toNat_inj.1 (by simpa using s1)
  | some n =>
    rw [q] at s1; simp only [Option.getD_some] at s1
    obtain ⟨d1, d2⟩ := s2 n q
    exact ⟨fun z => by rw [z] at s1; simp at s1; omega, s1, d1, d2⟩
/-- the two loops over a run of blanks -/
theorem blank_run {x t p s} (h : Stops x t p s) (l : List UInt8) : ∀ (n m : Nat) (i e c : UInt64), Seg x i e l → l.length ≤ n → l.length ≤ m → c.toNat + l.length * 65536 < 2 ^ 50 →
    ∃ j, blankEnd n x t p i e c = j ∧ Seg x i j (run s c.toNat l).1 ∧ Seg x j e (run s c.toNat l).2.2 ∧
      (blankCol m x t p i j c).toNat = (run s c.toNat l).2.1 ∧ c.toNat ≤ (run s c.toNat l).2.1 ∧ (run s c.toNat l).2.1 ≤ c.toNat + (run s c.toNat l).1.length * 65536 := by
  induction l with
  | nil =>
    intro n m i e c g _ _ _
    have z : blankEnd n x t p i e c = i := by cases n <;> simp [blankEnd, g.nil]
    have z2 : blankCol m x t p i i c = c := by cases m <;> simp [blankCol]
    have se : Seg x i i [] := Seg.none g.le.2.2 (by have := g.le; omega)
    exact ⟨i, z, se, g, by rw [z2]; rfl, by simp [run], by simp [run]⟩
  | cons b l ih =>
    intro n m i e c g hn hm hc
    obtain ⟨g1, g2, g3, g4⟩ := g.cons
    simp only [List.length_cons] at hc hn hm
    have se : Seg x i i [] := Seg.none g.le.2.2 (by have := g.le; omega)
    have st := stop_eq h c (by omega)
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        have stay : blankCol (m + 1) x t p i i c = c := by simp [blankCol]
        rw [blankEnd, g2, blank_eq]
        cases q : stopOf s c.toNat with
        | none =>
          rw [q] at st
          have e0 : run s c.toNat (b :: l) = ([], c.toNat, b :: l) := by rw [run, q]
          rw [e0]
          refine ⟨i, ?_, se, g, by rw [stay], Nat.le_refl _, by simp⟩
          split
          · simp [st]
          · rfl
        | some k =>
          rw [q] at st
          obtain ⟨nz, sk, k1, k2⟩ := st
          by_cases bl : isBlank b
          · have e0 : run s c.toNat (b :: l) = (b :: (run s (if b = 9 then k else c.toNat + 1) l).1, (run s (if b = 9 then k else c.toNat + 1) l).2.1, (run s (if b = 9 then k else c.toNat + 1) l).2.2) := by
              rw [run, q]; simp only [bl, if_true]
            have hv : (if b.toUInt64 == 9 then stopAfter x t p c else c + 1).toNat = if b = 9 then k else c.toNat + 1 := by
              by_cases b9 : b = 9
              · simp [b9, sk]
              · rw [if_neg (by simp [eqn, b9]), if_neg b9, num_succ c (by omega)]
            obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := ih n m (i + 1) e _ g3 (by omega) (by omega) (by rw [hv]; split <;> omega)
            rw [hv] at j2 j3 j4 j5 j6
            have one : Seg x i (i + 1) [b] := by
              obtain ⟨w, w1, w2⟩ := (show Seg x i e ([b] ++ l) from g).append
              have : w = i + 1 := UInt64.toNat_inj.1 (by have := w1.le; simp at this; omega)
              rwa [this] at w1
            have whole := one.join j2
            have below : i < j := by have := whole.le; rw [lt64]; simp at this; omega
            rw [e0]
            refine ⟨j, ?_, whole, j3, ?_, ?_, ?_⟩
            · rw [if_pos (by simp [g1, bl])]
              simp only []
              rw [if_neg (by simpa using nz)]; exact j1
            · rw [blankCol, if_pos below, g2]; exact j4
            · simp only []; by_cases b9 : b = 9 <;> simp only [b9, if_true, if_false] at j5 ⊢ <;> omega
            · simp only [List.length_cons]; by_cases b9 : b = 9 <;> simp only [b9, if_true, if_false] at j6 ⊢ <;> omega
          · have e0 : run s c.toNat (b :: l) = ([], c.toNat, b :: l) := by rw [run, q]; simp only [bl, Bool.false_eq_true, if_false]
            rw [e0, if_neg (by simp [bl])]
            exact ⟨i, rfl, se, g, by rw [stay], Nat.le_refl _, by simp⟩
theorem tabsTo_eq {x t p s} (h : Stops x t p s) (n : Nat) : ∀ (c d : UInt64) (o : List UInt8), c.toNat ≤ d.toNat → d.toNat - c.toNat < n → d.toNat < 2 ^ 59 →
    (∀ v : UInt64, c.toNat ≤ v.toNat → v.toNat ≤ d.toNat → d.toNat - v.toNat ≤ 65536 ∨ ∃ k, stopOf s v.toNat = some k ∧ k ≤ d.toNat) →
    tabsTo n x t p c d o = o ++ tabbed s c.toNat d.toNat := by
  induction n with
  | zero => intro c d o _ h; omega
  | succ n ih =>
    intro c d o hcd hn hd near
    have st := stop_eq h c (by omega)
    have rest : (∀ k, stopOf s c.toNat = some k → ¬ k ≤ d.toNat) → fill 65536 x (d - c) 32 o = o ++ List.replicate (d.toNat - c.toNat) 32 := by
      intro no
      have sub : (d - c).toNat = d.toNat - c.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hcd)
      have : d.toNat - c.toNat ≤ 65536 := by
        rcases near c (Nat.le_refl _) hcd with q | ⟨k, q1, q2⟩
        · exact q
        · exact absurd q2 (no k q1)
      rw [fill_eq _ x 32 _ _ (by rw [sub]; exact this), sub]; rfl
    rw [tabsTo, tabbed]
    cases q : stopOf s c.toNat with
    | none =>
      rw [q] at st; simp only [st, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
      exact rest (fun k e => by rw [q] at e; simp at e)
    | some k =>
      rw [q] at st
      obtain ⟨nz, sk, k1, k2⟩ := st
      have le : (stopAfter x t p c ≤ d) ↔ k ≤ d.toNat := by rw [UInt64.le_iff_toNat_le, sk]
      by_cases w : k ≤ d.toNat
      · simp only [dif_pos (⟨k1, w⟩ : c.toNat < k ∧ k ≤ d.toNat)]
        rw [if_pos (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by simpa using nz, le.2 w⟩),
          ih _ d _ (by rw [sk]; exact w) (by rw [sk]; omega) hd (fun v v1 v2 => near v (by rw [sk] at v1; omega) v2), sk]
        simp [put]
      · simp only [dif_neg (show ¬ (c.toNat < k ∧ k ≤ d.toNat) from fun z => w z.2)]
        rw [if_neg (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact fun z => w (le.1 z.2))]
        exact rest (fun k' e => by rw [q] at e; cases e; exact w)
theorem stop_last (s : List Nat) (v u n : Nat) (h : stopOf s v = none) (q : stopOf s u = some n) : n ≤ v := by
  unfold stopOf at h q
  split at h
  · simp at h
  · rename_i ne
    split at q
    · rename_i m; exact absurd rfl (ne m)
    · have := List.find?_eq_none.1 h n (List.mem_of_find?_eq_some q); simpa using this
/-- in a run of blanks, from every column on the way the end is less than 65536 away, or a stop lies before it -/
theorem near_run (s : List Nat) (good : ∀ v k, stopOf s v = some k → v < k ∧ k ≤ v + 65536) (l : List UInt8) : ∀ c v, c ≤ v → v ≤ (run s c l).2.1 →
    (run s c l).2.1 - v ≤ 65536 ∨ ∃ k, stopOf s v = some k ∧ k ≤ (run s c l).2.1 := by
  have last : ∀ (l : List UInt8) (c v : Nat), stopOf s v = none → c ≤ v → (run s c l).2.1 ≤ v := by
    intro l
    induction l with
    | nil => intro c v _ h; exact h
    | cons b l ih =>
      intro c v no h
      rw [run]
      cases q : stopOf s c with
      | none => exact h
      | some n =>
        simp only []
        split
        · have := good c n q
          have := stop_last s v c n no q
          exact ih _ v no (by split <;> omega)
        · exact h
  intro c v hc hv
  cases q : stopOf s v with
  | none => have := last l c v q hc; exact .inl (by omega)
  | some k =>
    have := good v k q
    by_cases w : k ≤ (run s c l).2.1
    · exact .inr ⟨k, rfl, w⟩
    · exact .inl (by omega)
theorem go_eq (a : Bool) {x t p s} (h : Stops x t p s) (N : Nat) : ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (i e c : UInt64) (q : Place) (o : List UInt8), Seg x i e l → l.length ≤ n → c.toNat + l.length * 65536 < 2 ^ 50 →
    go n x t p (if a then 1 else 0) i e c (code q) o = o ++ unexpanded a s c.toNat q l := by
  have hcode : (if a then 1 else 0 : UInt64) = code (if a then .inside else .no) := by cases a <;> rfl
  induction N with
  | zero =>
    intro l hl n i e c q o g _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases n <;> simp [go, g.nil, unexpanded]
  | succ N ih =>
    intro l hl n i e c q o g hn hc
    match l with
    | [] => cases n <;> simp [go, g.nil, unexpanded]
    | b :: l =>
      obtain ⟨g1, g2, g3, _⟩ := g.cons
      simp only [List.length_cons] at hc hn hl
      cases n with
      | zero => omega
      | succ n =>
        have hp : (code q != 0) = decide (q ≠ .no) := by cases q <;> rfl
        have st := stop_eq h c (by omega)
        -- a byte that is copied
        have copied : go n x t p (if a then 1 else 0) (i + 1) e (if b.toUInt64 == 10 then 0 else if b.toUInt64 == 8 then (if c == 0 then 0 else c - 1) else c + 1) (if b.toUInt64 == 10 then 2 else if a then 1 else 0) (put o b.toUInt64)
            = o ++ b :: unexpanded a s (if b = 10 then 0 else if b = 8 then c.toNat - 1 else c.toNat + 1) (if b = 10 then .start else if a then .inside else .no) l := by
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
          rw [hw, ih l (by omega) n _ e _ _ _ g3 (by omega) (by rw [hv]; split <;> (try split) <;> omega), hv]; simp [put]
        rw [go, if_pos g1, unexpanded]; simp only [g2, blank_eq, hp]
        cases qs : stopOf s c.toNat with
        | none =>
          rw [qs] at st
          simp only [st, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, if_false]; exact copied
        | some k =>
          rw [qs] at st
          obtain ⟨nz, sk, k1, k2⟩ := st
          simp only []
          by_cases w : q ≠ .no ∧ isBlank b
          · have nzb : (stopAfter x t p c != 0) = true := by simpa using nz
            rw [if_pos (by rw [nzb, decide_eq_true w.1, w.2]; rfl), if_pos w]
            -- the first blank is part of the run
            have e0 : run s c.toNat (b :: l) = (b :: (run s (if b = 9 then k else c.toNat + 1) l).1, (run s (if b = 9 then k else c.toNat + 1) l).2.1, (run s (if b = 9 then k else c.toNat + 1) l).2.2) := by
              rw [run, qs]; simp only [w.2, if_true]
            obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := blank_run h (b :: l) (len' x) (len' x) i e c g g.fuel g.fuel (by simp only [List.length_cons]; omega)
            have good : ∀ v k, stopOf s v = some k → v < 2 ^ 59 → v < k ∧ k ≤ v + 65536 := by
              intro v k q hv
              have e1 : (UInt64.ofNat v).toNat = v := by rw [UInt64.toNat_ofNat']; omega
              have := stop_eq h (UInt64.ofNat v) (by rw [e1]; omega)
              rw [e1, q] at this; exact ⟨this.2.2.1, this.2.2.2⟩
            have good' : ∀ v k, stopOf s v = some k → v < k ∧ k ≤ v + 65536 := by
              intro v k q
              rcases h with ⟨m, rfl, _, m0, m1⟩ | ⟨_, _, one, le, _⟩
              · simp only [stopOf, Option.some.injEq] at q
                have := Nat.mod_lt v m0; omega
              · have : stopOf s v = s.find? fun u => v < u := by
                  unfold stopOf; split
                  · rename_i n; simp at one
                  · rfl
                rw [this] at q
                have a1 : v < k := by simpa using List.find?_some q
                exact ⟨a1, by have := le k (List.mem_of_find?_eq_some q); omega⟩
            have near := near_run s good' (b :: l)
            have rl := run_len s l (if b = 9 then k else c.toNat + 1)
            have sr : (b :: l).length = (run s c.toNat (b :: l)).1.length + (run s c.toNat (b :: l)).2.2.length := by
              have a1 := j2.le; have a2 := j3.le; have a3 := g.le; omega
            rw [j1]
            rw [e0] at j2 j3 j4 j5 j6 sr
            simp only [] at j2 j3 j4 j5 j6 sr ⊢
            generalize run s (if b = 9 then k else c.toNat + 1) l = r at e0 j2 j3 j4 j5 j6 sr rl ⊢
            obtain ⟨r1, d, r3⟩ := r
            simp only [] at j2 j3 j4 j5 j6 sr rl ⊢
            generalize dv : blankCol (len' x) x t p i j c = dd at j4 ⊢
            simp only [List.length_cons] at sr j6
            have dbound : d < 2 ^ 59 := by omega
            have blks : blanks x t p (code q) i j c dd o = o ++ squeezed s c.toNat d (q = .start) (b :: r1) := by
              have e2 : (code q != 2) = !decide (q = .start) := by cases q <;> rfl
              have e3 : ((j == i + 1) && (rd x i == 32)) = decide (b :: r1 = [32]) := by
                obtain ⟨_, h2, h3, _⟩ := j2.cons
                have := h3.empty_iff'
                rw [Bool.eq_iff_iff]; simp [this, h2, eqn, and_comm]
              have nzb : (stopAfter x t p c == 0) = false := by simpa using nz
              have lt : (dd < stopAfter x t p c) ↔ d < k := by rw [lt64, j4, sk]
              have cond : (∀ n, stopOf s c.toNat = some n → d < n) ↔ d < k := by rw [qs]; simp
              rw [blanks, squeezed]
              simp only [nzb, Bool.false_or, e2, Bool.and_assoc, e3, cond]
              by_cases z : d < k ∨ (q = .start) = False ∧ b :: r1 = [32]
              · rw [if_pos (by simpa [lt] using z), if_pos (by simpa using z), copy_all j2]
              · rw [if_neg (by simpa [lt] using z), if_neg (by simpa using z)]
                have f : d - c.toNat < 1125899906842624 := by omega
                rw [tabsTo_eq h 1125899906842624 c dd o (by rw [j4]; exact j5) (by rw [j4]; exact f) (by rw [j4]; exact dbound), j4]
                intro v v1 v2
                rw [j4] at v2 ⊢
                have := near c.toNat v.toNat v1
                rw [e0] at this
                exact this v2
            rw [blks]
            simp only [hcode] at ih ⊢
            rw [ih r3 (by omega) n j e dd _ _ j3 (by omega) (by rw [j4]; omega), j4, List.append_assoc]
          · rw [if_neg (fun z => w (by rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z; exact z.1)), if_neg w]; exact copied
theorem unexpand_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have ops := fun q => opt_eq (f := 0x61) (w := 0x74) (F := [97]) (W := [116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have op := ops 116
  have hi := stdin_at hf h
  have hb := (block_at h).1
  have hx := h.size
  generalize block args fs inp = x at *
  rw [m, spec]
  rcases op.start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, h2⟩
  · rw [ho] at op ops ⊢
    have f1 : (if (optOf x 0x61 0x74 116).val != 0 || (optOf x 0x61 0x74 97).val != 0 then 1 else 0 : UInt64) = if has 116 l || has 97 l then 1 else 0 := by
      have g1 := op.given; have g2 := (ops 97).given
      simp only [show UInt8.toUInt64 116 = 116 from rfl, show UInt8.toUInt64 97 = 97 from rfl] at g1 g2
      unfold has; cases v1 : valueOf 116 l <;> cases v2 : valueOf 97 l <;> simp only [v1, v2, reduceCtorEq, iff_true, iff_false] at g1 g2 <;> simp [g1, g2]
    simp only [show UInt8.toUInt64 116 = 116 from rfl] at h1
    have run : ∀ (v : UInt64) (s : List Nat), Stops x (single x v) v s → go (len' x) x (single x v) v (if has 116 l || has 97 l then 1 else 0) (argsEnd x) (len x) 0 2 (put [] 0) = 0 :: unexpanded (has 116 l || has 97 l) s 0 .start inp := by
      intro v s st
      rw [show (2 : UInt64) = code .start from rfl, go_eq _ st _ inp (Nat.le_refl _) _ _ _ 0 _ _ hi hi.fuel (by have := hi.le; simp; omega)]; rfl
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, if_false, only, f1]
    cases hv : valueOf 116 l with
    | none =>
      have z : (optOf x 0x61 0x74 116).val = 0 := by simpa using (op.given.2 hv)
      simp only [z, beq_self_eq_true, if_true]
      rw [if_neg (by decide)]
      exact run 0 [8] (stops_none x)
    | some a =>
      obtain ⟨z1, z2, j, z3, z4⟩ := op.value hv (by decide)
      simp only [show UInt8.toUInt64 116 = 116 from rfl] at z1 z3
      generalize (optOf x 0x61 0x74 116).val = v at *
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
