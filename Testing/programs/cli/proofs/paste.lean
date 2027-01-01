-- uses: Text Opts Files Cell
/-- the character behind a backslash: 110 `n`, 116 `t`, 48 `0` (nothing at all), 98 `b`, 102 `f`, 114 `r`, 118 `v`; every other is itself -/
def escaped (c : UInt8) : List UInt8 :=
  if c = 110 then [10] else if c = 116 then [9] else if c = 48 then [] else if c = 98 then [8] else if c = 102 then [12] else if c = 114 then [13] else if c = 118 then [11] else [c]
/-- the separators in LIST; `none` if a backslash is the last character -/
def seps : List UInt8 → Option (List (List UInt8))
  | [] => some []
  | [92] => none
  | 92 :: c :: t => (seps t).map (escaped c :: ·)
  | c :: t => (seps t).map ([c] :: ·)
/-- the lines of one text with the separators `ds` between them, and `D` again and again after those -/
def chain (D : List (List UInt8)) : List (List UInt8) → List (List UInt8) → List UInt8
  | _, [] => []
  | _, [a] => a
  | ds, a :: b :: t => a ++ ds.headD [] ++ chain D (if ds.tail = [] then D else ds.tail) (b :: t)
/-- what the columns still hold: the lines of a file, or `none` for `-`, which takes from the lines of stdin -/
def colsOf (ops files : List (List UInt8)) : List (Option (List (List UInt8))) := List.zipWith (fun a f => if a = [45] then none else some (lines f)) ops files
/-- the file of the first `-` holds all of stdin (the launcher; what stands for a later `-` is not looked at) -/
def stdOf (ops files : List (List UInt8)) : List (List UInt8) := lines ((((ops.zip files).find? (·.1 = [45])).map (·.2)).getD [])
/-- one line from each column: the fields, what the columns hold then, and what stdin holds then -/
def take1 : List (Option (List (List UInt8))) → List (List UInt8) → List (List UInt8) × List (Option (List (List UInt8))) × List (List UInt8)
  | [], std => ([], [], std)
  | none :: t, std => let r := take1 t std.tail; (std.headD [] :: r.1, none :: r.2.1, r.2.2)
  | some l :: t, std => let r := take1 t std; (l.headD [] :: r.1, some l.tail :: r.2.1, r.2.2)
/-- has a column a line left? -/
def more (cols : List (Option (List (List UInt8)))) (std : List (List UInt8)) : Bool := cols.any fun c => match c with | some l => !l.isEmpty | none => !std.isEmpty
def weight (cols : List (Option (List (List UInt8)))) (std : List (List UInt8)) : Nat := (cols.map fun c => (c.getD []).length).sum + std.length
theorem take1_le (cols) : ∀ std, weight (take1 cols std).2.1 (take1 cols std).2.2 ≤ weight cols std := by
  induction cols with
  | nil => intro std; exact Nat.le_refl _
  | cons c t ih =>
    intro std
    cases c with
    | none => have := ih std.tail; simp only [take1, weight, List.map_cons, List.sum_cons, Option.getD_none, List.length_nil, List.length_tail] at this ⊢; omega
    | some l => have := ih std; simp only [take1, weight, List.map_cons, List.sum_cons, Option.getD_some, List.length_tail] at this ⊢; omega
theorem take1_less (cols) : ∀ std, more cols std = true → weight (take1 cols std).2.1 (take1 cols std).2.2 < weight cols std := by
  induction cols with
  | nil => intro std h; simp [more] at h
  | cons c t ih =>
    intro std h
    cases c with
    | none =>
      have le := take1_le t std.tail
      by_cases q : std = []
      · have m : more t std.tail = true := by subst q; simpa [more] using h
        have := ih std.tail m
        simp only [take1, weight, List.map_cons, List.sum_cons, Option.getD_none, List.length_nil, List.length_tail] at this ⊢; omega
      · have := List.length_pos_iff.2 q
        simp only [take1, weight, List.map_cons, List.sum_cons, Option.getD_none, List.length_nil, List.length_tail] at le ⊢; omega
    | some l =>
      have le := take1_le t std
      by_cases q : l = []
      · have m : more t std = true := by subst q; simpa [more] using h
        have := ih std m
        simp only [take1, weight, List.map_cons, List.sum_cons, Option.getD_some, List.length_tail] at this ⊢; omega
      · have := List.length_pos_iff.2 q
        simp only [take1, weight, List.map_cons, List.sum_cons, Option.getD_some, List.length_tail] at le ⊢; omega
/-- the lines, side by side, as long as a column has one -/
def sides (D : List (List UInt8)) (cols : List (Option (List (List UInt8)))) (std : List (List UInt8)) : List UInt8 :=
  if h : more cols std = true then chain D D (take1 cols std).1 ++ [10] ++ sides D (take1 cols std).2.1 (take1 cols std).2.2 else []
termination_by weight cols std
decreasing_by exact take1_less cols std h
/-- 115 is `s`, 100 `d`; without -d it is a tab. One operand or more, a file for each; 45 is `-` -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [115] [100] [] args with
  | some (l, a :: ops) =>
    match seps ((valueOf 100 l).getD [9]) with
    | none => (1, [])
    | some D => (0, if has 115 l then files.flatMap (fun f => chain D D (lines f) ++ [10]) else sides D (colsOf (a :: ops) files) (stdOf (a :: ops) files))
  | _ => (1, [])
/-- `sep` behind a backslash -/
def esc (c : UInt64) : UInt64 := if c == 110 then 10 else if c == 116 then 9 else if c == 48 then 256 else if c == 92 then 92 else if c == 98 then 8 else if c == 102 then 12 else if c == 114 then 13 else if c == 118 then 11 else c
theorem putSep_eq (x : List UInt8) (c : UInt64) (o : List UInt8) : putSep x c o = o ++ if c < 256 then [c.toUInt8] else [] := by unfold putSep; split <;> simp [put]
theorem esc_eq : ∀ c : UInt8, (if esc c.toUInt64 < 256 then [(esc c.toUInt64).toUInt8] else []) = escaped c := allBytes (by decide)
theorem plain_eq : ∀ c : UInt8, (if c.toUInt64 < 256 then [c.toUInt64.toUInt8] else []) = [c] := allBytes (by decide)
/-- the first separator, and where the next one is -/
theorem sep_eq {x p i j u} (hu : u ≠ []) (h0 : 0 ∉ u) (h : Seg x i j u) (hj : rd x j = 0) {ds} (hs : seps u = some ds) :
    ∃ d ds' k u', ds = d :: ds' ∧ (∀ o, putSep x (sep x i) o = o ++ d) ∧ next x p i = (if u' = [] then p else k) ∧ 0 ∉ u' ∧ Seg x k j u' ∧ seps u' = some ds' ∧ u'.length < u.length := by
  have stop : ∀ (k : UInt64) (u' : List UInt8), 0 ∉ u' → Seg x k j u' → (rd x k == 0) = decide (u' = []) := by
    intro k u' h0 h; cases u' with
    | nil => rw [h.nil_eq, hj]; rfl
    | cons b u' => rw [h.cons.2.1]; simp at h0; simp [zero8, Ne.symm h0.1]
  match u, hu with
  | c :: t, _ =>
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at h0
    by_cases hc : c = 92
    · subst hc
      cases t with
      | nil => simp [seps] at hs
      | cons b t =>
        simp only [seps, Option.map_eq_some_iff] at hs
        obtain ⟨ds', s1, s2⟩ := hs
        obtain ⟨k1, k2, k3, _⟩ := g3.cons
        have h1 : 0 ∉ t := by have := h0.2; simp at this; exact this.2
        have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
        rw [e2] at k3
        refine ⟨escaped b, ds', i + 2, t, s2.symm, fun o => ?_, ?_, h1, k3, s1, by simp; omega⟩
        · rw [putSep_eq, ← esc_eq]; simp [sep, g2, k2, esc]
        · simp only [next, g2, beq_self_eq_true, if_true, show (UInt8.toUInt64 92 == 92) = true from rfl, stop _ _ h1 k3, decide_eq_true_eq]
    · have hs : (seps t).map ([c] :: ·) = some ds := by rw [← hs, seps]; intro q; exact absurd q hc; intro _ _ q; exact absurd q hc
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨ds', s1, s2⟩ := hs
      have hb : (c.toUInt64 == 92) = false := by simp [eqn, hc]
      refine ⟨[c], ds', i + 1, t, s2.symm, fun o => ?_, ?_, h0.2, g3, s1, by simp⟩
      · rw [putSep_eq, show sep x i = c.toUInt64 by rw [sep, g2, if_pos (by simp [eqn, hc])], plain_eq]
      · simp only [next, g2, hb, Bool.false_eq_true, if_false, stop _ _ h0.2 g3, decide_eq_true_eq]
theorem badList_eq (n : Nat) : ∀ (x : List UInt8) (i j : UInt64) (u : List UInt8), 0 ∉ u → Seg x i j u → rd x j = 0 → u.length ≤ n → (badList n x i == 1) = decide (seps u = none) := by
  induction n with
  | zero => intro x i j u _ h _ hn; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)]; rfl
  | succ n ih =>
    intro x i j u h0 h hj hn
    match u with
    | [] => rw [badList, h.nil_eq, hj]; rfl
    | c :: t =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      simp only [List.mem_cons, not_or] at h0; simp only [List.length_cons] at hn
      rw [badList, g2, if_neg (by simp [zero8, Ne.symm h0.1])]
      by_cases hc : c = 92
      · subst hc; rw [if_neg (by decide)]
        cases t with
        | nil => rw [g3.nil_eq, hj]; rfl
        | cons b t =>
          obtain ⟨k1, k2, k3, _⟩ := g3.cons
          have h1 := h0.2; simp only [List.mem_cons, not_or] at h1; simp only [List.length_cons] at hn
          have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
          rw [e2] at k3
          rw [k2, if_neg (by simp [zero8, Ne.symm h1.1]), ih x _ j t h1.2 k3 hj (by omega)]; simp [seps]
      · rw [if_pos (by simp [eqn, hc]), ih x _ j t h0.2 g3 hj (by omega), seps]
        · simp
        · intro q; exact absurd q hc
        · intro _ _ q; exact absurd q hc
/-- three numbers for each operand: the column whose place is used, the place and the end -/
def flat (L : List (Nat × UInt64 × UInt64)) : Buf := L.flatMap fun t => [(3 * t.1).toUInt64, t.2.1, t.2.2]
theorem flat_length (L) : (flat L).length = 3 * L.length := by
  induction L with
  | nil => rfl
  | cons t L ih => simp [flat] at ih ⊢; omega
theorem flat_append (A B) : flat (A ++ B) = flat A ++ flat B := by simp [flat]
theorem flat_split (L) (k : Nat) (h : k < L.length) : flat L = flat (L.take k) ++ (3 * (L[k]).1).toUInt64 :: (L[k]).2.1 :: (L[k]).2.2 :: flat (L.drop (k + 1)) := by
  have : L = L.take k ++ L[k] :: L.drop (k + 1) := by rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  conv => lhs; rw [this]
  rw [flat_append]; rfl
theorem num (k : Nat) (h : k < 2 ^ 63) : (k.toUInt64).toNat = k := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem flat_get (L) (k : Nat) (h : k < L.length) (hl : L.length ≤ 255) (w : UInt64) (hw : w.toNat = 3 * k) :
    bget (flat L) w = (3 * (L[k]).1).toUInt64 ∧ bget (flat L) (w + 1) = (L[k]).2.1 ∧ bget (flat L) (w + 2) = (L[k]).2.2 := by
  have tl : (flat (L.take k)).length = 3 * k := by rw [flat_length, List.length_take]; omega
  have e1 : (w + 1).toNat = 3 * k + 1 := by rw [add_nat _ _ (by simp [hw]; omega), hw]; rfl
  have e2 : (w + 2).toNat = 3 * k + 2 := by rw [add_nat _ _ (by simp [hw]; omega), hw]; rfl
  have s := flat_split L k h
  refine ⟨bget_at _ _ _ s (by rw [hw, tl]), ?_, ?_⟩
  · exact bget_at (flat (L.take k) ++ [(3 * (L[k]).1).toUInt64]) (L[k]).2.1 ((L[k]).2.2 :: flat (L.drop (k + 1))) (by rw [flat_split L k h]; simp) (by rw [e1]; simp [tl])
  · exact bget_at (flat (L.take k) ++ [(3 * (L[k]).1).toUInt64, (L[k]).2.1]) (L[k]).2.2 (flat (L.drop (k + 1))) (by rw [flat_split L k h]; simp) (by rw [e2]; simp [tl])
theorem flat_set (L) (k : Nat) (h : k < L.length) (hl : L.length ≤ 255) (w v : UInt64) (hw : w.toNat = 3 * k) :
    bset (flat L) (w + 1) v = flat (L.set k ((L[k]).1, v, (L[k]).2.2)) := by
  have tl : (flat (L.take k)).length = 3 * k := by rw [flat_length, List.length_take]; omega
  have e1 : (w + 1).toNat = 3 * k + 1 := by rw [add_nat _ _ (by simp [hw]; omega), hw]; rfl
  rw [bset_at (flat (L.take k) ++ [(3 * (L[k]).1).toUInt64]) (L[k]).2.1 ((L[k]).2.2 :: flat (L.drop (k + 1))) v (by rw [flat_split L k h]; simp) (by rw [e1]; simp [tl])]
  rw [List.set_eq_take_append_cons_drop, if_pos h, flat_append]; simp [flat]
/-- the state: `cols` is what the columns hold, `std` what stdin holds; `k0` is the column of the first `-` -/
structure State (x : List UInt8) (k0 : Nat) (L : List (Nat × UInt64 × UInt64)) (cols : List (Option (List (List UInt8)))) (std : List (List UInt8)) : Prop where
  len : L.length = cols.length
  few : L.length ≤ 255
  file : ∀ (k : Nat) (h : k < L.length) l, cols[k]? = some (some l) → (L[k]).1 = k ∧ ∃ c, lines c = l ∧ Seg x (L[k]).2.1 (L[k]).2.2 c
  dash : ∀ (k : Nat) (h : k < L.length), cols[k]? = some none → (L[k]).1 = k0 ∧ ∃ h0 : k0 < L.length, cols[k0]? = some none ∧ ∃ c, lines c = std ∧ Seg x (L[k0]).2.1 (L[k0]).2.2 c
theorem lt_iff_lines {x i e c} (h : Seg x i e c) : (i < e) ↔ lines c ≠ [] := by
  constructor
  · intro q
    exact lines_ne fun r => by subst r; exact h.nil q
  · intro q; exact h.pos fun r => q (by rw [r, lines_nil])
theorem left_eq {x k0 L cols std} (s : State x k0 L cols std) : ∀ (r : Nat) (k : Nat) (n : Nat) (w : UInt64), L.length - k = r → k ≤ L.length → r ≤ n → w.toNat = 3 * k →
    left n x w (flat L) = if more (cols.drop k) std then 1 else 0 := by
  intro r
  induction r with
  | zero =>
    intro k n w hr hk _ hw
    have kl : k = L.length := by omega
    have z : cols.drop k = [] := List.drop_eq_nil_of_le (by rw [← s.len]; omega)
    have sz : (bsize (flat L)).toNat = 3 * L.length := by rw [size_at _ (by rw [flat_length]; have := s.few; omega), flat_length]
    rw [z]
    cases n with
    | zero => rfl
    | succ n => rw [left, if_neg (by rw [lt64, sz, hw]; omega)]; rfl
  | succ r ih =>
    intro k n w hr hk hn hw
    have kl : k < L.length := by omega
    have kc : k < cols.length := by rw [← s.len]; exact kl
    have few := s.few
    cases n with
    | zero => omega
    | succ n =>
      have sz : (bsize (flat L)).toNat = 3 * L.length := by rw [size_at _ (by rw [flat_length]; omega), flat_length]
      have e3 : (w + 3).toNat = 3 * (k + 1) := by rw [add_nat _ _ (by simp [hw]; omega), hw]; simp; omega
      have rest := ih (k + 1) n (w + 3) (by omega) (by omega) (by omega) e3
      have dr : cols.drop k = cols[k] :: cols.drop (k + 1) := List.drop_eq_getElem_cons kc
      -- the column whose place is looked at
      obtain ⟨j, jl, jw, c, hc, sg, cm⟩ : ∃ j, ∃ jl : j < L.length, (L[k]).1 = j ∧ ∃ c, Seg x (L[j]).2.1 (L[j]).2.2 c ∧ Seg x (L[j]).2.1 (L[j]).2.2 c ∧
          ((match cols[k] with | some l => !l.isEmpty | none => !std.isEmpty) = !(lines c).isEmpty) := by
        cases q : cols[k] with
        | none =>
          obtain ⟨a, h0, _, c, c1, c2⟩ := s.dash k kl (by rw [List.getElem?_eq_getElem kc, q])
          exact ⟨k0, h0, a, c, c2, c2, by simp [c1]⟩
        | some l =>
          obtain ⟨a, c, c1, c2⟩ := s.file k kl l (by rw [List.getElem?_eq_getElem kc, q])
          exact ⟨k, kl, a, c, c2, c2, by simp [c1]⟩
      have g := (flat_get L k kl few w hw).1
      rw [jw] at g
      have wj : ((3 * j).toUInt64).toNat = 3 * j := num _ (by omega)
      have gj := flat_get L j jl few _ wj
      rw [left, if_pos (by rw [lt64, sz, hw]; omega)]
      simp only [g, gj.2.1, gj.2.2]
      rw [dr, more, List.any_cons, cm]
      by_cases q : lines c = []
      · rw [if_neg (fun r => (lt_iff_lines sg).1 r q), rest]; simp [q, more]
      · rw [if_pos ((lt_iff_lines sg).2 q)]
        have : (lines c).isEmpty = false := by simpa using q
        simp [this]
/-- one line, and what is behind it -/
theorem take_line {x i e c} (h : Seg x i e c) : Seg x i (lineEnd (len' x) x i e) ((lines c).headD []) ∧ ∃ c', lines c' = (lines c).tail ∧ Seg x (nextLine (lineEnd (len' x) x i e) e) e c' := by
  by_cases q : c = []
  · subst q; cases h.nil_eq
    rw [(lineEnd_iff h).2 (by simp), nextLine, if_neg (by simp [lt64])]
    exact ⟨by simpa [lines_nil] using h, [], rfl, h⟩
  · obtain ⟨a, b, h1, _, _, h4, h5, _⟩ := line_step h q
    rw [h1]; exact ⟨h4, b, rfl, h5⟩
/-- the step of one column -/
theorem column {x k0 L cols std} (s : State x k0 L cols std) (k : Nat) (kl : k < L.length) (w : UInt64) (hw : w.toNat = 3 * k) (o : List UInt8) :
    ∃ L' f col std', State x k0 L' (cols.set k col) std' ∧
      copy (len' x) x (bget (flat L) (bget (flat L) w + 1)) (lineEnd (len' x) x (bget (flat L) (bget (flat L) w + 1)) (bget (flat L) (bget (flat L) w + 2))) o = o ++ f ∧
      bset (flat L) (bget (flat L) w + 1) (nextLine (lineEnd (len' x) x (bget (flat L) (bget (flat L) w + 1)) (bget (flat L) (bget (flat L) w + 2))) (bget (flat L) (bget (flat L) w + 2))) = flat L' ∧
      (∀ t, take1 (cols.drop k) std = (f :: (take1 (cols.drop (k + 1)) std').1, col :: (take1 (cols.drop (k + 1)) std').2.1, (take1 (cols.drop (k + 1)) std').2.2) ∨ t = 0) := by
  have kc : k < cols.length := by rw [← s.len]; exact kl
  have few := s.few
  have dr : cols.drop k = cols[k] :: cols.drop (k + 1) := List.drop_eq_getElem_cons kc
  have g := (flat_get L k kl few w hw).1
  cases q : cols[k] with
  | some l =>
    obtain ⟨a, c, c1, c2⟩ := s.file k kl l (by rw [List.getElem?_eq_getElem kc, q])
    rw [a] at g
    have wj : ((3 * k).toUInt64).toNat = 3 * k := num _ (by omega)
    have gj := flat_get L k kl few _ wj
    obtain ⟨t1, c', t2, t3⟩ := take_line c2
    refine ⟨L.set k ((L[k]).1, nextLine (lineEnd (len' x) x (L[k]).2.1 (L[k]).2.2) (L[k]).2.2, (L[k]).2.2), (lines c).headD [], some l.tail, std, ?_, ?_, ?_, fun _ => .inl ?_⟩
    · refine ⟨by simp [s.len], by simpa using few, fun j jl m hm => ?_, fun j jl hm => ?_⟩
      · have jl' : j < L.length := by simpa using jl
        by_cases e : k = j
        · subst e
          rw [List.getElem?_set_self kc] at hm
          simp only [Option.some.injEq] at hm
          simp only [List.getElem_set_self]
          exact ⟨a, c', by rw [t2, c1, hm], t3⟩
        · rw [List.getElem?_set_ne e] at hm
          simp only [List.getElem_set_ne e]
          exact s.file j jl' m hm
      · have jl' : j < L.length := by simpa using jl
        have e : k ≠ j := by
          intro e; subst e; rw [List.getElem?_set_self kc] at hm; simp at hm
        rw [List.getElem?_set_ne e] at hm
        obtain ⟨b, h0, h1, c0, d1, d2⟩ := s.dash j jl' hm
        have e0 : k ≠ k0 := by intro r; rw [← r, List.getElem?_eq_getElem kc, q] at h1; simp at h1
        simp only [List.getElem_set_ne e]
        refine ⟨b, by simpa using h0, by rw [List.getElem?_set_ne e0]; exact h1, c0, d1, ?_⟩
        simp only [List.getElem_set_ne e0]; exact d2
    · rw [g, gj.2.1, gj.2.2, copy_all t1]
    · rw [g, gj.2.1, gj.2.2, flat_set L k kl few _ _ wj]
    · rw [dr, q, take1, c1]
  | none =>
    obtain ⟨a, h0, h1, c, c1, c2⟩ := s.dash k kl (by rw [List.getElem?_eq_getElem kc, q])
    rw [a] at g
    have wj : ((3 * k0).toUInt64).toNat = 3 * k0 := num _ (by omega)
    have gj := flat_get L k0 h0 few _ wj
    obtain ⟨t1, c', t2, t3⟩ := take_line c2
    have same : cols.set k none = cols := by rw [← q]; exact List.set_getElem_self kc
    refine ⟨L.set k0 ((L[k0]).1, nextLine (lineEnd (len' x) x (L[k0]).2.1 (L[k0]).2.2) (L[k0]).2.2, (L[k0]).2.2), (lines c).headD [], none, std.tail, ?_, ?_, ?_, fun _ => .inl ?_⟩
    · rw [same]
      refine ⟨by simp [s.len], by simpa using few, fun j jl m hm => ?_, fun j jl hm => ?_⟩
      · have jl' : j < L.length := by simpa using jl
        have e : k0 ≠ j := by intro r; rw [← r, h1] at hm; simp at hm
        simp only [List.getElem_set_ne e]
        exact s.file j jl' m hm
      · have jl' : j < L.length := by simpa using jl
        obtain ⟨b, _, _, _⟩ := s.dash j jl' hm
        have b' : (((L.set k0 ((L[k0]).1, nextLine (lineEnd (len' x) x (L[k0]).2.1 (L[k0]).2.2) (L[k0]).2.2, (L[k0]).2.2))[j]'jl).1) = k0 := by
          by_cases e : k0 = j
          · subst e; simp only [List.getElem_set_self]; exact b
          · simp only [List.getElem_set_ne e]; exact b
        refine ⟨b', by simpa using h0, h1, c', by rw [t2, c1], ?_⟩
        simp only [List.getElem_set_self]; exact t3
    · rw [g, gj.2.1, gj.2.2, copy_all t1]
    · rw [g, gj.2.1, gj.2.2, flat_set L k0 h0 few _ _ wj]
    · rw [dr, q, take1, c1]
/-- q is a place in LIST with the separators `ds` from there on; or it is 0 and there is one separator, `c` -/
def At (x : List UInt8) (c p : UInt64) (D : List (List UInt8)) (q : UInt64) (ds : List (List UInt8)) : Prop :=
  (p = 0 ∧ q = 0 ∧ D.tail = [] ∧ ds = D ∧ ∀ o, putSep x c o = o ++ D.headD []) ∨ (p ≠ 0 ∧ q ≠ 0 ∧ ∃ j u, u ≠ [] ∧ 0 ∉ u ∧ Seg x q j u ∧ rd x j = 0 ∧ seps u = some ds)
theorem serial_eq (x : List UInt8) (c p : UInt64) (D : List (List UInt8)) (hp : At x c p D p D) (n : Nat) : ∀ (q i e : UInt64) (ds : List (List UInt8)) (l o : List UInt8), At x c p D q ds → Seg x i e l → l.length < n →
    serial n x c p q i e o = o ++ chain D ds (lines l) ++ [10] := by
  induction n with
  | zero => intro q i e ds l o _ _ h; omega
  | succ n ih =>
    intro q i e ds l o hq h hn
    rw [serial]
    by_cases hl : l = []
    · subst hl; cases h.nil_eq
      rw [(lineEnd_iff h).2 (by simp), nextLine, if_neg (by simp [lt64])]
      simp [lt64, copy_all h, lines_nil, chain, put]
    · obtain ⟨a, b, h1, _, h3, h4, h5, _⟩ := line_step h hl
      by_cases hb : b = []
      · subst hb; simp only [h5.nil, if_false, copy_all h4, h1, lines_nil, chain, put_eq]; rfl
      · obtain ⟨a', t, hl2⟩ := List.exists_cons_of_ne_nil (lines_ne hb)
        simp only [h5.pos hb, if_true, copy_all h4, h1, beq_iff_eq]
        rcases hq with ⟨p0, q0, d2, d3, d1⟩ | ⟨p0, q0, j, u, u1, u2, u3, u4, u5⟩
        · rw [if_pos q0, d1, ih q _ e ds b _ (.inl ⟨p0, q0, d2, d3, d1⟩) h5 (by omega), hl2]
          subst d3; simp [chain, d2]
        · rw [if_neg q0]
          obtain ⟨d, ds', k, u', v1, v2, v3, v4, v5, v6, v7⟩ := sep_eq (p := p) u1 u2 u3 u4 u5
          have hu : u' = [] ↔ ds' = [] := by
            constructor
            · intro r; subst r; simpa [seps] using v6
            · intro r; subst r
              cases u' with
              | nil => rfl
              | cons b u' => obtain ⟨_, _, _, _, w, _⟩ := sep_eq (p := p) (by simp) v4 v5 u4 v6; simp at w
          rw [v2, v3, hl2]; subst v1; simp only [chain, List.headD_cons, List.tail_cons]
          by_cases hu' : u' = []
          · simp only [hu.1 hu', hu', if_true]; rw [ih p _ e D b _ hp h5 (by omega), hl2]; simp
          · have kn : k ≠ 0 := by
              refine ne_zero_of_seg v5 ?_
              have l1 := v5.le; have l2 := u3.le
              have : 0 < q.toNat := Nat.pos_of_ne_zero fun r => q0 (UInt64.toNat_inj.1 r)
              omega
            have n' : ¬ ds' = [] := fun r => hu' (hu.2 r)
            simp only [n', hu', if_false]; rw [ih k _ e ds' b _ (.inr ⟨p0, kn, j, u', hu', v4, v5, u4, v6⟩) h5 (by omega), hl2]; simp
theorem dash_eq {x i e a as} (h : Seg x i e (words (a :: as))) (ha : 0 ∉ a) : dash x i = if a = [45] then 1 else 0 := by
  obtain ⟨g1, g2, _, _⟩ := arg_step h ha
  match a, g1, ha with
  | [], g1, _ => rw [dash, show rd x i = 0 from g1.nil_eq ▸ g2]; rfl
  | [c], g1, ha =>
    obtain ⟨_, k2, k3, _⟩ := g1.cons
    have z : rd x (i + 1) = 0 := k3.nil_eq ▸ g2
    simp [dash, k2, z, eqn]
  | c :: d :: t, g1, ha =>
    obtain ⟨_, k2, k3, _⟩ := g1.cons
    have hd : d ≠ 0 := by simp at ha; exact Ne.symm ha.2.1
    simp [dash, k2, k3.cons.2.1, zero8, hd]
theorem weight_cons (a t std) : weight (a :: t) std = (a.getD []).length + weight t std := by simp [weight]; omega
theorem weight_append (a b std) : weight (a ++ b) std = weight a [] + weight b std := by simp [weight]; omega
theorem rows_eq {x : List UInt8} {c p : UInt64} {D : List (List UInt8)} (hp : At x c p D p D) (k0 : Nat) : ∀ (n : Nat) (L : List (Nat × UInt64 × UInt64)) (done rest : List (Option (List (List UInt8)))) (std : List (List UInt8)) (q w : UInt64) (ds : List (List UInt8)) (o : List UInt8),
    State x k0 L (done ++ rest) std → L.length ≤ len' x → rest ≠ [] → At x c p D q ds → w.toNat = 3 * done.length → rest.length + L.length * weight (take1 rest std).2.1 (take1 rest std).2.2 + L.length * weight done [] ≤ n →
    rows n x c p q w (flat L) o = o ++ chain D ds (take1 rest std).1 ++ [10] ++ sides D (done ++ (take1 rest std).2.1) (take1 rest std).2.2 := by
  intro n
  induction n with
  | zero =>
    intro L done rest std q w ds o _ _ ne _ _ hn
    have := List.length_pos_iff.2 ne; omega
  | succ n ih =>
    intro L done rest std q w ds o s hx ne hq hw hn
    have few := s.few
    have len := s.len
    rw [List.length_append] at len
    have rl := List.length_pos_iff.2 ne
    have kl : done.length < L.length := by omega
    obtain ⟨L', f, col, std', s', cp, up, tk⟩ := column s done.length kl w hw o
    have tk := (tk 1).resolve_right (by decide)
    obtain ⟨r0, rest', rfl⟩ := List.exists_cons_of_ne_nil ne
    have d1 : (done ++ r0 :: rest').drop done.length = r0 :: rest' := by simp
    have d2 : (done ++ r0 :: rest').drop (done.length + 1) = rest' := by rw [← List.drop_drop, d1]; rfl
    have st : (done ++ r0 :: rest').set done.length col = done ++ col :: rest' := by simp
    rw [d1, d2] at tk
    rw [st] at s'
    have lenL : L'.length = L.length := by have := s'.len; simp at this; simp at len; omega
    have sz : (bsize (flat L')).toNat = 3 * L.length := by rw [size_at _ (by rw [flat_length]; omega), flat_length, lenL]
    have e3 : (w + 3).toNat = 3 * (done.length + 1) := by rw [add_nat _ _ (by simp [hw]; omega), hw]; simp; omega
    rw [rows]
    simp only [cp, up]
    rw [tk]
    simp only []
    by_cases last : rest' = []
    · subst last
      have kn : done.length + 1 = L.length := by simp at len; omega
      rw [if_neg (by rw [lt64, e3, sz]; omega)]
      have lf := left_eq s' L'.length 0 (len' x) 0 (by omega) (by omega) (by omega) rfl
      simp only [take1, List.drop_zero] at lf ⊢
      rw [lf]
      simp only [chain]
      have wd : weight done [] + 0 ≤ weight (done ++ [col]) std' := by simp [weight]; omega
      conv => rhs; rw [sides]
      by_cases m : more (done ++ [col]) std' = true
      · rw [dif_pos m, if_pos (by rw [if_pos m]; rfl)]
        have less := take1_less _ _ m
        have W : 1 ≤ weight (done ++ [col]) std' := by omega
        have bound : (done ++ [col]).length + L'.length * weight (take1 (done ++ [col]) std').2.1 (take1 (done ++ [col]) std').2.2 + L'.length * weight [] [] ≤ n := by
          have l1 : (done ++ [col]).length = L.length := by simp; omega
          have z : weight [] [] = 0 := rfl
          rw [tk] at hn
          simp only [take1, List.length_cons, List.length_nil] at hn
          have e : weight [col] std' + weight done [] = weight (done ++ [col]) std' := by rw [weight_append]; omega
          have h2 : L.length * weight (done ++ [col]) std' ≤ n := by rw [← e, Nat.mul_add]; omega
          have h3 := Nat.mul_le_mul_left L.length (show weight (take1 (done ++ [col]) std').2.1 (take1 (done ++ [col]) std').2.2 + 1 ≤ weight (done ++ [col]) std' by omega)
          rw [Nat.mul_add] at h3
          rw [l1, lenL, z]; omega
        have := ih L' [] (done ++ [col]) std' p 0 D (put (o ++ f) 10) s' (by omega) (by simp) hp rfl bound
        rw [this]; simp [put]
      · rw [dif_neg m, if_neg (by rw [if_neg m]; decide)]
        simp [put]
    · have more' : done.length + 1 < L.length := by
        have := List.length_pos_iff.2 last; simp at len; omega
      rw [if_pos (by rw [lt64, e3, sz]; omega)]
      obtain ⟨f2, fs2, h2⟩ : ∃ a b, (take1 rest' std').1 = a :: b := by
        cases rest' with
        | nil => exact absurd rfl last
        | cons a b => cases a <;> exact ⟨_, _, rfl⟩
      have bound : rest'.length + L'.length * weight (take1 rest' std').2.1 (take1 rest' std').2.2 + L'.length * weight (done ++ [col]) [] ≤ n := by
        rw [tk] at hn
        simp only [List.length_cons] at hn
        have e : weight (col :: (take1 rest' std').2.1) (take1 rest' std').2.2 + weight done [] = weight (take1 rest' std').2.1 (take1 rest' std').2.2 + weight (done ++ [col]) [] := by
          rw [weight_cons, weight_append, weight_cons]; simp [weight]; omega
        have e' := congrArg (L.length * ·) e
        simp only [Nat.mul_add] at e'
        rw [lenL]; omega
      have s2 : State x k0 L' ((done ++ [col]) ++ rest') std' := by simpa using s'
      have w2 : (w + 3).toNat = 3 * (done ++ [col]).length := by simpa using e3
      have goalsides : sides D (done ++ [col] ++ (take1 rest' std').2.1) (take1 rest' std').2.2 = sides D (done ++ col :: (take1 rest' std').2.1) (take1 rest' std').2.2 := by simp
      rcases hq with ⟨p0, q0, t0, t1, t2⟩ | ⟨p0, q0, j, u, u1, u2, u3, u4, u5⟩
      · rw [if_pos (by simpa using q0), t2, ih L' (done ++ [col]) rest' std' q (w + 3) ds _ s2 (by omega) last (.inl ⟨p0, q0, t0, t1, t2⟩) w2 bound, h2, goalsides]
        subst t1; simp [chain, t0]
      · rw [if_neg (by simpa using q0)]
        obtain ⟨d, ds', k, u', v1, v2, v3, v4, v5, v6, v7⟩ := sep_eq (p := p) u1 u2 u3 u4 u5
        have hu : u' = [] ↔ ds' = [] := by
          constructor
          · intro r; subst r; simpa [seps] using v6
          · intro r; subst r
            cases u' with
            | nil => rfl
            | cons b u' => obtain ⟨_, _, _, _, w, _⟩ := sep_eq (p := p) (by simp) v4 v5 u4 v6; simp at w
        rw [v2, v3, h2]; subst v1; simp only [chain, List.headD_cons, List.tail_cons]
        by_cases hu' : u' = []
        · simp only [hu.1 hu', hu', if_true]
          rw [ih L' (done ++ [col]) rest' std' p (w + 3) D _ s2 (by omega) last hp w2 bound, h2, goalsides]; simp
        · have kn : k ≠ 0 := by
            refine ne_zero_of_seg v5 ?_
            have l1 := v5.le; have l2 := u3.le
            have : 0 < q.toNat := Nat.pos_of_ne_zero fun r => q0 (UInt64.toNat_inj.1 r)
            omega
          have n' : ¬ ds' = [] := fun r => hu' (hu.2 r)
          simp only [n', hu', if_false]
          rw [ih L' (done ++ [col]) rest' std' k (w + 3) ds' _ s2 (by omega) last (.inr ⟨p0, kn, j, u', hu', v4, v5, u4, v6⟩) w2 bound, h2, goalsides]; simp
/-- the triples of the operands from `k` on: `all` are all the operands, the files are in the block -/
def Built (x : List UInt8) (all : List (List UInt8)) : Nat → List (List UInt8) → List (List UInt8) → List (Nat × UInt64 × UInt64) → Prop
  | _, [], [], [] => True
  | k, a :: ops, f :: fs, t :: L => t.1 = (if a = [45] then all.idxOf [45] else k) ∧ Seg x t.2.1 t.2.2 f ∧ Built x all (k + 1) ops fs L
  | _, _, _, _ => False
theorem table_eq {x s inp} (all : List (List UInt8)) (hn : all.length ≤ 255) : ∀ (ops fs : List (List UInt8)) (pre : List (List UInt8)) (n : Nat) (p q d : UInt64) (t : Buf),
    all = pre ++ ops → ops.length = fs.length → (∀ a ∈ ops, 0 ∉ a) → Seg x p s (words ops) → Seg x q (len x) (fs.flatMap (fun f => size4 f.length ++ f) ++ inp) → ops.length ≤ n →
    t.length = 3 * pre.length → d.toNat = (if [45] ∈ pre then 3 * pre.idxOf [45] + 1 else 0) →
    ∃ L, table n x p q s d t = t ++ flat L ∧ L.length = ops.length ∧ Built x all pre.length ops fs L := by
  intro ops
  induction ops with
  | nil =>
    intro fs pre n p q d t _ hl _ h _ _ _ _
    cases fs with
    | cons f fs => simp at hl
    | nil => exact ⟨[], by cases n <;> simp [table, h.nil, flat], rfl, trivial⟩
  | cons a ops ih =>
    intro fs pre n p q d t ha hl h0 h hq hfu ht hd
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      cases n with
      | zero => simp at hfu
      | succ n =>
        obtain ⟨_, _, g3, g4⟩ := arg_step h (h0 a (by simp))
        obtain ⟨f1, f2, _⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f) ++ inp) (hq.of_eq (by simp))
        have da := dash_eq h (h0 a (by simp))
        have pl : pre.length < 255 := by rw [ha] at hn; simp at hn; omega
        have sz : (bsize t).toNat = 3 * pre.length := by rw [size_at _ (by omega), ht]
        have idx : all.idxOf [45] = if [45] ∈ pre then pre.idxOf [45] else pre.length + (a :: ops).idxOf [45] := by
          rw [ha, List.idxOf_append]; split <;> omega
        -- the column whose place this one uses
        have who : (if (dash x p == 1 && d != 0) = true then d - 1 else bsize t) = (3 * (if a = [45] then all.idxOf [45] else pre.length)).toUInt64 := by
          apply UInt64.toNat_inj.1
          rw [num _ (by have : all.idxOf [45] ≤ all.length := List.idxOf_le_length; split <;> omega), da]
          by_cases q : a = [45]
          · by_cases m : [45] ∈ pre
            · rw [if_pos m] at hd
              have dz : d ≠ 0 := fun r => by rw [r] at hd; simp at hd
              rw [if_pos (by simp [q, dz]), if_pos q, idx, if_pos m, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hd]; simp
            · rw [if_neg m] at hd
              have dz : d = 0 := UInt64.toNat_inj.1 (by simpa using hd)
              rw [if_neg (by simp [dz]), if_pos q, idx, if_neg m, sz, q]; simp
          · rw [if_neg (by simp [q]), if_neg q, sz]
        have nd : (if (dash x p == 1 && d == 0) = true then bsize t + 1 else d).toNat = (if [45] ∈ pre ++ [a] then 3 * (pre ++ [a]).idxOf [45] + 1 else 0) := by
          rw [da]
          by_cases m : [45] ∈ pre
          · rw [if_pos m] at hd
            have dz : d ≠ 0 := fun r => by rw [r] at hd; simp at hd
            rw [if_neg (by simp [dz]), if_pos (List.mem_append_left _ m), List.idxOf_append, if_pos m]; exact hd
          · rw [if_neg m] at hd
            have dz : d = 0 := UInt64.toNat_inj.1 (by simpa using hd)
            by_cases q : a = [45]
            · rw [if_pos (by simp [q, dz]), add_nat _ _ (by simp [sz]; omega), sz, if_pos (by simp [q]), List.idxOf_append, if_neg m, q]; simp
            · rw [if_neg (by simp [q]), if_neg (by simp [m, Ne.symm q]), hd]
        obtain ⟨L, l1, l2, l3⟩ := ih fs (pre ++ [a]) n (argEnd (len' x) x p + 1) (q + 4 + size x q) (if (dash x p == 1 && d == 0) = true then bsize t + 1 else d)
          (bpush (bpush (bpush t (3 * (if a = [45] then all.idxOf [45] else pre.length)).toUInt64) (q + 4)) (q + 4 + size x q))
          (by simp [ha]) (by simpa using hl) (fun b hb => h0 b (by simp [hb])) g3 f2 (by simpa using hfu) (by simp [bpush, ht]; omega) nd
        refine ⟨((if a = [45] then all.idxOf [45] else pre.length), q + 4, q + 4 + size x q) :: L, ?_, by simp [l2], rfl, f1, by simpa using l3⟩
        rw [table, if_pos g4]
        simp only [who]
        rw [l1]; simp [bpush, flat]
theorem built_get {x all} : ∀ (ops fs : List (List UInt8)) (k : Nat) (L), Built x all k ops fs L → ops.length = fs.length →
    ∀ (i : Nat) (h : i < L.length) (ho : i < ops.length) (hf : i < fs.length), (L[i]).1 = (if ops[i] = [45] then all.idxOf [45] else k + i) ∧ Seg x (L[i]).2.1 (L[i]).2.2 fs[i] := by
  intro ops
  induction ops with
  | nil => intro fs k L _ _ i _ ho; simp at ho
  | cons a ops ih =>
    intro fs k L b hl i h ho hf
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      cases L with
      | nil => simp at h
      | cons t L =>
        obtain ⟨b1, b2, b3⟩ := b
        cases i with
        | zero => exact ⟨b1, b2⟩
        | succ i =>
          have := ih fs (k + 1) L b3 (by simpa using hl) i (by simpa using h) (by simpa using ho) (by simpa using hf)
          simpa [Nat.add_assoc, Nat.add_comm 1] using this
theorem colsOf_get (ops files : List (List UInt8)) (k : Nat) (c) (h : (colsOf ops files)[k]? = some c) :
    ∃ (ho : k < ops.length) (hf : k < files.length), c = if ops[k] = [45] then none else some (lines files[k]) := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
  simp only [colsOf, List.length_zipWith] at hk
  refine ⟨by omega, by omega, ?_⟩
  rw [← e]; simp [colsOf]
theorem state_of {x} (ops files : List (List UInt8)) (L) (b : Built x ops 0 ops files L) (hl : ops.length = files.length) (ll : L.length = ops.length) (hn : ops.length ≤ 255) :
    State x (ops.idxOf [45]) L (colsOf ops files) (stdOf ops files) := by
  have cl : (colsOf ops files).length = ops.length := by simp [colsOf]; omega
  have get := built_get ops files 0 L b hl
  refine ⟨by omega, by omega, fun k h l hm => ?_, fun k h hm => ?_⟩
  · obtain ⟨ho, hf, e⟩ := colsOf_get _ _ _ _ hm
    obtain ⟨g1, g2⟩ := get k h ho hf
    split at e
    · simp at e
    · rename_i q
      rw [if_neg q, Nat.zero_add] at g1
      simp only [Option.some.injEq] at e
      exact ⟨g1, files[k], e.symm, g2⟩
  · obtain ⟨ho, hf, e⟩ := colsOf_get _ _ _ _ hm
    obtain ⟨g1, _⟩ := get k h ho hf
    split at e
    · rename_i q
      rw [if_pos q] at g1
      have m : [45] ∈ ops := q ▸ List.getElem_mem ho
      have i0 : ops.idxOf [45] < ops.length := List.idxOf_lt_length_of_mem m
      have at0 : ops[ops.idxOf [45]] = [45] := List.getElem_idxOf i0
      have f0 : ops.idxOf [45] < files.length := by omega
      refine ⟨g1, by omega, ?_, files[ops.idxOf [45]], ?_, (get _ (by omega) i0 f0).2⟩
      · rw [List.getElem?_eq_getElem (by omega)]; simp [colsOf, at0]
      · have : (ops.zip files).find? (·.1 = [45]) = some ([45], files[ops.idxOf [45]]) := by
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨by simp, ops.idxOf [45], by simp; omega, by simp [at0], fun j hj => ?_⟩
          have := List.not_of_lt_findIdx (p := fun a => a == [45]) (xs := ops) (i := j) (by simpa [List.idxOf] using hj)
          simpa using this
        rw [stdOf, this]; rfl
    · simp at e
theorem each_eq {x : List UInt8} {c p : UInt64} {D : List (List UInt8)} (hp : At x c p D p D) (all : List (List UInt8)) (L : List (Nat × UInt64 × UInt64)) (few : L.length ≤ 255) :
    ∀ (ops fs : List (List UInt8)) (k : Nat) (n : Nat) (w : UInt64) (o : List UInt8), ops.length = fs.length → Built x all k ops fs (L.drop k) → ops.length = (L.drop k).length →
    ops.length ≤ n → w.toNat = 3 * k → k ≤ L.length → (∀ f ∈ fs, f.length < len' x) → each n x c p w (flat L) o = o ++ fs.flatMap (fun f => chain D D (lines f) ++ [10]) := by
  intro ops
  induction ops with
  | nil =>
    intro fs k n w o hl _ ll _ hw kl _
    cases fs with
    | cons f fs => simp at hl
    | nil =>
      have : L.length = k := by simp at ll; omega
      have sz : (bsize (flat L)).toNat = 3 * L.length := by rw [size_at _ (by rw [flat_length]; omega), flat_length]
      cases n with
      | zero => simp [each]
      | succ n => rw [each, if_neg (by rw [lt64, sz, hw]; omega)]; simp
  | cons a ops ih =>
    intro fs k n w o hl b ll hn hw kl hf
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        have kk : k < L.length := by simp at ll; omega
        have sz : (bsize (flat L)).toNat = 3 * L.length := by rw [size_at _ (by rw [flat_length]; omega), flat_length]
        rw [List.drop_eq_getElem_cons kk] at b
        obtain ⟨_, b2, b3⟩ := b
        have g := flat_get L k kk few w hw
        have e3 : (w + 3).toNat = 3 * (k + 1) := by rw [add_nat _ _ (by simp [hw]; omega), hw]; simp; omega
        rw [each, if_pos (by rw [lt64, sz, hw]; omega)]
        simp only [g.2.1, g.2.2]
        rw [serial_eq x c p D hp _ p _ _ D f _ hp b2 (hf f (by simp)),
          ih fs (k + 1) n _ _ (by simpa using hl) b3 (by simp at ll ⊢; omega) (by simpa using hn) e3 (by omega) (fun f hf' => hf f (by simp [hf']))]
        simp
theorem paste_correct : ∀ args fs inp, Fine args fs inp → (∀ l ops, options [115] [100] [] args = some (l, ops) → ops ≠ [] → fs.length = ops.length) →
    m (block args fs inp) = (spec args fs inp).1 :: (spec args fs inp).2 := by
  intro args fs inp h hf
  have op := fun q => opt_eq (f := 0x73) (w := 0x64) (F := [115]) (W := [100]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  have hfs := (block_at h).2.1
  have count := h.count
  have files_fit : ∀ f ∈ fs, f.length < len' (block args fs inp) := by
    intro f m
    have l1 := hfs.le
    have : f.length + 4 ≤ (fs.flatMap (fun f => size4 f.length ++ f)).length := by
      obtain ⟨a, b, rfl⟩ := List.append_of_mem m
      simp [size4]; omega
    simp only [List.length_append] at l1
    unfold len'; omega
  generalize block args fs inp = x at *
  have h1 := (op 100).bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 100 = 100 from rfl] at h1
  match ho : options [115] [100] [] args with
  | none =>
    have z : (optOf x 0x73 0x64 100).ops = 0 := by
      have := (op 100); rw [ho] at this; exact this
    rw [if_pos (by simp [z])]; rfl
  | some (l, []) =>
    have r := op 100
    rw [ho] at r
    simp only [show UInt8.toUInt64 100 = 100 from rfl] at r
    obtain ⟨p0, pw, _, _⟩ := r
    rw [if_pos (by simp [pw.nil_eq, lt64])]; rfl
  | some (l, a :: ops) =>
    have r := op 100
    rw [ho] at r
    simp only [show UInt8.toUInt64 100 = 100 from rfl] at r
    obtain ⟨p0, pw, pz, _⟩ := r
    rw [ho] at op
    have len := hf l (a :: ops) ho (by simp)
    have lt := (arg_step pw (pz a (by simp))).2.2.2
    have good : ((optOf x 0x73 0x64 100).ops == 0 || !(decide ((optOf x 0x73 0x64 100).ops < argsEnd x))) = false := by simp [p0, lt]
    -- not more operands than arguments
    have few : (a :: ops).length ≤ 255 := by
      have : ∀ (cs : List UInt8) (as : List (List UInt8)) l o, options [115] [100] cs as = some (l, o) → o.length ≤ as.length := by
        intro cs as
        induction cs, as using options.induct [115] [100] with
        | case1 c cs as h ih =>
          intro l o h'; rw [options_cons, if_pos h] at h'
          rcases q : options [115] [100] cs as with _ | ⟨l', o'⟩
          · simp [q, add] at h'
          · simp [q, add] at h'; exact h'.2 ▸ ih _ _ q
        | case2 c cs as h h1 h2 ih =>
          intro l o h'; rw [options_cons, if_neg h, if_pos h1, if_pos h2] at h'
          rcases q : options [115] [100] [] as with _ | ⟨l', o'⟩
          · simp [q, add] at h'
          · simp [q, add] at h'; exact h'.2 ▸ ih _ _ q
        | case3 c cs h h1 h2 => intro l o h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'; simp at h'
        | case4 c cs h h1 h2 b as ih =>
          intro l o h'; rw [options_cons, if_neg h, if_pos h1, if_neg h2] at h'
          rcases q : options [115] [100] [] as with _ | ⟨l', o'⟩
          · simp [q, add] at h'
          · simp [q, add] at h'; have := ih _ _ q; rw [h'.2] at this; simp; omega
        | case5 c cs as h h1 => intro l o h'; rw [options_cons, if_neg h, if_neg h1] at h'; simp at h'
        | case6 => intro l o h'; simp [options] at h'; rw [h'.2]; simp
        | case7 as => intro l o h'; simp [options] at h'; rw [← h'.2]; simp
        | case8 c cs as h ih => intro l o h'; rw [options] at h'; have := ih _ _ h'; simp; omega; exact h
        | case9 b as h1 h2 => intro l o h'; rw [options] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; rw [← h'.2]; simp; exact h1; exact h2
      have := this [] args l _ ho
      omega
    have fuel : (a :: ops).length ≤ len' x := by
      have w : ∀ l : List (List UInt8), l.length ≤ (words l).length := by
        intro l; induction l with
        | nil => simp
        | cons b l ih => simp [words] at ih ⊢; omega
      exact Nat.le_trans (w _) pw.fuel
    have hs := (op 115).given
    simp only [show UInt8.toUInt64 115 = 115 from rfl] at hs
    simp only [good, Bool.false_eq_true, if_false]
    obtain ⟨L, t1, t2, t3⟩ := table_eq (a :: ops) few (a :: ops) fs [] (len' x) _ _ 0 bnew rfl len.symm pz pw hfs fuel rfl rfl
    have tb : table (len' x) x (optOf x 0x73 0x64 100).ops (argsEnd x) (argsEnd x) 0 bnew = flat L := by rw [t1]; rfl
    simp only [tb]
    have S := state_of (x := x) (a :: ops) fs L t3 len.symm t2 few
    have fin : ∀ (c p : UInt64) (D : List (List UInt8)), At x c p D p D → (∀ o, putSep x (if p == 0 then c else sep x p) o = o ++ D.headD []) →
        (if ((optOf x 0x73 0x64 115).val == 0) = true then
            (if (left (len' x) x 0 (flat L) == 1) = true then rows 2199023255552 x (if p == 0 then c else sep x p) p p 0 (flat L) (put [] 0) else put [] 0)
          else each (len' x) x (if p == 0 then c else sep x p) p 0 (flat L) (put [] 0)) =
        0 :: (if has 115 l then fs.flatMap (fun f => chain D D (lines f) ++ [10]) else sides D (colsOf (a :: ops) fs) (stdOf (a :: ops) fs)) := by
      intro c p D hA hc
      have hA' : At x (if p == 0 then c else sep x p) p D p D := by
        rcases hA with ⟨p0, r⟩ | r
        · exact .inl ⟨p0, by simpa [p0] using r⟩
        · exact .inr r
      have e := each_eq hA' (a :: ops) L (by omega) (a :: ops) fs 0 (len' x) 0 (put [] 0) len.symm (by simpa using t3) (by simpa using t2.symm) fuel rfl (Nat.zero_le _) files_fit
      have lf := left_eq S L.length 0 (len' x) 0 (by omega) (by omega) (by rw [t2]; exact fuel) rfl
      simp only [List.drop_zero] at lf
      have side : (if (left (len' x) x 0 (flat L) == 1) = true then rows 2199023255552 x (if p == 0 then c else sep x p) p p 0 (flat L) (put [] 0) else put [] 0)
          = 0 :: sides D (colsOf (a :: ops) fs) (stdOf (a :: ops) fs) := by
        rw [lf, sides]
        by_cases mm : more (colsOf (a :: ops) fs) (stdOf (a :: ops) fs) = true
        · rw [dif_pos mm, if_pos (by rw [if_pos mm]; rfl)]
          have ne : colsOf (a :: ops) fs ≠ [] := by intro r; rw [r] at mm; simp [more] at mm
          have bound : (colsOf (a :: ops) fs).length + L.length * weight (take1 (colsOf (a :: ops) fs) (stdOf (a :: ops) fs)).2.1 (take1 (colsOf (a :: ops) fs) (stdOf (a :: ops) fs)).2.2 + L.length * weight [] [] ≤ 2199023255552 := by
            have z : weight [] [] = 0 := rfl
            have cl : (colsOf (a :: ops) fs).length = L.length := S.len.symm
            have lw := take1_le (colsOf (a :: ops) fs) (stdOf (a :: ops) fs)
            have lines_le : ∀ f : List UInt8, (lines f).length ≤ f.length := by
              intro f
              have : ∀ n (f : List UInt8), f.length = n → (lines f).length ≤ f.length := by
                intro n
                induction n using Nat.strongRecOn with
                | ind n ih =>
                  intro f hf
                  by_cases q : f = []
                  · subst q; simp [lines_nil]
                  rcases lineCases f with h1 | ⟨u, v, rfl, h1⟩
                  · rw [lines, linesOf_last f h1]; have := List.length_pos_iff.2 q; split <;> simp <;> omega
                  · rw [lines, linesOf_cons u v h1]
                    have := ih v.length (by simp at hf; omega) v rfl
                    rw [lines] at this; simp; omega
              exact this _ f rfl
            have sumc : ∀ (ops fs : List (List UInt8)), weight (colsOf ops fs) [] ≤ (fs.map List.length).sum := by
              intro ops
              induction ops with
              | nil => intro fs; simp [colsOf, weight]
              | cons b ops ih =>
                intro fs
                cases fs with
                | nil => simp [colsOf, weight]
                | cons f fs =>
                  have one : ((if b = [45] then none else some (lines f)).getD []).length ≤ f.length := by
                    split
                    · exact Nat.zero_le _
                    · exact lines_le f
                  have e : colsOf (b :: ops) (f :: fs) = (if b = [45] then none else some (lines f)) :: colsOf ops fs := rfl
                  rw [e, weight_cons, List.map_cons, List.sum_cons]
                  exact Nat.add_le_add one (ih fs)
            have total : (fs.map List.length).sum < 2 ^ 32 := by
              have l1 := hfs.le
              have : ∀ l : List (List UInt8), (l.map List.length).sum ≤ (l.flatMap (fun f => size4 f.length ++ f)).length := by
                intro l; induction l with
                | nil => simp
                | cons f l ih => simp [size4] at ih ⊢; omega
              have := this fs
              simp only [List.length_append] at l1
              omega
            have stdb : (stdOf (a :: ops) fs).length < 2 ^ 32 := by
              unfold stdOf
              rcases q : ((a :: ops).zip fs).find? (·.1 = [45]) with _ | ⟨u, f⟩
              · rw [q]; exact show (lines []).length < 2 ^ 32 by decide
              · have m : f ∈ fs := (List.of_mem_zip (List.mem_of_find?_eq_some q)).2
                have := files_fit f m
                have := lines_le f
                have := hfs.le
                rw [q]; show (lines f).length < 2 ^ 32
                unfold len' at *; omega
            have W : weight (colsOf (a :: ops) fs) (stdOf (a :: ops) fs) < 2 ^ 33 := by
              have := sumc (a :: ops) fs
              have split : weight (colsOf (a :: ops) fs) (stdOf (a :: ops) fs) = weight (colsOf (a :: ops) fs) [] + (stdOf (a :: ops) fs).length := by simp [weight]
              omega
            have := Nat.mul_le_mul (show L.length ≤ 255 by omega) (show weight (take1 (colsOf (a :: ops) fs) (stdOf (a :: ops) fs)).2.1 (take1 (colsOf (a :: ops) fs) (stdOf (a :: ops) fs)).2.2 ≤ 2 ^ 33 by omega)
            rw [cl, z]; omega
          have := rows_eq hA' ((a :: ops).idxOf [45]) 2199023255552 L [] (colsOf (a :: ops) fs) (stdOf (a :: ops) fs) p 0 D (put [] 0) (by simpa using S) (by rw [t2]; exact fuel) ne hA' rfl bound
          rw [this]; simp [put]
        · rw [dif_neg mm, if_neg (by rw [if_neg mm]; decide)]; rfl
      unfold has; cases hv : valueOf 115 l with
      | none =>
        rw [if_pos (by simp [hs.2 hv]), side]; rfl
      | some u =>
        rw [if_neg (by simp [hs, hv]), e]; simp [put]
    cases hv : valueOf 100 l with
    | none =>
      have := fin 9 0 [[9]] (.inl ⟨rfl, rfl, rfl, rfl, fun o => rfl⟩) (fun o => rfl)
      have z0 : (optOf x 0x73 0x64 100).val = 0 := (op 100).given.2 hv
      simp only [z0, beq_self_eq_true, Bool.true_or, if_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false] at this ⊢; exact this
    | some u =>
      obtain ⟨z1, z2, j, z3, z4⟩ := (op 100).value hv (by simp)
      simp only [show UInt8.toUInt64 100 = 100 from rfl] at z1 z3
      by_cases hu : u = []
      · subst hu
        have := fin 256 0 [] (.inl ⟨rfl, rfl, rfl, rfl, fun o => by simp [putSep]⟩) (fun o => by simp [putSep])
        have zj : ¬ j = 0 := z3.nil_eq ▸ z1
        simp only [z1, zj, z3.nil_eq, z4, beq_iff_eq, if_false, beq_self_eq_true, Bool.or_true, if_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true] at this ⊢; exact this
      · have hr : ¬ rd x (optOf x 0x73 0x64 100).val = 0 := by
          cases u with
          | nil => exact absurd rfl hu
          | cons b u => rw [z3.cons.2.1]; simp at z2; simp [zero8, Ne.symm z2.1]
        have hbl := badList_eq _ x _ j u z2 z3 z4 z3.fuel
        simp only [beq_iff_eq, z1, hr, Bool.or_eq_true, or_self, if_false, bne_iff_ne, ne_eq, not_false_eq_true, Bool.and_eq_true, true_and, Option.getD_some] at hbl ⊢
        cases hD : seps u with
        | none => rw [hD] at hbl; simp only [decide_true, beq_iff_eq] at hbl; rw [if_pos hbl]; rfl
        | some D =>
          rw [hD] at hbl; simp only [reduceCtorEq, decide_false, beq_eq_false_iff_ne, ne_eq] at hbl
          rw [if_neg hbl]
          obtain ⟨d, ds', k, u', v1, v2, _⟩ := sep_eq (p := 0) hu z2 z3 z4 hD
          have := fin 0 (optOf x 0x73 0x64 100).val D (.inr ⟨z1, z1, j, u, hu, z2, z3, z4, hD⟩) (fun o => by rw [if_neg (by simpa using z1), v2, v1]; rfl)
          simp only [beq_iff_eq, z1, if_false] at this ⊢; exact this
