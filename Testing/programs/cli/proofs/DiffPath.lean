-- uses: DiffSpec
/-! ## Why the table of tools/diff.lean is right (E. W. Myers, An O(ND) difference algorithm, 1986; the idea, not a text or a program)
`Reach A B i j e`: the first `i` lines of `A` become the first `j` lines of `B` by `e` changed lines -/
inductive Reach (A B : List Line) : Nat → Nat → Nat → Prop
  | zero : Reach A B 0 0 0
  | del {i j e} : Reach A B i j e → i < A.length → Reach A B (i + 1) j (e + 1)
  | ins {i j e} : Reach A B i j e → j < B.length → Reach A B i (j + 1) (e + 1)
  | keep {i j e} (hi : i < A.length) (hj : j < B.length) : Reach A B i j e → A[i] = B[j] → Reach A B (i + 1) (j + 1) e
/-- by at most `d` changed lines -/
def Near (A B : List Line) (d i j : Nat) : Prop := ∃ e, e ≤ d ∧ Reach A B i j e
theorem Reach.le {A B i j e} (h : Reach A B i j e) : i ≤ A.length ∧ j ≤ B.length := by induction h <;> omega
theorem Reach.parity {A B i j e} (h : Reach A B i j e) : ∃ m, m ≤ e ∧ i + e = j + 2 * m := by
  induction h with
  | zero => exact ⟨0, by omega, rfl⟩
  | del _ _ ih => obtain ⟨m, h1, h2⟩ := ih; exact ⟨m + 1, by omega, by omega⟩
  | ins _ _ ih => obtain ⟨m, h1, h2⟩ := ih; exact ⟨m, by omega, by omega⟩
  | keep _ _ _ _ ih => obtain ⟨m, h1, h2⟩ := ih; exact ⟨m, by omega, by omega⟩
/-- one line less in the second text costs at most one more -/
theorem Reach.less {A B i j' e} (h : Reach A B i j' e) : ∀ j, j' = j + 1 → Near A B (e + 1) i j := by
  induction h with
  | zero => intro j h; omega
  | del _ hi ih => intro j h; obtain ⟨e, h1, h2⟩ := ih j h; exact ⟨e + 1, by omega, .del h2 hi⟩
  | ins h' _ _ => intro j h; cases h; exact ⟨_, by omega, h'⟩
  | keep hi _ h' _ _ => intro j h; cases h; exact ⟨_, Nat.le_refl _, .del h' hi⟩
theorem Reach.fewer {A B i' j e} (h : Reach A B i' j e) : ∀ i, i' = i + 1 → Near A B (e + 1) i j := by
  induction h with
  | zero => intro j h; omega
  | ins _ hj ih => intro i h; obtain ⟨e, h1, h2⟩ := ih i h; exact ⟨e + 1, by omega, .ins h2 hj⟩
  | del h' _ _ => intro i h; cases h; exact ⟨_, by omega, h'⟩
  | keep _ hj h' _ _ => intro i h; cases h; exact ⟨_, Nat.le_refl _, .ins h' hj⟩
theorem Near.mono {A B d d' i j} (h : Near A B d i j) (hd : d ≤ d') : Near A B d' i j := by obtain ⟨e, h1, h2⟩ := h; exact ⟨e, by omega, h2⟩
theorem Near.diag1 {A B d i j} (h : Near A B d (i + 1) (j + 1)) : Near A B d i j := by
  obtain ⟨e, h1, h2⟩ := h
  cases h2 with
  | del h' _ => exact (h'.less j rfl).mono (by omega)
  | ins h' _ => exact (h'.fewer i rfl).mono (by omega)
  | keep _ _ h' _ => exact ⟨_, h1, h'⟩
/-- on a diagonal, what lies before a place that can be reached can be reached too -/
theorem Near.diag {A B d} (t : Nat) : ∀ {i j}, Near A B d (i + t) (j + t) → Near A B d i j := by
  induction t with | zero => intro i j h; exact h | succ t ih => intro i j h; exact ih h.diag1
/-- what the number `v` at place `k` of row `d` means -/
structure CellIs (A B : List Line) (d k v : Nat) : Prop where
  mean : ∀ i j, i ≤ A.length → j ≤ B.length → i + d = j + 2 * k → (Near A B d i j ↔ i < v)
  place : v = 0 ∨ ∃ j, j ≤ B.length ∧ v - 1 ≤ A.length ∧ v - 1 + d = j + 2 * k
/-- `s` is as far as equal lines go from `i`, `j` on -/
structure Slid (A B : List Line) (i j s : Nat) : Prop where
  le : i ≤ s
  inA : s ≤ A.length
  inB : j + (s - i) ≤ B.length
  same : ∀ t, i + t < s → ∃ (h : i + t < A.length) (h' : j + t < B.length), A[i + t] = B[j + t]
  stop : ∀ (h : s < A.length) (h' : j + (s - i) < B.length), A[s] ≠ B[j + (s - i)]
theorem Slid.near {A B i j s d} (h : Slid A B i j s) (hn : Near A B d i j) : ∀ t, i + t ≤ s → Near A B d (i + t) (j + t) := by
  intro t
  induction t with
  | zero => intro _; exact hn
  | succ t ih =>
    intro ht
    obtain ⟨e, h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4, h5⟩ := h.same t (by omega)
    exact ⟨e, h1, .keep h3 h4 h2 h5⟩
/-- the first number of the next row, before the equal lines: `u` stands left above, `c` right above -/
def start (a b d k u c : Nat) : Nat := let g := max (if u = 0 then 0 else u + 1) c; if g = 0 ∨ a + d < 2 * k ∨ b + 2 * k < d then 0 else min (g - 1) (min a (b + 2 * k - d)) + 1
/-- **a number of the next row is right**, if the two above it are, and the end is not reached before -/
theorem cell_right {A B : List Line} {d k u c v : Nat} (hd : 0 < d) (hk : k ≤ d) (hu : k = 0 ∧ u = 0 ∨ 0 < k ∧ CellIs A B (d - 1) (k - 1) u) (hc : k = d ∧ c = 0 ∨ k < d ∧ CellIs A B (d - 1) k c) (hend : ¬ Near A B (d - 1) A.length B.length)
    (hv : start A.length B.length d k u c = 0 ∧ v = 0 ∨ ∃ s, start A.length B.length d k u c = s + 1 ∧ Slid A B s (s + d - 2 * k) (v - 1) ∧ 0 < v) : CellIs A B d k v := by
  generalize hg : max (if u = 0 then 0 else u + 1) c = g at *
  have hg' : (u ≠ 0 → u + 1 ≤ g) ∧ c ≤ g ∧ (g = 0 ∨ (u ≠ 0 ∧ g = u + 1) ∨ g = c) := by
    subst hg; by_cases h : u = 0
    · simp [h]
    · simp only [if_neg h]; omega
  simp only [start, hg] at hv
  -- what can be reached lies below the start or on the equal lines behind it
  have low : ∀ i j, i ≤ A.length → j ≤ B.length → i + d = j + 2 * k → (∃ i0, (i0 + 1 = i ∧ Near A B (d - 1) i0 j ∨ i0 = i ∧ ∃ j0, j0 + 1 = j ∧ Near A B (d - 1) i j0)) → i + 1 ≤ g := by
    intro i j hi hj hij h
    obtain ⟨i0, ⟨h1, h2⟩ | ⟨rfl, j0, h1, h2⟩⟩ := h
    · obtain ⟨e, e1, e2⟩ := h2
      obtain ⟨m, m1, m2⟩ := e2.parity
      rcases hu with ⟨rfl, _⟩ | ⟨k0, hu⟩
      · omega
      · have := (hu.mean i0 j (by omega) hj (by omega)).1 ⟨e, e1, e2⟩; have := hg'.1 (by omega); omega
    · obtain ⟨e, e1, e2⟩ := h2
      obtain ⟨m, m1, m2⟩ := e2.parity
      rcases hc with ⟨rfl, _⟩ | ⟨k0, hc⟩
      · omega
      · have := (hc.mean i0 j0 hi (by omega) (by omega)).1 ⟨e, e1, e2⟩; omega
  have steps : ∀ i j, i ≤ A.length → j ≤ B.length → i + d = j + 2 * k → Near A B d i j → i + 1 ≤ g ∨ ∃ i0 j0, i0 + 1 = i ∧ j0 + 1 = j ∧ Near A B d i0 j0 ∧ ∃ (h : i0 < A.length) (h' : j0 < B.length), A[i0] = B[j0] := by
    intro i j hi hj hij ⟨e, h1, h2⟩
    obtain ⟨m, m1, m2⟩ := h2.parity
    by_cases he : e + 2 ≤ d
    · left
      by_cases a1 : i < A.length
      · -- one line more taken away: that place is in the row above
        have n1 : Near A B (d - 1) (i + 1) j := ⟨e + 1, by omega, .del h2 a1⟩
        rcases hc with ⟨rfl, _⟩ | ⟨k0, hc⟩
        · omega
        · have := (hc.mean (i + 1) j (by omega) hj (by omega)).1 n1; omega
      · by_cases b1 : j < B.length
        · have n1 : Near A B (d - 1) i (j + 1) := ⟨e + 1, by omega, .ins h2 b1⟩
          rcases hu with ⟨rfl, _⟩ | ⟨k0, hu⟩
          · omega
          · have := (hu.mean i (j + 1) hi (by omega) (by omega)).1 n1; have := hg'.1 (by omega); omega
        · have : i = A.length := by omega
          have : j = B.length := by omega
          subst i; subst j; exact absurd ⟨e, by omega, h2⟩ hend
    · have : e = d := by omega
      subst this
      cases h2 with
      | zero => omega
      | del h' _ => exact .inl (low _ _ hi hj hij ⟨_, .inl ⟨rfl, _, by omega, h'⟩⟩)
      | ins h' _ => exact .inl (low _ _ hi hj hij ⟨_, .inr ⟨rfl, _, rfl, _, by omega, h'⟩⟩)
      | keep hi hj h' he => exact .inr ⟨_, _, rfl, rfl, ⟨_, Nat.le_refl _, h'⟩, hi, hj, he⟩
  rcases hv with ⟨h0, rfl⟩ | ⟨s, hs, sl, v0⟩
  · refine ⟨fun i j hi hj hij => ⟨fun hn => ?_, fun h => by omega⟩, .inl rfl⟩
    exfalso
    split at h0
    · next q =>
      have g0 : g = 0 := by omega
      -- downwards along the diagonal
      have : ∀ i j, i ≤ A.length → j ≤ B.length → i + d = j + 2 * k → ¬ Near A B d i j := by
        intro i
        induction i with
        | zero => intro j a1 a2 a3 a4; rcases steps _ _ a1 a2 a3 a4 with h | ⟨_, _, h, _⟩ <;> omega
        | succ i ih =>
          intro j a1 a2 a3 a4
          rcases steps _ _ a1 a2 a3 a4 with h | ⟨i0, j0, h, h', h1, _⟩
          · omega
          · have e0 : i0 = i := by omega
            exact ih j0 (by omega) (by omega) (by omega) (e0 ▸ h1)
      exact this i j hi hj hij hn
    · omega
  · split at hs
    · omega
    · next q =>
      have s0 : s = min (g - 1) (min A.length (B.length + 2 * k - d)) := by omega
      have sj : s + d - 2 * k + 2 * k = s + d := by
        rcases hg'.2.2 with h | ⟨h, h'⟩ | h
        · omega
        · rcases hu with ⟨_, r⟩ | ⟨k0, hu⟩
          · omega
          · rcases hu.place with r | ⟨j, r1, r2, r3⟩ <;> omega
        · rcases hc with ⟨_, r⟩ | ⟨k0, hc⟩
          · omega
          · rcases hc.place with r | ⟨j, r1, r2, r3⟩ <;> omega
      -- the start can be reached
      have n0 : Near A B d s (s + d - 2 * k) := by
        have shift : ∀ i j, Near A B d i j → i + d = j + 2 * k → s ≤ i → Near A B d s (s + d - 2 * k) := by
          intro i j h h1 h2
          refine Near.diag (i - s) ?_
          rw [show s + (i - s) = i by omega, show s + d - 2 * k + (i - s) = j by omega]; exact h
        rcases hg'.2.2 with h | ⟨h, h'⟩ | h
        · omega
        · rcases hu with ⟨_, r⟩ | ⟨k0, hu⟩
          · omega
          · rcases hu.place with r | ⟨j, r1, r2, r3⟩
            · omega
            · have nu := (hu.mean (u - 1) j r2 r1 r3).2 (by omega)
              by_cases r4 : u - 1 < A.length
              · obtain ⟨e, e1, e2⟩ := nu
                exact shift _ _ ⟨e + 1, by omega, .del e2 r4⟩ (by omega) (by omega)
              · obtain ⟨e, e1, e2⟩ := nu
                have := e2.less (j - 1) (by omega)
                exact shift _ _ (this.mono (by omega)) (by omega) (by omega)
        · rcases hc with ⟨_, r⟩ | ⟨k0, hc⟩
          · omega
          · rcases hc.place with r | ⟨j, r1, r2, r3⟩
            · omega
            · have nc := (hc.mean (c - 1) j r2 r1 r3).2 (by omega)
              by_cases r4 : j < B.length
              · obtain ⟨e, e1, e2⟩ := nc
                exact shift _ _ ⟨e + 1, by omega, .ins e2 r4⟩ (by omega) (by omega)
              · obtain ⟨e, e1, e2⟩ := nc
                have := e2.fewer (c - 1 - 1) (by omega)
                exact shift _ _ (this.mono (by omega)) (by omega) (by omega)
      have h1 := sl.le; have h2 := sl.inA; have h3 := sl.inB
      refine ⟨fun i j hi hj hij => ⟨fun hn => ?_, fun h => ?_⟩, .inr ⟨s + d - 2 * k + (v - 1 - s), h3, h2, by omega⟩⟩
      · have : ∀ i j, i ≤ A.length → j ≤ B.length → i + d = j + 2 * k → Near A B d i j → i < v := by
          intro i
          induction i with
          | zero => intro j a1 a2 a3 a4; exact v0
          | succ i ih =>
            intro j a1 a2 a3 a4
            rcases steps _ _ a1 a2 a3 a4 with h | ⟨i0, j0, h, h', h1, e1, e2, e3⟩
            · omega
            · have : i0 = i := by omega
              subst this
              have := ih j0 (by omega) (by omega) (by omega) h1
              refine Classical.byContradiction fun r => ?_
              have r1 : v - 1 = i0 := by omega
              have r2 : s + d - 2 * k + (v - 1 - s) = j0 := by omega
              refine sl.stop (by omega) (by omega) ?_
              simp only [r1, show s + d - 2 * k + (i0 - s) = j0 by omega]; exact e3
        exact this i j hi hj hij hn
      · have n1 := sl.near n0 (v - 1 - s) (by omega)
        refine Near.diag (v - 1 - i) ?_
        rw [show i + (v - 1 - i) = s + (v - 1 - s) by omega, show j + (v - 1 - i) = s + d - 2 * k + (v - 1 - s) by omega]; exact n1
/-- every way from a place to the end -/
theorem Reach.along {A B : List Line} (s : List Step) : ∀ {i j e}, Reach A B i j e → old s = A.drop i → new s = B.drop j → Level id s → Reach A B A.length B.length (e + changes s) := by
  have cons : ∀ {X : List Line} {n l t}, l :: t = X.drop n → ∃ h : n < X.length, X[n] = l ∧ t = X.drop (n + 1) := by
    intro X n l t h
    have hn : n < X.length := Classical.byContradiction fun q => by rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
    rw [List.drop_eq_getElem_cons hn] at h; cases h; exact ⟨hn, rfl, rfl⟩
  induction s with
  | nil =>
    intro i j e h h1 h2 _
    have := h.le
    have a1 := congrArg List.length h1; have a2 := congrArg List.length h2; simp [old, new] at a1 a2
    rw [show A.length = i by omega, show B.length = j by omega]; exact h
  | cons c s ih =>
    intro i j e h h1 h2 hl
    cases c with
    | keep l m =>
      obtain ⟨p1, p2, p3⟩ := cons h1
      obtain ⟨q1, q2, q3⟩ := cons h2
      have lm : l = m := hl.1
      exact ih (.keep p1 q1 h (by rw [p2, q2, lm])) p3 q3 hl.2
    | swap d a =>
      have dels : ∀ (d t : List Line) {i e}, Reach A B i j e → d ++ t = A.drop i → ∃ i', Reach A B i' j (e + d.length) ∧ t = A.drop i' := by
        intro d; induction d with
        | nil => intro t i e h h1; exact ⟨i, h, h1⟩
        | cons l d ih' =>
          intro t i e h h1; obtain ⟨p1, p2, p3⟩ := cons h1; obtain ⟨i', h3, h4⟩ := ih' t (.del h p1) p3
          exact ⟨i', by rw [show e + (l :: d).length = e + 1 + d.length by simp; omega]; exact h3, h4⟩
      have inss : ∀ (a t : List Line) {i j e}, Reach A B i j e → a ++ t = B.drop j → ∃ j', Reach A B i j' (e + a.length) ∧ t = B.drop j' := by
        intro d; induction d with
        | nil => intro t i j e h h1; exact ⟨j, h, h1⟩
        | cons l d ih' =>
          intro t i j e h h1; obtain ⟨p1, p2, p3⟩ := cons h1; obtain ⟨i', h3, h4⟩ := ih' t (.ins h p1) p3
          exact ⟨i', by rw [show e + (l :: d).length = e + 1 + d.length by simp; omega]; exact h3, h4⟩
      obtain ⟨i', h3, h4⟩ := dels d (old s) h h1
      obtain ⟨j', h5, h6⟩ := inss a (new s) h3 h2
      have := ih h5 h4 h6 hl
      rw [changes, show e + (d.length + a.length + changes s) = e + d.length + a.length + changes s by omega]; exact this
/-- one step back from a place that can be reached by `d` changes -/
theorem Near.back {A B d i j k} (h : Near A B d i j) (hk : i + d = j + 2 * k) (h0 : ¬ (i = 0 ∧ j = 0)) :
    (0 < d ∧ 0 < j ∧ k < d ∧ Near A B (d - 1) i (j - 1)) ∨ (0 < d ∧ 0 < i ∧ 0 < k ∧ Near A B (d - 1) (i - 1) j) ∨
      (0 < i ∧ 0 < j ∧ Near A B d (i - 1) (j - 1) ∧ ∃ (h : i - 1 < A.length) (h' : j - 1 < B.length), A[i - 1] = B[j - 1]) := by
  have bound : ∀ {e i j}, Reach A B i j e → ∃ m, m ≤ e ∧ i + e = j + 2 * m := fun h => h.parity
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨m, m1, m2⟩ := h2.parity
  by_cases he : e = d
  · subst he
    cases h2 with
    | zero => exact absurd ⟨rfl, rfl⟩ h0
    | del h' hi => obtain ⟨m', m3, m4⟩ := h'.parity; exact .inr (.inl ⟨by omega, by omega, by omega, _, by omega, h'⟩)
    | ins h' hj => obtain ⟨m', m3, m4⟩ := h'.parity; exact .inl ⟨by omega, by omega, by omega, _, by omega, h'⟩
    | keep hi hj h' he => exact .inr (.inr ⟨by omega, by omega, ⟨_, Nat.le_refl _, h'⟩, hi, hj, he⟩)
  · by_cases hj : 0 < j
    · obtain ⟨e', e1, e2⟩ := h2.less (j - 1) (by omega)
      obtain ⟨m', m3, m4⟩ := e2.parity
      exact .inl ⟨by omega, hj, by omega, e', by omega, e2⟩
    · obtain ⟨e', e1, e2⟩ := h2.fewer (i - 1) (by omega)
      obtain ⟨m', m3, m4⟩ := e2.parity
      exact .inr (.inl ⟨by omega, by omega, by omega, e', by omega, e2⟩)
