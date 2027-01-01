-- uses: PatchRead Alike
def ends (r : UInt8 × List UInt8) : List UInt8 := r.2 ++ [r.1]
/-- **the loop does what `applied` says** -/
theorem run_eq {x : List UInt8} {d e k lf rv : UInt64} (u lo bk : Bool) (hk : (k == 1) = u) (hl : (lf == 1) = lo) (hr : (rv == 1) = bk) (hr0 : (rv == 0) = !bk) (n : Nat) : ∀ (f p i g c s : UInt64) (o P F : List UInt8) (S : Bool), Seg x p e P → Seg x f d F → 0 < p.toNat → 0 < f.toNat → P.length < n → o.length + P.length + F.length < 2 ^ 32 →
    i.toNat + (cuts F).length < 2 ^ 41 → s = (if S then 1 else 0) → run n x d e k lf rv f p i g c s o = ends (applied u lo bk (joined (cuts P)) (cuts F) i.toNat g.toNat c.toNat S o) := by
  induction n with
  | zero => intro f p i g c s o P F S _ _ _ _ h; omega
  | succ n ih =>
    intro f p i g c s o P F S hp hf p0 f0 hn hsz hi hs
    have B : broken = (2, []) := rfl
    have U : unfit = (1, []) := rfl
    have cF : cuts F = [] ↔ F = [] := ⟨fun q => Classical.byContradiction fun r => cuts_ne r q, fun q => by rw [q]; rfl⟩
    rw [run]
    simp only
    have op := isOpen_eq x o (by omega)
    generalize isOpen x o = q at op
    have gc : (g == 0 && c == 0) = decide (g.toNat = 0 ∧ c.toNat = 0) := by rw [zero_nat, zero_nat, Bool.eq_iff_iff]; simp
    rw [eq_end hp]
    by_cases hP : P = []
    · subst hP
      rw [if_pos (by simp)]
      show _ = ends (applied u lo bk [] _ _ _ _ _ _)
      rw [applied]
      have c1 : (g != 0 || c != 0) = decide (g.toNat ≠ 0 ∨ c.toNat ≠ 0) := by rw [bne, bne, zero_nat, zero_nat, Bool.eq_iff_iff]; simp
      have c2 : (q == 1 && f != d) = decide (Open o ∧ cuts F ≠ []) := by rw [op, bne, eq_end hf, Bool.eq_iff_iff]; simp [cF]
      rw [c1, c2]
      simp only [decide_eq_true_eq]
      by_cases q1 : g.toNat ≠ 0 ∨ c.toNat ≠ 0
      · rw [if_pos q1, if_pos q1]; rfl
      rw [if_neg q1, if_neg q1]
      by_cases q2 : Open o ∧ cuts F ≠ []
      · rw [if_pos q2, if_pos q2]; rfl
      · rw [if_neg q2, if_neg q2, copy_all hf, cuts_flat]; rfl
    rw [if_neg (by simpa using hP)]
    obtain ⟨l, P', r1, r2, r3, r0, r4, r5⟩ := row_eq hp hP p0
    generalize row x p e = w at *
    rw [r3, applied, gc]
    simp only [decide_eq_true_eq]
    by_cases q1 : g.toNat = 0 ∧ c.toNat = 0
    · rw [if_pos q1, if_pos q1]
      rcases head_eq r1 p0 u hk hr hr0 with ⟨h1, h2⟩ | ⟨h, h1, h2, h3, h4, h5, h6, h7⟩
      · rw [h2, if_pos (by rw [h1]; rfl)]; rfl
      rw [h1, if_neg (by rw [h2]; decide)]
      simp only
      generalize head x k p w.z rv = H at *
      have lF : (cuts F).length ≤ F.length := by
        have := cuts_count F; exact this
      by_cases q2 : h.before < i.toNat
      · rw [if_pos (show H.a < i by rw [lt64]; omega), if_pos (by rfl), if_pos (.inl q2)]; rfl
      rw [if_neg (show ¬ H.a < i by rw [lt64]; omega)]
      have e1 : (H.a - i).toNat = h.before - i.toNat := by rw [sub_nat _ _ (by omega), h3]
      rcases pass_eq (len' x) (k := H.a - i) hf f0 (by have := hf.le; unfold len'; omega) with ⟨a1, a2⟩ | ⟨a1, a2, a3, F', a4, a5, a6⟩
      · rw [a2, if_pos (by rfl), if_pos (.inr (.inl (by omega)))]; rfl
      · rw [e1] at a1 a3 a5
        generalize pass (len' x) x f d (H.a - i) = v at *
        have em : ((cuts F).take (h.before - i.toNat)).flatten = [] ↔ ¬ i.toNat < h.before := by
          constructor
          · intro z q3
            have tn : (cuts F).take (h.before - i.toNat) ≠ [] := fun r => by have := congrArg List.length r; rw [List.length_take, Nat.min_eq_left a1, List.length_nil] at this; omega
            obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil tn
            have bn := cuts_some F b (List.mem_of_mem_take (by rw [ht]; exact List.mem_cons_self))
            rw [ht] at z; simp at z; exact bn z.1
          · intro z; rw [show h.before - i.toNat = 0 by omega]; rfl
        have c2 : (v == 0 || q == 1 && f != v) = decide (Open o ∧ i.toNat < h.before) := by
          rw [zero_nat, decide_eq_false (by omega), Bool.false_or, op, bne, Bool.eq_iff_iff]
          have := a3.empty_iff
          rw [em] at this
          simp [this]
        rw [c2]; simp only [decide_eq_true_eq]
        by_cases q3 : Open o ∧ i.toNat < h.before
        · rw [if_pos q3, if_pos (.inr (.inr q3))]; rfl
        · rw [if_neg q3, if_neg (by rintro (r | r | r); exact q2 r; omega; exact q3 r), copy_all a3]
          have fl := a3.le; have fl2 := a4.le; have fl3 := hf.le
          have := ih v w.j H.a H.g H.c H.s (o ++ ((cuts F).take (h.before - i.toNat)).flatten) P' F' h.between r2 a4 (by omega) a2 (by omega) (by rw [List.length_append]; omega) (by rw [a5, List.length_drop, h3]; omega) h6
          rw [this, a5, h3, h4, h5]
    rw [if_neg q1, if_neg q1]
    have gs : ((if (rv == 1) = true then c else g) == 0 && s == 1) = decide ((if bk = true then c.toNat = 0 else g.toNat = 0) ∧ S = true) := by
      rw [hr, hs, Bool.eq_iff_iff]; cases bk <;> cases S <;> simp [zero_nat]
    rw [gs]; simp only [decide_eq_true_eq]
    by_cases q2 : (if bk = true then c.toNat = 0 else g.toNat = 0) ∧ S = true
    · rw [if_pos q2, if_pos q2, show text "---\n" = unpack 8 0x0a2d2d2d by decide]
      rcases begins_eq 8 r1 p0 (s := 0x0a2d2d2d) with ⟨t, a1, a2, a3⟩ | ⟨a1, a2⟩
      · rw [a1, zero_nat, if_neg (by simp; omega), if_neg (by simp)]
        exact ih f w.j i g c 0 o P' F false r2 hf (by omega) f0 (by omega) (by omega) hi rfl
      · rw [a1, a2, if_pos (by rfl), if_pos rfl]; rfl
    rw [if_neg q2, if_neg q2]
    rcases sign_eq r1 p0 u hk hr with ⟨a1, a2⟩ | ⟨t, b, a1, a2, a3, a4, a5, a6⟩
    · rw [a1]
      generalize sign x k p w.z rv = y at *
      by_cases y0 : y.r = 0 ∨ y.r = w.z
      · rw [if_pos (by simpa using y0)]; rfl
      · obtain ⟨b1, b2, b3⟩ := a2.resolve_left (fun h => y0 (.inl h))
        rw [if_neg (by simpa using y0), if_neg (by simpa using b1), if_pos (by simp [b2, b3])]; rfl
    rw [a1]
    generalize sign x k p w.z rv = y at *
    have r0 : (y.r == 0 || y.r == w.z) = decide (b = []) := by rw [eq_end a4]; simp [a3]
    rw [r0, a2]
    simp only [decide_eq_true_eq]
    by_cases b0 : b = []
    · rw [if_pos b0, if_pos b0]; rfl
    rw [if_neg b0, if_neg b0]
    have s1 : ∀ k : UInt8, (t.toUInt64 == k.toUInt64) = decide (t = k) := fun k => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq t k
    rw [show (43 : UInt64) = (43 : UInt8).toUInt64 from rfl, show (45 : UInt64) = (45 : UInt8).toUInt64 from rfl, show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl, copy_all a4]
    simp only [bne, s1]
    have gn : ¬ g.toNat = 0 → (g - 1).toNat = g.toNat - 1 := fun h => by rw [sub_nat _ _ (by simp; omega)]; rfl
    have cn : ¬ c.toNat = 0 → (c - 1).toNat = c.toNat - 1 := fun h => by rw [sub_nat _ _ (by simp; omega)]; rfl
    by_cases t1 : t = 43
    · subst t1
      have c1 : (c == 0 || !(k == 1) && rv == 0 && !(g == 0)) = decide (c.toNat = 0 ∨ (!u) = true ∧ (!bk) = true ∧ g.toNat ≠ 0) := by rw [hk, hr0, zero_nat, zero_nat, Bool.eq_iff_iff]; simp [and_assoc]
      simp only [c1, op, decide_true, if_true, decide_eq_true_eq]
      by_cases q3 : c.toNat = 0 ∨ (!u) = true ∧ (!bk) = true ∧ g.toNat ≠ 0
      · rw [if_pos q3, if_pos q3]; rfl
      rw [if_neg q3, if_neg q3]
      by_cases q4 : Open o
      · rw [if_pos q4, if_pos q4]; rfl
      · rw [if_neg q4, if_neg q4, ih f w.j i g (c - 1) s (o ++ b) P' F S r2 hf (by omega) f0 (by omega) (by rw [List.length_append]; omega) hi hs, cn (fun z => q3 (.inl z))]
    rw [if_neg (by simpa using t1), if_neg t1]
    have t2 : t = 32 ∨ t = 45 := by rcases a5 with h | h | h; exact .inl h; exact absurd h t1; exact .inr h
    have c1 : (!decide (t = 45) && !decide (t = 32) || g == 0 || decide (t = 32) && c == 0 || !(k == 1) && rv == 1 && !(c == 0)) = decide (g.toNat = 0 ∨ t = 32 ∧ c.toNat = 0 ∨ (!u) = true ∧ bk = true ∧ c.toNat ≠ 0) := by
      rw [hk, hr, zero_nat, zero_nat, Bool.eq_iff_iff]; rcases t2 with rfl | rfl <;> simp [or_assoc, and_assoc]
    simp only [c1, op, decide_eq_true_eq]
    by_cases q3 : g.toNat = 0 ∨ t = 32 ∧ c.toNat = 0 ∨ (!u) = true ∧ bk = true ∧ c.toNat ≠ 0
    · rw [if_pos q3, if_pos q3]; rfl
    rw [if_neg q3, if_neg q3, eq_end hf]
    have g1 := gn (fun z => q3 (.inl z))
    by_cases hF : F = []
    · subst hF; rw [if_pos (by simp), if_pos (.inl (by simp [cuts]))]; rfl
    obtain ⟨a, F', b1, b2, b3, b4, b5⟩ := line_cut hf hF
    generalize nextLine (lineEnd (len' x) x f d) d = v at *
    have fl := b1.le; have fl2 := b2.le; have fl3 := hf.le
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
    rw [b3, List.length_cons] at hi
    have cmp : (if lf == 1 then alike 1099511627776 x f v y.r w.z else same (len' x) x f v y.r w.z) = (if asRead lo a = asRead lo b then 1 else 0 : UInt64) := by
      rw [hl, asRead, asRead]
      cases lo
      · simp only [Bool.false_eq_true, if_false]; exact same_seg b1 a4
      · simp only [if_true]; exact alike_eq 1099511627776 _ _ _ _ b1 a4 (by omega)
    rw [b3, cmp, List.head?_cons, List.tail_cons, Option.map_some]
    by_cases ab : asRead lo a = asRead lo b
    · rw [show (if asRead lo a = asRead lo b then 1 else 0 : UInt64) = 1 from if_pos ab]
      have c2 : (decide (F = []) || (1 : UInt64) == 0) = false := by simp [hF]
      simp only [c2, Bool.false_eq_true, if_false]
      have c3 : (decide (t = 32) && decide (Open o)) = decide (some (asRead lo a) ≠ some (asRead lo b) ∨ t = 32 ∧ Open o) := by rw [Bool.eq_iff_iff]; simp [ab]
      simp only [c3, decide_eq_true_eq]
      by_cases q4 : some (asRead lo a) ≠ some (asRead lo b) ∨ t = 32 ∧ Open o
      · rw [if_pos q4, if_pos q4]; rfl
      rw [if_neg q4, if_neg q4]
      by_cases t3 : t = 32
      · simp only [if_pos t3, List.headD_cons]
        rw [copy_all b1, ih v w.j (i + 1) (g - 1) (c - 1) s (o ++ a) P' F' S r2 b2 (by omega) (by omega) (by omega) (by rw [List.length_append]; omega) (by omega) hs, i1, g1, cn (fun z => q3 (.inr (.inl ⟨t3, z⟩)))]
      · simp only [if_neg t3]
        rw [ih v w.j (i + 1) (g - 1) c s o P' F' S r2 b2 (by omega) (by omega) (by omega) (by omega) (by omega) hs, i1, g1]
    · rw [if_pos (by simp [ab]), if_pos (.inl (by simpa using ab))]; rfl

theorem start_eq {x : List UInt8} {e : UInt64} (u w bk : Bool) {u' w' rv : UInt64} (hr : (rv == 1) = bk) (hr0 : (rv == 0) = !bk) (hu : (u' == 1) = u) (hw : (w' == 1) = w) (n : Nat) : ∀ (p : UInt64) (P : List UInt8), Seg x p e P → 0 < p.toNat → P.length < n →
    (firstPiece u w bk (joined (cuts P)) = none ∧ (start n x u' w' rv p e).k = 0) ∨ ∃ b Q, firstPiece u w bk (joined (cuts P)) = some (b, joined (cuts Q)) ∧ (start n x u' w' rv p e).k ≠ 0 ∧ ((start n x u' w' rv p e).k == 1) = b ∧ Seg x (start n x u' w' rv p e).p e Q ∧ 0 < (start n x u' w' rv p e).p.toNat ∧ Q.length ≤ P.length := by
  induction n with
  | zero => intro p P _ _ h; omega
  | succ n ih =>
    intro p P hp p0 hn
    rw [start, eq_end hp]
    by_cases hP : P = []
    · subst hP; rw [if_pos (by simp)]; exact .inl ⟨rfl, rfl⟩
    rw [if_neg (by simpa using hP)]
    obtain ⟨l, P', r1, r2, r3, r0, r4, r5⟩ := row_eq hp hP p0
    simp only
    generalize row x p e = z at *
    have ok : ∀ {h : Head} {q : Option Piece}, HeadIs h q → (h.ok == 1) = decide (q ≠ none) := fun H => by
      rcases H with ⟨h1, h2⟩ | ⟨_, h1, h2, _⟩ <;> rw [h2, h1] <;> simp
    have c1 : (u' == 1 && (unifiedHead x p z.z rv).ok == 1) = decide (u = true ∧ unifiedLine bk l ≠ none) := by rw [hu, ok (unified_eq r1 p0 hr), Bool.eq_iff_iff]; simp
    have c2 : (w' == 1 && (normalHead x p z.z rv).ok == 1) = decide (w = true ∧ normalLine bk l ≠ none) := by rw [hw, ok (normal_eq r1 hr0), Bool.eq_iff_iff]; simp
    have c3 : (decide (p < z.z) && (rd x p == 64 || rd x p == 60 || rd x p == 62)) = decide (l.head? = some 64 ∨ l.head? = some 60 ∨ l.head? = some 62) := by
      cases l with
      | nil => simp [r1.nil]
      | cons a l =>
        obtain ⟨g1, g2, _⟩ := r1.cons
        have s1 : ∀ k : UInt8, (a.toUInt64 == k.toUInt64) = decide (a = k) := fun k => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq a k
        rw [g2, show (64 : UInt64) = (64 : UInt8).toUInt64 from rfl, show (60 : UInt64) = (60 : UInt8).toUInt64 from rfl, show (62 : UInt64) = (62 : UInt8).toUInt64 from rfl, s1, s1, s1, Bool.eq_iff_iff]
        simp [g1, or_assoc]
    rw [r3, firstPiece, c1, c2, c3]
    simp only [decide_eq_true_eq]
    by_cases q1 : u = true ∧ unifiedLine bk l ≠ none
    · rw [if_pos q1, if_pos q1]; exact .inr ⟨true, P, by rw [r3], by simp, rfl, hp, p0, Nat.le_refl _⟩
    rw [if_neg q1, if_neg q1]
    by_cases q2 : w = true ∧ normalLine bk l ≠ none
    · rw [if_pos q2, if_pos q2]; exact .inr ⟨false, P, by rw [r3], by simp, rfl, hp, p0, Nat.le_refl _⟩
    rw [if_neg q2, if_neg q2]
    by_cases q3 : l.head? = some 64 ∨ l.head? = some 60 ∨ l.head? = some 62
    · rw [if_pos q3, if_pos q3]; exact .inl ⟨rfl, rfl⟩
    rw [if_neg q3, if_neg q3]
    rcases ih z.j P' r2 (by omega) (by omega) with h | ⟨b, Q, h1, h2, h3, h4, h5, h6⟩
    · exact .inl h
    · exact .inr ⟨b, Q, h1, h2, h3, h4, h5, by omega⟩
