-- uses: MemPrint
/-! ### `~`, `match`, `sub` and `gsub` -/
theorem needed_eq (o : Option Pat) (st : Awk) : needed o st = match o with | some p => .ok (p, st) | none => .error .pattern := by cases o <;> rfl
/-- first the pattern -/
theorem Sim.pat {c s st d e u F R} {f : Pat × Awk → Except Reason (β × Awk)} (S : State c s st) (t2 : Str s.h d e u) (l2 : Live s d e)
    (q : ∀ p, awkPattern u = some p → State c (patR s d e).s st → Grow s (patR s d e).s → Slot c.n (patR s d e).s.v (patR s d e).a u p → Sim c F (f (p, st)) R) :
    Sim c (if (patR s d e).e != 0 then patR s d e else F) ((needed (awkPattern u) st).bind f) R := by
  rcases patR_eq S t2 l2 with z | ⟨z1, z2⟩ | ⟨z1, P, z2, S2, g2, sl⟩
  · rw [z, if_pos (by decide)]; exact .inr (.inl z)
  · rw [z1, if_pos (by decide), z2]; exact .inr (.inr z1)
  · rw [z1, if_neg (by decide), needed_eq, z2]; exact q P z2 S2 g2 sl
theorem fitsR_eq {c s st a b d e w u} (S : State c s st) (no : Bool) (t1 : Str s.h a b w) (l1 : Live s a b) (t2 : Str s.h d e u) (l2 : Live s d e) :
    Sim c (fitsR s (if no then 1 else 0) a b d e) ((needed (awkPattern u) st).bind fun (p, st) => .ok (truth ((firstMatch p w 0).isSome != no), st)) (Gives s) := by
  rw [fitsR]; dsimp only
  refine Sim.pat S t2 l2 fun p _ S1 g1 sl => ?_
  generalize patR s d e = r at S1 g1 sl ⊢
  have L1 := S1.laid
  obtain ⟨⟨F1, _⟩, F3⟩ := sl.find L1.few (g1.keep.str t1 (.inl (l1.below S.laid))) L1.short 0 rfl (Nat.zero_le _)
  generalize first r.s.h r.a a a b r.s.v = g at F1 F3 ⊢
  obtain ⟨S2, g2⟩ := S1.cache (Keep.refl _ _ _) F1
  have k0 : (g.k == 0) = !(firstMatch p w 0).isSome := by
    cases q : firstMatch p w 0 with
    | none => rw [q] at F3; have F3 : g.k = 0 := F3; rw [F3]; rfl
    | some => rw [q] at F3; simpa using F3.1
  rw [k0]
  refine Sim.ok rfl S2 ⟨g1.trans g2, ?_⟩
  cases (firstMatch p w 0).isSome <;> cases no <;> exact ⟨rfl, by decide, by decide⟩
theorem rnames : ownVars[8]? = some (txt "RSTART") ∧ ownVars[9]? = some (txt "RLENGTH") ∧ txt "RSTART" ≠ txt "NF" ∧ txt "RLENGTH" ≠ txt "NF" := by decide
theorem not5 {c s st i x} (S : State c s st) (h : c.names[i]? = some x) (i0 : 0 < i) (i12 : i < 12) : s.at (12 + 3 * i) ≠ 5 := fun e => by
  have := (S.arrays.kinds _ _ i0 h).1; rw [S.plain h i12, e] at this; exact absurd this (by decide)
theorem setVar_eq {c s st x y i} (S : State c s st) (h : c.names[i]? = some x) (i12 : i < 12) (nx : ¬ x = txt "NF") : setVar x y st = .ok ((), { st with vars := store st.vars x y }) := by
  show (if x = txt "NF" then _ else (do if (look (← get).arrays x).isSome then stop .program else modify fun s => { s with vars := store s.vars x y }) : M Unit) st = _
  rw [if_neg nx]
  show (if (look st.arrays x).isSome then stop .program else modify fun s => { s with vars := store s.vars x y } : M Unit) st = _
  rw [S.plain h i12]; rfl
theorem matchR_eq {c s st a b d e w u} (S : State c s st) (t1 : Str s.h a b w) (l1 : Live s a b) (t2 : Str s.h d e u) (l2 : Live s d e) :
    Sim c (matchR s a b d e) ((needed (awkPattern u) st).bind fun (p, st) =>
      let v : Int × Int := match firstMatch p w 0 with | some (i, j) => (i + 1, j - i) | none => (0, -1)
      (setVar (txt "RSTART") (.num v.1) st).bind fun (_, st) => (setVar (txt "RLENGTH") (.num v.2) st).bind fun (_, st) => .ok (.num v.1, st)) (Gives s) := by
  rw [matchR]; dsimp only
  refine Sim.pat S t2 l2 fun p _ S1 g1 sl => ?_
  generalize patR s d e = r at S1 g1 sl ⊢
  have L1 := S1.laid
  have t1' := g1.keep.str t1 (.inl (l1.below S.laid))
  have le1 := t1'.le; have hs := L1.hsize
  obtain ⟨⟨F1, _⟩, F3⟩ := sl.find L1.few t1' L1.short 0 rfl (Nat.zero_le _)
  generalize first r.s.h r.a a a b r.s.v = g at F1 F3 ⊢
  obtain ⟨S2, g2⟩ := S1.cache (Keep.refl _ _ _) F1
  dsimp only
  generalize hv : (match firstMatch p w 0 with | some (i, j) => ((i : Int) + 1, (j : Int) - i) | none => (0, -1) : Int × Int) = v
  have nums : IsNum (if (g.k == 0) = true then 0 else b + 1 - g.k - a + 1) v.1 ∧ IsNum (if (g.k == 0) = true then 0 - 1 else g.t - (b + 1 - g.k)) v.2 := by
    cases q : firstMatch p w 0 with
    | none => rw [q] at F3 hv; have F3 : g.k = 0 := F3; rw [F3, ← hv]; exact (⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩ : IsNum 0 0 ∧ IsNum (0 - 1) (-1))
    | some xy =>
      obtain ⟨x, y⟩ := xy
      rw [q] at F3 hv; obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F3
      rw [if_neg (by simpa using f1), if_neg (by simpa using f1), ← hv]; dsimp only
      have e1 : (b + 1 - g.k - a).toNat = x := by rw [sub_nat _ _ (by omega)]; omega
      have e2 : (b + 1 - g.k - a + 1).toNat = x + 1 := by rw [add_nat _ _ (by rw [e1]; simp only [UInt64.reduceToNat]; omega), e1]; rfl
      have e3 : (g.t - (b + 1 - g.k)).toNat = y - x := by rw [sub_nat _ _ (by omega)]; omega
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  generalize (if (g.k == 0) = true then 0 else b + 1 - g.k - a + 1) = i at nums ⊢
  generalize (if (g.k == 0) = true then 0 - 1 else g.t - (b + 1 - g.k)) = j at nums ⊢
  have rn := rnames
  have n8 : c.names[(8 : UInt64).toNat]? = some (txt "RSTART") := by show c.names[8]? = _; rw [L1.names12 (by decide)]; exact rn.1
  have n9 : c.names[(9 : UInt64).toNat]? = some (txt "RLENGTH") := by show c.names[9]? = _; rw [L1.names12 (by decide)]; exact rn.2.1
  obtain ⟨S3, g3⟩ := S2.setv (k := 2) (a := i) (b := 0) (y := .num v.1) n8 (by decide) ⟨rfl, nums.1⟩ (not5 S2 n8 (by decide) (by decide))
  obtain ⟨S4, g4⟩ := S3.setv (k := 2) (a := j) (b := 0) (y := .num v.2) n9 (by decide) ⟨rfl, nums.2⟩ (not5 S3 n9 (by decide) (by decide))
  rw [setVar_eq S2 n8 (by decide) rn.2.2.1]; dsimp only [Except.bind]; rw [setVar_eq S3 n9 (by decide) rn.2.2.2]; dsimp only [Except.bind]
  exact Sim.ok rfl S4 ⟨(((g1.trans g2).trans g3).trans g4), rfl, nums.1⟩
/-! ### The new text -/
theorem Keep.str2 {h h' : Buf} {a b : Nat} (k : Keep h h' a b) {i e l} (s : Str h i e l) (q : e.toNat ≤ a) : Str h' i e l := k.str s (.inl q)
theorem rep_cut {h : Buf} {t1 t u : UInt64} {n j : Nat} (s : Str h t1 t (List.replicate n 92)) (hu : u.toNat = t1.toNat + j) (hj : j ≤ n) : Str h t1 u (List.replicate j 92) := by
  have := s.piece t1 u 0 j rfl hu (Nat.zero_le _) (by simpa using hj)
  exact this.of_eq (by simp [Nat.min_eq_left hj])
/-- what `newAt` has written: the text w from t1 on -/
structure Put' (h : Buf) (t1 m : UInt64) (w : Bytes) (r : Join) : Prop where
  small : r.ok = 0 ∨ r.ok = 1
  fine : r.ok = 1 → Str r.h t1 r.t w ∧ Keep h r.h t1.toNat 2000000 ∧ r.t.toNat ≤ m.toNat
theorem Put'.full {h t1 m w h' t} : Put' h t1 m w ⟨h', t, 0⟩ := ⟨.inl rfl, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
theorem Put'.before {h h' t1 t2 m v w r} (s : Str h' t1 t2 v) (k : Keep h h' t1.toNat 2000000) (p : Put' h' t2 m w r) : Put' h t1 m (v ++ w) r := by
  refine ⟨p.small, fun z => ?_⟩
  obtain ⟨p1, p2, p3⟩ := p.fine z
  have := s.1
  exact ⟨(p2.str2 s (Nat.le_refl _)).join p1, (k.trans p2).wide _ _ (by omega) (by omega), p3⟩
theorem newAt_eq {e a b mm : UInt64} {mt : Bytes} {T0 : Nat} (m2 : mm.toNat ≤ 2000000) (l : Bytes) : ∀ (n : Nat) (k i t1 t : UInt64) (K : Nat) (h : Buf), h.length = 2000000 → Str h i e l → Str h a b mt → e.toNat ≤ T0 → b.toNat ≤ T0 → T0 ≤ t1.toNat →
    Str h t1 t (List.replicate K 92) → k.toNat = K → t.toNat ≤ mm.toNat → l.length < n → Put' h t1 mm (newText mt K l) (newAt n k i e a b t mm h) := by
  induction l with
  | nil =>
    intro n k i t1 t K h hl s _ _ _ _ sk _ tm hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [newAt, if_pos (by simp [s.nil.2])]
    exact ⟨.inr rfl, fun _ => ⟨by rw [newText]; exact sk, Keep.refl _ _ _, tm⟩⟩
  | cons c l ih =>
    intro n k i t1 t K h hl s sm he hb ht sk hk tm hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨c1, c2, c3, c4⟩ := s.cons
    have lm := sm.len; have lm' := sm.le; have l1 := sk.1; rw [List.length_replicate] at l1
    simp only [List.length_cons] at hn
    have b1 : (b - a + 1).toNat = mt.length + 1 := by rw [add_nat _ _ (by rw [lm]; simp only [UInt64.reduceToNat]; omega), lm]; rfl
    rw [newAt, if_neg (by simp [c1])]
    by_cases room : b - a + 1 < mm - t
    rotate_left
    · rw [if_pos (by simpa using room)]; exact Put'.full
    rw [if_neg (by simpa using room)]
    rw [lt64, b1, sub_nat _ _ tm] at room
    dsimp only
    rw [c2, bne, byte_is c 92 (by decide), byte_is c 38 (by decide), show (92 : UInt64).toUInt8 = 92 from rfl, show (38 : UInt64).toUInt8 = 38 from rfl, newText]
    have t11 : (t + 1).toNat = t.toNat + 1 := (add3 (t := t) (by omega)).1
    have sh : h.length < 2 ^ 32 := by omega
    by_cases q : c = 92
    · rw [if_pos q, if_pos (by simpa using q)]
      have kk := bset_keep h t 92
      have := sk.push 92 (by omega) sh
      have := ih n (k + 1) (i + 1) t1 (t + 1) (K + 1) _ (by rw [bset_len]; exact hl) (kk.str2 c3 (by omega)) (kk.str2 sm (by omega)) he hb ht (this.of_eq (by rw [List.replicate_succ'])) (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), hk]; rfl) (by omega) (by omega)
      exact this.before (v := []) (Str.empty (by rw [bset_len]; omega)) (kk.wide _ _ (by omega) (by omega))
    rw [if_neg q, if_neg (show ¬ decide (c = 92) = true by simpa using q)]
    by_cases q1 : c = 38
    rotate_left
    · rw [if_neg q1, if_pos (show (!decide (c = 38)) = true by simpa using q1)]
      have kk := bset_keep h t c.toUInt64
      have p := ih n 0 (i + 1) (t + 1) (t + 1) 0 _ (by rw [bset_len]; exact hl) (kk.str2 c3 (by omega)) (kk.str2 sm (by omega)) he hb (by omega) (Str.empty (by rw [bset_len]; omega)) rfl (by omega) (by omega)
      exact p.before (sk.push c (by omega) sh) (kk.wide _ _ (by omega) (by omega))
    rw [if_pos q1, if_neg (show ¬ (!decide (c = 38)) = true by simpa using q1)]
    have k2 : (k / 2).toNat = K / 2 := by rw [UInt64.toNat_div, hk]; rfl
    have k3 : (k - k / 2).toNat = K - K / 2 := by rw [sub_nat _ _ (by omega), k2, hk]
    have ut : (t - (k - k / 2)).toNat = t1.toNat + K / 2 := by rw [sub_nat _ _ (by omega), k3]; omega
    generalize t - (k - k / 2) = u at ut ⊢
    have odd : (k % 2 == 1) = decide (K % 2 = 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, hk]; rfl
    rw [odd]
    have s1 := rep_cut sk ut (by omega)
    by_cases q2 : K % 2 = 1
    · rw [if_pos q2, if_pos (by simpa using q2)]
      have kk := bset_keep h u 38
      have u1 : (u + 1).toNat = u.toNat + 1 := (add3 (t := u) (by omega)).1
      have p := ih n 0 (i + 1) (u + 1) (u + 1) 0 _ (by rw [bset_len]; exact hl) (kk.str2 c3 (by omega)) (kk.str2 sm (by omega)) he hb (by omega) (Str.empty (by rw [bset_len]; omega)) rfl (by omega) (by omega)
      exact p.before (s1.push 38 (by omega) sh) (kk.wide _ _ (by omega) (by omega))
    · rw [if_neg q2, if_neg (by simpa using q2)]
      obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
      rw [hN]
      have u1 : (u + (b - a)).toNat = u.toNat + mt.length := by rw [add_nat _ _ (by omega), lm]
      obtain ⟨a1, a2⟩ := again_eq mt N a b u h sm (by omega) sh (by omega) (.inl (by omega)) _ u1
      have p := ih n 0 (i + 1) (u + (b - a)) (u + (b - a)) 0 _ (a2.1.trans hl) (a2.str2 c3 (by omega)) (a2.str2 sm (by omega)) he hb (by omega) (Str.empty (by rw [a2.1]; omega)) rfl (by omega) (by omega)
      exact p.before ((a2.str2 s1 (Nat.le_refl _)).join a1) (a2.wide _ _ (by omega) (by omega))
/-- what `replAt` has written: the text w.1 from t on, for w.2 matches -/
structure Repl' (n0 : Nat) (h v : Buf) (t m : UInt64) (K : Nat) (w : Bytes × Nat) (r : Repl) : Prop where
  small : r.ok = 0 ∨ r.ok = 1
  fine : r.ok = 1 → Str r.h t r.t w.1 ∧ Keep h r.h t.toNat 2000000 ∧ r.t.toNat ≤ m.toNat ∧ Same' n0 v r.b ∧ r.k.toNat = K + w.2
theorem Repl'.full {n0 h v t m K w h' b t' k} : Repl' n0 h v t m K w ⟨h', b, t', k, 0⟩ := ⟨.inl rfl, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
theorem Repl'.before {n0 h h' v v' t t2 m K K' j a w r} (s : Str h' t t2 a) (k : Keep h h' t.toNat 2000000) (V : Same' n0 v v') (hK : K' + w.2 = K + j) (p : Repl' n0 h' v' t2 m K' w r) : Repl' n0 h v t m K (a ++ w.1, j) r := by
  refine ⟨p.small, fun z => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := p.fine z
  have := s.1
  exact ⟨(p2.str2 s (Nat.le_refl _)).join p1, (k.trans p2).wide _ _ (by omega) (by omega), p3, V.trans p4, by rw [p5]; exact hK⟩
theorem restAt_eq {n0 h v b a e t m k w} (hl : h.length = 2000000) (m2 : m.toNat ≤ 2000000) (s : Str h a e w) (he : e.toNat ≤ t.toNat) (tm : t.toNat ≤ m.toNat) (V : Same' n0 v b) : Repl' n0 h v t m k.toNat (w, 0) (restAt a e t m k b h) := by
  have ls := s.len; have le := s.le
  rw [restAt]
  by_cases rm : e - a < m - t
  rotate_left
  · rw [if_pos (by simpa using rm)]; exact Repl'.full
  rw [if_neg (by simpa using rm)]
  rw [lt64, ls, sub_nat _ _ tm] at rm
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hN]
  have u1 : (t + (e - a)).toNat = t.toNat + w.length := by rw [add_nat _ _ (by omega), ls]
  obtain ⟨a1, a2⟩ := again_eq w N a e t h s (by omega) (by omega) (by omega) (.inl (by omega)) _ u1
  exact ⟨.inr rfl, fun _ => ⟨a1, a2.wide _ _ (Nat.le_refl _) (by omega), by dsimp only; omega, V, rfl⟩⟩
theorem replAt_eq {n0 : Nat} {s w u : Bytes} {P : Pat} {i e z p q mm : UInt64} {T0 : Nat} (all : Bool) (m2 : mm.toNat ≤ 2000000) (he : e.toNat ≤ T0) (hq : q.toNat ≤ T0) (n : Nat) :
    ∀ (N : Nat) (a t k : UInt64) (A : Nat) (f : Bool) (v h : Buf), 2 * (w.length - A) + (if f then 1 else 2) ≤ n → n ≤ N → h.length = 2000000 → Str h i e w → Str h p q u → a.toNat = i.toNat + A → A ≤ w.length → T0 ≤ t.toNat → t.toNat ≤ mm.toNat →
      k.toNat + n < 2 ^ 40 → Slot n0 v z s P → Same' n0 v v →
      Repl' n0 h v t mm k.toNat (replaceFrom P u w all n A f) (replAt N (if all then 1 else 0) z i a e (if f then 1 else 0) p q t mm k v h) := by
  induction n with
  | zero => intro N a t k A f v h hn; split at hn <;> omega
  | succ n ih =>
    intro N a t k A f v h hn hN hl s0 su ha hA ht tm hk S V0
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    have l0 := s0.le
    have sh : h.length < 2 ^ 32 := by omega
    rw [replAt, replaceFrom]; dsimp only
    obtain ⟨⟨F1, F2⟩, F3⟩ := S.find V0.small s0 sh A ha hA
    generalize first h z i a e v = g at F1 F2 F3 ⊢
    have V1 : Same' n0 g.b g.b := ⟨F1.cached, F1.small, fun _ _ => rfl⟩
    cases fm : firstMatch P w A with
    | none =>
      rw [fm] at F3; have F3 : g.k = 0 := F3
      rw [if_pos (show (g.k == 0) = true by simpa using F3)]
      have sr : Str h a e (w.drop A) := (cut_eq s0 a e A w.length ha (by omega) hA (Nat.le_refl _)).of_eq (by rw [cutText, List.take_of_length_le (by simp)])
      exact restAt_eq hl m2 sr (by omega) tm F1
    | some xy =>
      obtain ⟨x, y⟩ := xy
      rw [fm] at F3; obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F3
      rw [if_neg (show ¬ (g.k == 0) = true by simpa using f1)]; dsimp only
      generalize e + 1 - g.k = X at f2 ⊢
      generalize g.t = Y at f3 ⊢
      have t1 : (((if f then 1 else 0 : UInt64) == 1 && X == a) && Y == a) = decide (f = true ∧ x = A ∧ y = A) := by
        have e1 : (X == a) = decide (x = A) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; omega
        have e2 : (Y == a) = decide (y = A) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; omega
        rw [e1, e2]; cases f <;> simp
      rw [t1]
      by_cases again' : f = true ∧ x = A ∧ y = A
      · rw [if_pos again', if_pos (show decide (f = true ∧ x = A ∧ y = A) = true by simpa using again')]
        have ff := again'.1; subst ff
        rw [if_pos rfl] at hn
        by_cases en : A < w.length
        rotate_left
        · rw [if_neg en, if_pos (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, lt64]; omega)]
          exact ⟨.inr rfl, fun _ => ⟨Str.empty (by show t.toNat ≤ h.length; omega), Keep.refl _ _ _, tm, F1, rfl⟩⟩
        rw [if_pos en, if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, lt64]; omega)]
        by_cases rm : 1 < mm - t
        rotate_left
        · rw [if_pos (by simpa using rm)]; exact Repl'.full
        rw [if_neg (by simpa using rm)]
        rw [lt64, sub_nat _ _ tm] at rm; simp only [UInt64.reduceToNat] at rm
        have a1 : (a + 1).toNat = a.toNat + 1 := (add3 (t := a) (by omega)).1
        have t1 : (t + 1).toNat = t.toNat + 1 := (add3 (t := t) (by omega)).1
        have kk := bset_keep h t (bget h a)
        have one := cut_eq s0 a (a + 1) A (A + 1) ha (by omega) (by omega) (by omega)
        have cp : Str (bset h t (bget h a)) t (t + 1) (cutText w A (A + 1)) := by
          have hc : cutText w A (A + 1) = [w[A]] := by rw [cutText, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons en]; rfl
          rw [hc] at one ⊢
          exact Str.one _ (by rw [bset_len]; omega) (by rw [bset_len]; exact sh) (by rw [bset_get _ _ _ (by omega)]; exact one.cons.2.1)
        have r := ih N (a + 1) (t + 1) k (A + 1) false g.b _ (by rw [if_neg (by decide)]; omega) (by omega) (by rw [bset_len]; exact hl) (kk.str2 s0 (by omega)) (kk.str2 su (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) F2 V1
        exact r.before cp (kk.wide _ _ (Nat.le_refl _) (by omega)) F1 rfl
      rw [if_neg again', if_neg (show ¬ decide (f = true ∧ x = A ∧ y = A) = true by simpa using again')]
      have xl : (X - a).toNat = x - A := by rw [sub_nat _ _ (by omega)]; omega
      by_cases rm : X - a < mm - t
      rotate_left
      · rw [if_pos (show (!decide (X - a < mm - t)) = true by simpa using rm)]; split <;> exact Repl'.full
      rw [if_neg (show ¬ (!decide (X - a < mm - t)) = true by simpa using rm)]
      rw [lt64, xl, sub_nat _ _ tm] at rm
      obtain ⟨M, hM, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
      rw [hM]
      have c1 := cut_eq s0 a X A x ha f2 f4 (by omega)
      have cl := c1.le
      have u1 : (t + (X - a)).toNat = t.toNat + (cutText w A x).length := by rw [add_nat _ _ (by omega), c1.len]
      obtain ⟨a1, a2⟩ := again_eq _ M a X t h c1 (by omega) sh (by omega) (.inl (by omega)) _ u1
      generalize again M a X t h = h2 at a1 a2 ⊢
      have a3 := a1.le
      have a2 := a2.wide t.toNat 2000000 (Nat.le_refl _) (by omega)
      have hl2 : h2.length = 2000000 := a2.1.trans hl
      have su2 := a2.str2 su (by omega)
      have sul := su2.le
      have s02 := a2.str2 s0 (by omega)
      have p2 := newAt_eq (T0 := T0) m2 u M 0 p (t + (X - a)) (t + (X - a)) 0 h2 hl2 su2 (cut_eq s02 X Y x y f2 f3 f5 f6) hq (by omega) (by omega) (Str.empty (by omega)) rfl (by omega) (by omega)
      generalize newAt M 0 p q X Y (t + (X - a)) mm h2 = j at p2 ⊢
      by_cases ok : j.ok = 1
      rotate_left
      · rw [if_pos (show (j.ok != 1) = true by simpa using ok)]; split <;> exact Repl'.full
      rw [if_neg (show ¬ (j.ok != 1) = true by simpa using ok)]
      obtain ⟨p3, p4, p5⟩ := p2.fine ok
      have p6 := p3.le
      have hl3 : j.h.length = 2000000 := p4.1.trans hl2
      have k5 := (a2.trans p4).wide t.toNat 2000000 (by omega) (by omega)
      have new := (p4.str2 a1 (Nat.le_refl _)).join p3
      have k1 : (k + 1).toNat = k.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
      have s3 := k5.str2 s0 (by omega)
      cases all with
      | true =>
        rw [if_pos rfl, if_pos (show ((if true = true then 1 else 0 : UInt64) == 1) = true by decide)]
        have r := ih N Y j.t (k + 1) y true g.b j.h (by rw [if_pos rfl]; cases f with
          | true => rw [if_pos rfl] at hn; have : y ≠ A := fun z => again' ⟨rfl, by omega, z⟩; omega
          | false => rw [if_neg (by decide)] at hn; omega) (by omega) hl3 s3 (k5.str2 su (by omega)) f3 f6 (by omega) p5 (by omega) F2 V1
        exact r.before new k5 F1 (by rw [k1]; omega)
      | false =>
        rw [if_neg (by decide), if_neg (show ¬ ((if false = true then 1 else 0 : UInt64) == 1) = true by decide)]
        have sr : Str j.h Y e (w.drop y) := (cut_eq s3 Y e y w.length f3 (by omega) f6 (Nat.le_refl _)).of_eq (by rw [cutText, List.take_of_length_le (by simp)])
        have r := restAt_eq (k := k + 1) hl3 m2 sr (by omega) p5 V1
        exact r.before new k5 F1 (by rw [k1]; rfl)
theorem replaceFrom_le (P : Pat) (r w : Bytes) (all : Bool) (n : Nat) : ∀ a u, (replaceFrom P r w all n a u).2 ≤ n := by
  induction n with
  | zero => intro a u; exact Nat.le_refl _
  | succ n ih =>
    intro a u; rw [replaceFrom]
    cases firstMatch P w a with
    | none => exact Nat.zero_le _
    | some xy =>
      dsimp only
      split
      · split
        · exact Nat.le_succ_of_le (ih _ _)
        · exact Nat.zero_le _
      · split
        · exact Nat.succ_le_succ (ih _ _)
        · exact Nat.succ_le_succ (Nat.zero_le _)
/-- `sub` and `gsub` behind their arguments -/
def putNew (all : Bool) (x : Left) (P : Pat) (r w : Bytes) (st : Awk) : Except Reason (Val × Awk) :=
  let (w', k) := replaceFrom P r w all (2 * w.length + 2) 0 false
  (if k ≠ 0 then x.set (.str w') st else .ok ((), st)).bind fun (_, st) => .ok (.num k, st)
theorem subR_eq {c s st d e p q l i j u r} {x : Left} (S : State c s st) (all : Bool) (hx : IsLeft c s l i j x) (t1 : Str s.h d e u) (l1 : Live s d e) (t2 : Str s.h p q r) (l2 : Live s p q) :
    Sim c (subR s (if all then 1 else 0) d e p q l i j) ((x.get st).bind fun (y, st) => (needed (awkPattern u) st).bind fun (P, st) => putNew all x P r y.text st) (Gives s) := by
  rw [subR]; dsimp only
  refine Sim.step (getL_eq S hx) fun y st1 _ _ S1 ⟨g1, V⟩ => ?_
  dsimp only
  have e1 : ((needed (awkPattern u) st1).bind fun (P, st) => putNew all x P r y.text st) = (Except.ok (y.text, st1) : Except Reason (Bytes × Awk)).bind fun (w, st) => (needed (awkPattern u) st).bind fun (P, st) => putNew all x P r w st := rfl
  rw [e1]
  refine Sim.step (asText_eq S1 V) fun w st2 e2 _ S2 ⟨g2, _, t3, l3⟩ => ?_
  cases e2
  generalize asText (getL s l i j).s (getL s l i j).k (getL s l i j).a (getL s l i j).b = f at S2 g2 t3 l3 ⊢
  have g12 := g1.trans g2
  dsimp only
  refine Sim.pat S2 (g12.keep.str t1 (.inl (l1.below S.laid))) (l1.grow g12) fun P _ S3 g3 sl => ?_
  generalize patR f.s d e = v at S3 g3 sl ⊢
  have g13 := g12.trans g3
  have L := S3.laid
  have t2' := g13.keep.str t2 (.inl (l2.below S.laid)); have l2' := (l2.grow g13).below L
  have t3' := g3.keep.str t3 (.inl (l3.below S2.laid)); have l3' := (l3.grow g3).below L
  have hs := L.hsize; have tp := L.top; have hf := L.half; have t3l := t3'.le
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hN, bget_at' v.s 0 0 rfl, bget_at' v.s 1 1 rfl]
  have R := replAt_eq (n0 := c.n) (T0 := v.s.p) all tp l3' l2' (2 * y.text.length + 2) N f.a (v.s.at 0) 0 0 false v.s.v v.s.h (by rw [if_neg (by decide)]; omega) (by omega) hs t3' t2' rfl (Nat.zero_le _) (Nat.le_refl _) hf.2.1 (by simp only [UInt64.reduceToNat]; omega) sl S3.same
  rw [if_neg (by decide : ¬ false = true)] at R
  have cnt := replaceFrom_le P r y.text all (2 * y.text.length + 2) 0 false
  dsimp only; rw [putNew]
  generalize replaceFrom P r y.text all (2 * y.text.length + 2) 0 false = o at R cnt ⊢
  generalize replAt N (if all then 1 else 0) v.a f.a f.a f.b 0 p q (v.s.at 0) (v.s.at 1) 0 v.s.v v.s.h = z at R ⊢
  by_cases ok : z.ok = 1
  rotate_left
  · rw [if_pos (by simpa using ok)]; exact Sim.full _
  rw [if_neg (by simpa using ok)]
  obtain ⟨r1, r2, r3, r4, r5⟩ := R.fine ok
  have r5 : z.k.toNat = o.2 := by simpa using r5
  have r1l := r1.1
  have kn : IsNum z.k (o.2 : Int) := ⟨by omega, by omega⟩
  dsimp only
  have k0 : (z.k == 0) = decide (o.2 = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, r5]; rfl
  rw [k0]
  by_cases q0 : o.2 = 0
  · rw [if_pos (by simpa using q0), if_neg (by simpa using q0)]
    obtain ⟨S4, g4⟩ := S3.cache r2 r4
    exact Sim.ok rfl S4 ⟨g13.trans g4, rfl, by rw [q0]; exact ⟨by decide, by decide⟩⟩
  rw [if_neg (by simpa using q0), if_pos q0]
  obtain ⟨S4, g4⟩ := S3.cache (Keep.refl _ _ _) r4
  have a0 : (Mem.mk z.b v.s.h v.s.o).at 0 = v.s.at 0 := r4.cells 0 (by unfold Ctx.n; omega)
  have a1 : (Mem.mk z.b v.s.h v.s.o).at 1 = v.s.at 1 := r4.cells 1 (by unfold Ctx.n; omega)
  have p4 : (Mem.mk z.b v.s.h v.s.o).p = v.s.p := by unfold Mem.p; rw [a0]
  obtain ⟨S5, g5⟩ := S4.more (h' := z.h) (t := z.t) (by rw [p4]; exact r2) (by rw [p4]; show (v.s.at 0).toNat ≤ _; omega) (by rw [a1]; exact r3)
  have g15 := (g13.trans g4).trans g5
  have p5 : (heapTo z.b z.h v.s.o z.t).p = z.t.toNat := by
    have vl := S4.laid.vsize
    unfold Mem.p; rw [heapTo, at_set _ _ _ _ _ _ (by show 0 < z.b.length; exact Nat.lt_of_le_of_lt (Nat.zero_le _) vl)]; rfl
  have V5 : IsV (heapTo z.b z.h v.s.o z.t) 3 (v.s.at 0) z.t (.str o.1) := ⟨rfl, r1, .inr ⟨by rw [(g4.trans g5).lo]; exact hf.1, by rw [p5]; exact Nat.le_refl _⟩⟩
  exact Sim.step (setL_eq S5 (hx.grow S g15) V5) fun _ st6 _ _ S6 g6 => Sim.ok rfl S6 ⟨g15.trans g6, rfl, kn⟩
