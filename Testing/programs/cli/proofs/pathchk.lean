-- uses: Text Opts CellList Chars Say
/-- a character that may be in a file name everywhere: a letter, a digit, `.` 46, `_` 95, `-` 45; 47 is the slash -/
def portable (c : UInt8) : Bool := 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122 || 48 ≤ c && c ≤ 57 || c == 46 || c == 95 || c == 45
/-- the names between the slashes are short enough and have only such characters; `noDash`: none starts with `-` -/
def goodName (noDash : Bool) (a : List UInt8) : Bool := a.length ≤ 14 && a.all portable && !(noDash && a.head? == some 45)
def goodPath (noDash : Bool) (p : List UInt8) : Bool := p ≠ [] && p.length ≤ 255 && (cells (· == 47) [] p).all (goodName noDash)
/-- what is wrong first, reading from the left: 1 longer than 255, 2 a name longer than 14, 3 a name starts with `-`, 4 a character; 0: nothing.
`k`: characters since the last slash, `t`: all so far -/
def fault (noDash : Bool) : Nat → Nat → List UInt8 → Nat
  | _, _, [] => 0
  | k, t, c :: l => if 255 ≤ t then 1 else if c = 47 then fault noDash 0 (t + 1) l else if 14 ≤ k then 2 else if noDash ∧ k = 0 ∧ c = 45 then 3 else
      if portable c then fault noDash (k + 1) (t + 1) l else 4
def says (noDash : Bool) (p : List UInt8) : List UInt8 :=
  if p = [] then text ": empty name\n" else match fault noDash 0 0 p with
    | 1 => text ": longer than 255 bytes\n"
    | 2 => text ": a name longer than 14 bytes\n"
    | 3 => text ": a name starts with -\n"
    | _ => text ": a character that is not portable\n"
def complaint (noDash : Bool) (p : List UInt8) : List UInt8 := if goodPath noDash p then [] else text "pathchk: " ++ p ++ says noDash p
/-- the status and what goes to stderr; 112 is `p`, 80 `P` -/
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [112, 80] [] [] args with
  | some (l, p :: ps) =>
    if has 112 l then let e := (p :: ps).flatMap (complaint (has 80 l)); (if e = [] then 0 else 1, e) else (1, text "pathchk: only -p is supported\n")
  | _ => (1, text "usage: pathchk -p [-P] name..\n")
theorem portable_eq : ∀ c : UInt8, c ≠ 47 → (decide (65 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 90) || decide (97 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 122) || decide (45 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57) || c.toUInt64 == 95) = portable c := allBytes (by decide)
/-- `a` is the part of the name before i -/
theorem wrong_eq (q : Bool) {x : List UInt8} {j : UInt64} (hj : rd x j = 0) (l : List UInt8) : ∀ (n : Nat) (i k t : UInt64) (a : List UInt8), 0 ∉ l → Seg x i j l → l.length < n → k.toNat = a.length → goodName q a → t.toNat ≤ 255 →
    (wrongFrom n x (if q then 1 else 0) i k t != 0) = !(decide (t.toNat + l.length ≤ 255) && (cells (· == 47) a l).all (goodName q)) := by
  induction l with
  | nil =>
    intro n i k t a _ h hn _ ha ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp [wrongFrom, h.nil_eq, hj, cells, ha, ht]
  | cons c l ih =>
    intro n i k t a h0 h hn hk ha ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at h0; simp only [List.length_cons] at hn
    have ht' : (255 ≤ t) ↔ t.toNat = 255 := by rw [UInt64.le_iff_toNat_le]; simp; omega
    simp only [wrongFrom, g2]
    rw [if_neg (by simp [zero8, Ne.symm h0.1])]
    by_cases t1 : t.toNat = 255
    · rw [if_pos (ht'.2 t1)]; simp [t1]
    · have hs := num_succ t (by omega)
      rw [if_neg (fun r => t1 (ht'.1 r))]
      by_cases c1 : c = 47
      · subst c1
        rw [if_pos (by rfl), ih n _ 0 (t + 1) [] h0.2 g3 (by omega) rfl (by cases q <;> rfl) (by omega), hs, cells, if_pos (by rfl), List.all_cons, ha, Bool.true_and, List.length_cons, show t.toNat + 1 + l.length = t.toNat + (l.length + 1) by omega]
      · rw [if_neg (show ¬ (c.toUInt64 == 47) = true by simp [eqn, c1]), portable_eq c c1, cells, if_neg (show ¬ (c == 47) = true by simp [c1])]
        -- the name with one more character
        have hg : goodName q (a ++ [c]) = (!(decide (14 ≤ a.length) || q && a.isEmpty && c == 45) && portable c) := by
          unfold goodName at ha ⊢
          cases a with
          | nil =>
            by_cases r : c = 45
            · subst r; cases q <;> decide
            · cases hp : portable c <;> cases q <;> simp [hp, r]
          | cons b a =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at ha
            obtain ⟨⟨e1, e2⟩, e3⟩ := ha
            have e4 : (q && (b :: (a ++ [c])).head? == some 45) = false := by
              cases q
              · rfl
              · simpa using e3
            simp only [List.cons_append, e4, List.isEmpty_cons, Bool.and_false, Bool.false_and, Bool.or_false, Bool.not_false, Bool.and_true, List.all_cons, List.all_append, List.all_nil, List.length_cons, List.length_append, List.length_nil]
            simp only [List.all_cons] at e2; simp only [Bool.and_eq_true] at e2
            rw [e2.1, e2.2]; simp only [Bool.true_and]; congr 1; rw [Bool.eq_iff_iff]; simp; omega
        have hcond : (decide (14 ≤ k) || (if q then 1 else 0 : UInt64) == 1 && k == 0 && c.toUInt64 == 45) = (decide (14 ≤ a.length) || q && a.isEmpty && c == 45) := by
          have e1 : (14 ≤ k) ↔ 14 ≤ a.length := by rw [UInt64.le_iff_toNat_le, hk]; rfl
          have e2 : (k == 0) = a.isEmpty := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt64.toNat_inj, hk]; cases a <;> simp
          have e3 : (c.toUInt64 == 45) = (c == 45) := by rw [Bool.eq_iff_iff]; simp [eqn]
          rw [e2, e3]; simp only [e1]; cases q <;> rfl
        have merge : ∀ (P : Prop) [Decidable P] (D : Bool) (E : UInt64), ((if P then 2 else if D = true then 3 else E) != 0) = ((if (decide P || D) = true then 1 else E) != 0) := by
          intro P _ D E; by_cases p : P <;> cases D <;> simp [p]
        rw [merge, hcond]
        -- a bad name stays bad
        have stay : ∀ (l a : List UInt8), goodName q a = false → (cells (· == 47) a l).all (goodName q) = false := by
          intro l; induction l with
          | nil => intro a h; simp [cells, h]
          | cons d l ih =>
            intro a h; rw [cells]; split
            · simp [h]
            · refine ih _ ?_
              unfold goodName at h ⊢
              cases a with
              | nil => cases q <;> simp at h
              | cons b a => simp only [List.cons_append, List.head?_cons, List.length_cons, List.length_append, List.all_cons, List.all_append, List.length_nil] at h ⊢
                            rw [Bool.eq_false_iff] at h ⊢; intro r; apply h; simp only [Bool.and_eq_true, decide_eq_true_eq] at r ⊢; exact ⟨⟨by omega, r.1.2.1, r.1.2.2.1⟩, r.2⟩
        by_cases r1 : (decide (14 ≤ a.length) || q && a.isEmpty && c == 45) = true
        · rw [r1] at hg; rw [if_pos r1, stay l _ (by rw [hg]; rfl)]; simp
        · have r1 := Bool.eq_false_iff.2 r1
          rw [r1] at hg; rw [if_neg (by rw [r1]; simp)]
          cases hp : portable c
          · rw [hp] at hg; rw [if_neg (by simp), stay l _ (by rw [hg]; rfl)]; simp
          · rw [hp] at hg
            have hka : k.toNat ≤ 14 := by rw [hk]; unfold goodName at ha; simp at ha; exact ha.1.1
            rw [if_pos rfl, ih n _ (k + 1) (t + 1) (a ++ [c]) h0.2 g3 (by omega) (by rw [num_succ k (by omega), hk]; simp) (by rw [hg]; rfl) (by omega), hs, List.length_cons, show t.toNat + 1 + l.length = t.toNat + (l.length + 1) by omega]
theorem code_eq (q : Bool) {x : List UInt8} {j : UInt64} (hj : rd x j = 0) (l : List UInt8) : ∀ (n : Nat) (i k t : UInt64), 0 ∉ l → Seg x i j l → l.length < n → k.toNat ≤ 14 → t.toNat ≤ 255 →
    wrongFrom n x (if q then 1 else 0) i k t = (fault q k.toNat t.toNat l).toUInt64 := by
  induction l with
  | nil =>
    intro n i k t _ h hn _ _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp [wrongFrom, h.nil_eq, hj, fault]
  | cons c l ih =>
    intro n i k t h0 h hn hk ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at h0; simp only [List.length_cons] at hn
    have ht' : (255 ≤ t) ↔ 255 ≤ t.toNat := by rw [UInt64.le_iff_toNat_le]; rfl
    have hk' : (14 ≤ k) ↔ 14 ≤ k.toNat := by rw [UInt64.le_iff_toNat_le]; rfl
    simp only [wrongFrom, g2, fault]
    rw [if_neg (by simp [zero8, Ne.symm h0.1])]
    by_cases t1 : 255 ≤ t.toNat
    · rw [if_pos (ht'.2 t1), if_pos t1]; rfl
    have hs := num_succ t (by omega)
    rw [if_neg (fun r => t1 (ht'.1 r)), if_neg t1]
    have e47 : (c.toUInt64 == 47) = decide (c = 47) := by rw [Bool.eq_iff_iff]; simp [eqn]
    rw [e47]; simp only [decide_eq_true_eq]
    by_cases c1 : c = 47
    · rw [if_pos c1, if_pos c1, ih n _ 0 (t + 1) h0.2 g3 (by omega) (by decide) (by omega), hs]; rfl
    rw [if_neg c1, if_neg c1, portable_eq c c1]
    by_cases k1 : 14 ≤ k.toNat
    · rw [if_pos (hk'.2 k1), if_pos k1]; rfl
    rw [if_neg (fun r => k1 (hk'.1 r)), if_neg k1]
    have d : (((if q then 1 else 0 : UInt64) == 1) && k == 0 && c.toUInt64 == 45) = decide (q = true ∧ k.toNat = 0 ∧ c = 45) := by
      have e1 : (k == 0) = decide (k.toNat = 0) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
      have e2 : (c.toUInt64 == 45) = decide (c = 45) := by rw [Bool.eq_iff_iff]; simp [eqn]
      rw [e1, e2, Bool.eq_iff_iff]; cases q <;> simp
    rw [d]; simp only [decide_eq_true_eq]
    by_cases r : q = true ∧ k.toNat = 0 ∧ c = 45
    · rw [if_pos r, if_pos r]; rfl
    rw [if_neg r, if_neg r]
    have ks := num_succ k (by omega)
    cases hp : portable c
    · rfl
    · rw [if_pos rfl, if_pos rfl, ih n _ (k + 1) (t + 1) h0.2 g3 (by omega) (by omega) (by omega), hs, ks]
theorem fault_le (q : Bool) (l : List UInt8) : ∀ k t, fault q k t l ≤ 4 := by
  induction l with
  | nil => intro k t; simp [fault]
  | cons c l ih =>
    intro k t; rw [fault]
    by_cases a : 255 ≤ t; · rw [if_pos a]; omega
    rw [if_neg a]
    by_cases b : c = 47; · rw [if_pos b]; exact ih _ _
    rw [if_neg b]
    by_cases d : 14 ≤ k; · rw [if_pos d]; omega
    rw [if_neg d]
    by_cases e : q = true ∧ k = 0 ∧ c = 45; · rw [if_pos e]; omega
    rw [if_neg e]
    by_cases f : portable c = true; · rw [if_pos f]; exact ih _ _
    rw [if_neg f]; omega
theorem why_eq (x : List UInt8) (q : Bool) (p : List UInt8) (hp : p ≠ [] → fault q 0 0 p ≠ 0) (o : List UInt8) :
    why x (if p = [] then 5 else (fault q 0 0 p).toUInt64) o = o ++ says q p := by
  have m : ∀ (s : UInt64) (o : List UInt8), say 8 x s o = o ++ unpack 8 s := say_eq x 8
  unfold says why
  by_cases e : p = []
  · subst e; simp only [if_true, show ((5 : UInt64) == 1) = false from rfl, show ((5 : UInt64) == 2) = false from rfl, show ((5 : UInt64) == 3) = false from rfl, show ((5 : UInt64) == 4) = false from rfl, Bool.false_eq_true, if_false, m, List.append_assoc]
    congr 1
  simp only [if_neg e]
  have nz := hp e
  have le := fault_le q p 0 0
  generalize fault q 0 0 p = f at nz le ⊢
  have : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by omega
  rcases this with r | r | r | r <;> subst r
  all_goals
    simp only [Nat.toUInt64_eq, show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl, show UInt64.ofNat 4 = 4 from rfl,
      show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 1) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, show ((3 : UInt64) == 1) = false from rfl, show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl,
      show ((4 : UInt64) == 1) = false from rfl, show ((4 : UInt64) == 2) = false from rfl, show ((4 : UInt64) == 3) = false from rfl, show ((4 : UInt64) == 4) = true from rfl, Bool.false_eq_true, if_false, if_true, m, List.append_assoc]
    congr 1
theorem go_eq (q : Bool) (ps : List (List UInt8)) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (o : List UInt8), (∀ p ∈ ps, 0 ∉ p) → Seg x i e (words ps) → 0 < i.toNat → ps.length ≤ n → go n x (if q then 1 else 0) i e o = o ++ ps.flatMap (complaint q) := by
  induction ps with
  | nil => intro n x i e o _ h _ _; cases n <;> simp [go, Seg.nil h]
  | cons p ps ih =>
    intro n x i e o h0 h hi hn
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨g1, g2, g3, g4⟩ := arg_step h (h0 p (by simp))
      have p0 := h0 p (by simp)
      have hw := wrong_eq q g2 p (len' x) i 0 0 [] p0 g1 (by unfold len'; have := g1.le; have := g1.1; omega) rfl (by cases q <;> rfl) (by decide)
      have hc := code_eq q g2 p (len' x) i 0 0 p0 g1 (by unfold len'; have := g1.le; have := g1.1; omega) (by decide) (by decide)
      have he : (rd x i == 0) = decide (p = []) := by
        cases p with
        | nil => rw [g1.nil_eq, g2]; rfl
        | cons c p => simp only [List.mem_cons, not_or] at p0; rw [g1.cons.2.1]; simp [zero8, Ne.symm p0.1]
      simp only [UInt64.toNat_zero, Nat.zero_add] at hw hc
      have good : p ≠ [] → (fault q 0 0 p = 0 ↔ goodPath q p = true) := by
        intro ne
        have le := fault_le q p 0 0
        have : (fault q 0 0 p).toUInt64 = 0 ↔ fault q 0 0 p = 0 := by
          rw [← UInt64.toNat_inj]; simp; omega
        rw [hc] at hw
        rw [← this, goodPath, decide_eq_true ne, Bool.true_and]
        cases r : (decide (p.length ≤ 255) && (cells (· == 47) [] p).all (goodName q)) <;> rw [r] at hw <;> simpa using hw
      have next := fun o => ih n x (argEnd (len' x) x i + 1) e o (fun p hp => h0 p (by simp [hp])) g3 (by
        have := (arg_step h (h0 p (by simp))).2.2.2; have := h.le
        have := g1.le; rw [num_succ _ (by have := g1.1; have := g1.2.2.2; omega)]; omega) (by simpa using hn)
      rw [go, if_pos g4]
      simp only [he, decide_eq_true_eq]
      rw [next, List.flatMap_cons, ← List.append_assoc]
      congr 1
      have step : (if p = [] then 5 else wrongFrom (len' x) x (if q then 1 else 0) i 0 0 : UInt64) = (if p = [] then 5 else (fault q 0 0 p).toUInt64) := by
        by_cases e : p = []
        · rw [if_pos e, if_pos e]
        · rw [if_neg e, if_neg e, hc]
      rw [step]
      have ok : ((if p = [] then 5 else (fault q 0 0 p).toUInt64) == 0) = goodPath q p := by
        by_cases e : p = []
        · subst e; rfl
        · rw [if_neg e, Bool.eq_iff_iff, beq_iff_eq, ← good e]
          have le := fault_le q p 0 0
          rw [← UInt64.toNat_inj]; simp; omega
      rw [ok, complaint]
      cases r : goodPath q p
      · simp only [Bool.false_eq_true, if_false]
        have say_ : ∀ o, say 8 x 0x3a6b686368746170 o = o ++ unpack 8 0x3a6b686368746170 := say_eq x 8 _
        rw [why_eq x q p (fun ne z => by rw [(good ne).1 z] at r; cases r), copy_all g1]
        simp only [say_eq, List.append_assoc]
        congr 1
      · simp
theorem words_length (l : List (List UInt8)) : l.length ≤ (words l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [words] at ih ⊢; omega
theorem pathchk_correct (args fs : List (List UInt8)) (inp : List UInt8) (_ : fs.length = 0) (h : Fine args fs inp) :
    m (block args fs inp) = (spec args fs inp).2 ++ [(spec args fs inp).1, (spec args fs inp).1] := by
  have op := fun q => opt_eq (f := 0x5070) (w := 0) (F := [112, 80]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  generalize block args fs inp = x at *
  have h0 := op 0
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  have usage : put (put (say 8 x 0xa2e2e656d61 (say 8 x 0x6e205d502d5b2070 (say 8 x 0x2d206b6863687461 (say 8 x 0x70203a6567617375 [])))) 1) 1 = text "usage: pathchk -p [-P] name..\n" ++ [1, 1] := by
    simp only [say_eq, put, List.nil_append, List.append_assoc]; decide
  rw [m, spec]
  match ho : options [112, 80] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x5070 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; exact usage
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; exact usage
  | some (l, p :: ps) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    have f1 : (optOf x 0x5070 0 112).val = 0 ↔ _ := (op 112).given
    have f2 : (if (optOf x 0x5070 0 80).val == 0 then 0 else 1 : UInt64) = _ := (op 80).flag
    have hne : ¬ (optOf x 0x5070 0 0).ops = argsEnd x := by rw [ops_end k1]; simp
    rw [if_neg (by simp [k0, hne])]
    cases hv : valueOf 112 l with
    | none =>
      rw [if_pos (by simp [f1.2 hv])]; simp only [has, hv, Option.isSome_none, Bool.false_eq_true, if_false]
      simp only [say_eq, put, List.nil_append, List.append_assoc]; decide
    | some a =>
      have : ¬ (optOf x 0x5070 0 112).val = 0 := fun q => by simp [f1.1 q] at hv
      rw [if_neg (by simp [this])]; simp only [has, hv, Option.isSome_some, if_true]
      change (if (optOf x 0x5070 0 80).val == 0 then 0 else 1 : UInt64) = (if has 80 l then 1 else 0) at f2
      rw [f2, go_eq (has 80 l) (p :: ps) (len' x) x _ _ [] k2 k1 (Nat.pos_of_ne_zero fun q => k0 (UInt64.toNat_inj.1 q)) (Nat.le_trans (words_length _) k1.fuel), List.nil_append]
      have e60 : ((p :: ps).flatMap (complaint (has 80 l))).length < 2 ^ 60 := by
        have one : ∀ a : List UInt8, (complaint (has 80 l) a).length ≤ a.length + 50 := by
          intro a; unfold complaint; split
          · simp
          · have : (says (has 80 l) a).length ≤ 35 := by
              unfold says; split
              · decide
              · split <;> decide
            have t9 : (text "pathchk: ").length = 9 := by decide
            simp only [List.length_append, t9]; omega
        have all : ∀ qs : List (List UInt8), (qs.flatMap (complaint (has 80 l))).length ≤ 50 * (words qs).length := by
          intro qs; induction qs with
          | nil => simp
          | cons a qs ih =>
            have := one a
            have w : (words (a :: qs)).length = a.length + 1 + (words qs).length := by simp [words]; omega
            rw [List.flatMap_cons, List.length_append, w]; omega
        have := all (p :: ps); have := k1.le; have := k1.2.2.2; have := k1.1; omega
      have key : ∀ E : List UInt8, E.length < 2 ^ 60 → put (put E (if (len E == 0) = true then 0 else 1)) (if (len E == 0) = true then 0 else 1) = E ++ [if E = [] then 0 else 1, if E = [] then 0 else 1] := by
        intro E e60
        have z : (len E == 0) = decide (E = []) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, len_nat E (by omega)]; simp
        simp only [z, decide_eq_true_eq]
        by_cases q : E = [] <;> simp [q, put]
      exact key _ e60
