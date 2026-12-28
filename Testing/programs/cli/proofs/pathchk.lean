-- uses: Text Opts CellList
/-- a character that may be in a file name everywhere: a letter, a digit, `.` 46, `_` 95, `-` 45; 47 is the slash -/
def portable (c : UInt8) : Bool := 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122 || 48 ≤ c && c ≤ 57 || c == 46 || c == 95 || c == 45
/-- the names between the slashes are short enough and have only such characters; `noDash`: none starts with `-` -/
def goodName (noDash : Bool) (a : List UInt8) : Bool := a.length ≤ 14 && a.all portable && !(noDash && a.head? == some 45)
def goodPath (noDash : Bool) (p : List UInt8) : Bool := p ≠ [] && p.length ≤ 255 && (cells (· == 47) [] p).all (goodName noDash)
/-- 112 is `p`, 80 `P` -/
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [112, 80] [] [] args with
  | some (l, p :: ps) => (if has 112 l && (p :: ps).all (goodPath (has 80 l)) then 0 else 1, [])
  | _ => (1, [])
theorem portable_eq : ∀ c : UInt8, c ≠ 47 → (decide (65 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 90) || decide (97 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 122) || decide (45 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57) || c.toUInt64 == 95) = portable c := allBytes (by decide)
/-- `a` is the part of the name before i -/
theorem wrong_eq (q : Bool) {x : List UInt8} {j : UInt64} (hj : rd x j = 0) (l : List UInt8) : ∀ (n : Nat) (i k t : UInt64) (a : List UInt8), 0 ∉ l → Seg x i j l → l.length < n → k.toNat = a.length → goodName q a → t.toNat ≤ 255 →
    (wrongFrom n x (if q then 1 else 0) i k t == 1) = !(decide (t.toNat + l.length ≤ 255) && (cells (· == 47) a l).all (goodName q)) := by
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
        rw [hcond]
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
theorem go_eq (q : Bool) (ps : List (List UInt8)) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), (∀ p ∈ ps, 0 ∉ p) → Seg x i e (words ps) → 0 < i.toNat → ps.length ≤ n → go n x (if q then 1 else 0) i e = if ps.all (goodPath q) then 0 else 1 := by
  induction ps with
  | nil => intro n x i e _ h _ _; cases n <;> simp [go, Seg.nil h]
  | cons p ps ih =>
    intro n x i e h0 h hi hn
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨g1, g2, g3, g4⟩ := arg_step h (h0 p (by simp))
      have l1 := g1.le; have l3 := g3.le
      have hw := wrong_eq q g2 p (len' x) i 0 0 [] (h0 p (by simp)) g1 (by unfold len'; omega) rfl (by cases q <;> rfl) (by decide)
      have he : (rd x i == 0) = decide (p = []) := by
        cases p with
        | nil => rw [g1.nil_eq, g2]; rfl
        | cons c p => have := h0 (c :: p) (by simp); simp only [List.mem_cons, not_or] at this; rw [g1.cons.2.1]; simp [zero8, Ne.symm this.1]
      rw [go, if_pos g4, he, hw, ih n x _ e (fun p hp => h0 p (by simp [hp])) g3 (by
        have := (arg_step h (h0 p (by simp))).2.2.2; have := h.le
        rw [num_succ _ (by omega)]; omega) (by simpa using hn)]
      simp only [UInt64.toNat_zero, Nat.zero_add, List.all_cons, goodPath]
      obtain ⟨v, h1⟩ : ∃ v, (cells (· == 47) [] p).all (goodName q) = v := ⟨_, rfl⟩
      by_cases p0 : p = [] <;> cases v <;> by_cases h2 : p.length ≤ 255 <;> simp only [p0, h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false]
theorem words_length (l : List (List UInt8)) : l.length ≤ (words l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [words] at ih ⊢; omega
theorem pathchk_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x5070) (w := 0) (F := [112, 80]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  generalize block args fs inp = x at *
  have h0 := op 0
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  rw [m, spec]
  match ho : options [112, 80] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x5070 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, p :: ps) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    have f1 : (optOf x 0x5070 0 112).val = 0 ↔ _ := (op 112).given
    have f2 : (if (optOf x 0x5070 0 80).val == 0 then 0 else 1 : UInt64) = _ := (op 80).flag
    rw [f2, go_eq (has 80 l) (p :: ps) (len' x) x _ _ k2 k1 (Nat.pos_of_ne_zero fun q => k0 (UInt64.toNat_inj.1 q)) (Nat.le_trans (words_length _) k1.fuel)]
    have hne : ¬ (optOf x 0x5070 0 0).ops = argsEnd x := by rw [ops_end k1]; simp
    cases hv : valueOf 112 l with
    | none => rw [if_pos (by simp [f1.2 hv])]; simp [has, hv, put]
    | some a =>
      have : ¬ (optOf x 0x5070 0 112).val = 0 := fun q => by simp [f1.1 q] at hv
      rw [if_neg (by simp [k0, hne, this])]; simp only [has, hv, Option.isSome_some, Bool.true_and]
      have : ∀ b : Bool, put [] (if b then 0 else 1) = [if b then 0 else 1] := by decide
      exact this _
