-- uses: WordList
/-- the state of the reader: `ws` have been read, `own` are the names so far -/
structure Reading' (h w nm : Buf) (t : UInt64) (own : List Bytes) (ws : List Word) : Prop where
  words : Words (ownVars ++ own) h w ws
  below : Below w t.toNat
  names : Names own h nm t.toNat
  room : t.toNat ≤ h.length ∧ h.length < 2 ^ 32
  whole : h.length = 2000000
/-- what `words3` answers if `o` is what the specification reads: 0 it refuses the text too, 1 the words are there, 2 not there yet, 3 no room -/
structure Worded (h : Buf) (t : UInt64) (own : List Bytes) (ws : List Word) (o : Option (List Word)) (r : Wds) : Prop where
  keep : Keep h r.h t.toNat h.length ∧ t.toNat ≤ r.t.toNat ∧ r.t.toNat ≤ h.length
  small : r.ok.toNat ≤ 3
  sizes : r.w.length ≤ 2000003 ∧ r.nm.length ≤ 2000002
  refused : r.ok = 0 → o = none
  fine : r.ok = 1 → ∃ ws' own', o = some ws' ∧ Reading' r.h r.w r.nm r.t (own ++ own') (ws ++ ws')
theorem valueEnds_eq {names h c a b x} (p : IsWord names h c a b x) : (valueEnds c a == 0) = !endsValue x := by
  cases x with
  | num k => rw [p.1]; rfl
  | str s => rw [p.1]; rfl
  | ere s => rw [p.1]; rfl
  | name x => rw [p.1]; rfl
  | fn f =>
    obtain ⟨rfl, h1, h2⟩ := p
    have : ∀ i < 10, ∀ f, fnCodes[i]? = some f → (i = 0 ↔ f = "length") := by
      intro i hi f hf; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (cases hf; decide)
    have := this a.toNat h2 f h1
    have a0 : a = 0 ↔ f = "length" := by rw [← this, ← UInt64.toNat_inj]; rfl
    by_cases q : a = 0
    · rw [q, endsValue, a0.1 q]; rfl
    · rw [valueEnds, endsValue]; simp [q]; exact fun r => q (a0.2 r)
  | op s =>
    have : ∀ p ∈ opCodes, ∀ a ∈ ([0] : List UInt64), (valueEnds p.2 a == 0) = !endsValue (.op p.1) := by decide
    have h4 : ∀ p ∈ opCodes, p.2 ≠ 4 := by decide
    have e := this _ p 0 (by simp)
    have n4 := h4 _ p
    simp only at e n4
    rw [← e, valueEnds, valueEnds]; simp [n4]
theorem wordsOf_cons (n : Nat) (before : Option Word) (c : UInt8) (l : Bytes) : wordsOf (n + 1) before (c :: l) =
    let go := fun (w : Word) (r : Bytes) => (wordsOf n (some w) r).map (w :: ·)
    if c = 32 ∨ c = 9 then wordsOf n before l else
    if c = 10 then go (.op "\n") l else
    if c = 35 then wordsOf n before (l.dropWhile (· ≠ 10)) else
    if c = 92 then (match l with | 10 :: l => wordsOf n before l | _ => none) else
    if c = 34 then (match quoted true maxSteps l with | none => none | some (s, r) => go (.str s) r) else
    if isLetter c then
      let w := (c :: l).takeWhile nameChar; let r := (c :: l).dropWhile nameChar
      match functions.find? (txt · = w) with
      | some f => go (.fn f) r
      | none => match keywords.find? (txt · = w) with
        | some k => go (.op k) r
        | none => if missing.any (txt · = w) ∨ r.head? = some 40 then none else go (.name w) r
    else match unsigned (c :: l) with
      | some (m, e, r) => if c = 48 ∧ (l.head? = some 120 ∨ l.head? = some 88) then none else match (Decimal.mk false m e).whole with
        | some (k, true) => go (.num k) r
        | _ => none
      | none =>
        if c = 47 ∧ (before.map endsValue).getD false = false then (match slashed' l with | none => none | some (s, r) => if (awkPattern s).isNone then none else go (.ere s) r) else
        match signs.find? (fun s => (txt s).isPrefixOf (c :: l)) with
        | some s => if s = "**" ∨ s = "**=" ∨ s = ">>" then none else go (.op s) (l.drop ((txt s).length - 1))
        | none => none := by rfl
/-- what the specification does with a name -/
theorem names_step (n : Nat) (c : UInt8) (l : Bytes) (before : Option Word) (hc : isLetter c = true) :
    wordsOf (n + 1) before (c :: l) = match specName ((c :: l).takeWhile nameChar) with
      | some (some x) => (wordsOf n (some x) ((c :: l).dropWhile nameChar)).map (x :: ·)
      | some none => none
      | none => if ((c :: l).dropWhile nameChar).head? = some 40 then none else (wordsOf n (some (.name ((c :: l).takeWhile nameChar))) ((c :: l).dropWhile nameChar)).map (.name ((c :: l).takeWhile nameChar) :: ·) := by
  have no : ∀ d : UInt8, isLetter d = false → c ≠ d := fun d h q => by rw [q, h] at hc; cases hc
  rw [wordsOf_cons]; simp only
  rw [if_neg (by have := no 32 (by decide); have := no 9 (by decide); simp [*]), if_neg (no 10 (by decide)), if_neg (no 35 (by decide)), if_neg (no 92 (by decide)), if_neg (no 34 (by decide)), if_pos hc, specName]
  cases functions.find? (txt · = (c :: l).takeWhile nameChar) with
  | some f => rfl
  | none => cases keywords.find? (txt · = (c :: l).takeWhile nameChar) with
    | some k => rfl
    | none => simp only; cases missing.any (txt · = (c :: l).takeWhile nameChar) <;> simp
theorem getLast_word {names h w ws x} (p : Words names h w (ws ++ [x])) (hw : w.length < 2 ^ 32) : IsWord names h (bget w (bsize w - 3)) (bget w (bsize w - 2)) (w.getD (3 * ws.length + 2) 0) x := by
  have l := p.1; simp at l
  have sz := size_at w (by omega)
  have a := p.2 ws.length (by simp)
  have e3 : (bsize w - 3).toNat = 3 * ws.length := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega), sz]; simp only [UInt64.reduceToNat]; omega
  have e2 : (bsize w - 2).toNat = 3 * ws.length + 1 := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega), sz]; simp only [UInt64.reduceToNat]; omega
  have g : ∀ u : UInt64, bget w u = w.getD u.toNat 0 := fun _ => rfl
  rw [g, g, e3, e2]; simpa using a
theorem words3_eq (n : Nat) : ∀ (i e t : UInt64) (h w nm v : Buf) (l : Bytes) (own : List Bytes) (ws : List Word), Str h i e l → e.toNat ≤ t.toNat → Cached 0 v → v.length < 2 ^ 22 → Reading' h w nm t own ws → w.length ≤ 2000003 → nm.length ≤ 2000002 →
    Worded h t own ws (wordsOf n ws.getLast? l) (words3 n i e t h w nm v) := by
  induction n with
  | zero => intro i e t h w nm v l own ws _ _ _ _ st hw hnm; exact ⟨⟨Keep.refl _ _ _, Nat.le_refl _, st.room.1⟩, by show (0 : UInt64).toNat ≤ 3; decide, ⟨hw, hnm⟩, fun _ => rfl, fun r => absurd (show (0 : UInt64) = 1 from r) (by decide)⟩
  | succ n ih =>
    intro i e t h w nm v l own ws s he cv vl st hw hnm
    have rm := st.room
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    -- the ways to stop
    have stop : ∀ (k : UInt64) (o : Option (List Word)), k ≠ 1 → k.toNat ≤ 3 → (k = 0 → o = none) → Worded h t own ws o ⟨h, t, w, nm, k⟩ := fun k o h1 h2 h3 =>
      ⟨⟨Keep.refl _ _ _, Nat.le_refl _, rm.1⟩, h2, ⟨hw, hnm⟩, h3, fun r => absurd r h1⟩
    have swz := size_at w (by omega); have snz := size_at nm (by omega)
    rw [words3, hN]
    cases l with
    | nil =>
      rw [if_pos (by simp [s.nil.2])]
      exact ⟨⟨Keep.refl _ _ _, Nat.le_refl _, rm.1⟩, by show (1 : UInt64).toNat ≤ 3; decide, ⟨hw, hnm⟩, fun r => absurd (show (1 : UInt64) = 0 from r) (by decide), fun _ => ⟨[], [], rfl, by simpa using st⟩⟩
    | cons c l =>
    obtain ⟨c1, c2, c3, c4⟩ := s.cons
    rw [if_neg (by simp [c1])]
    by_cases full : (decide (2000000 < bsize w) || decide (2000000 < bsize nm)) = true
    · rw [if_pos full]; exact stop 3 _ (by decide) (by decide) (fun r => absurd r (by decide))
    rw [if_neg full]
    simp only [Bool.or_eq_true, decide_eq_true_eq, lt64, swz, snz, UInt64.reduceToNat, not_or, Nat.not_lt] at full
    simp only
    have hd : (if i + 1 < e then bget h (i + 1) else 0) = (l.headD 0).toUInt64 := by
      cases l with
      | nil => rw [if_neg c3.nil.2]; rfl
      | cons d l => obtain ⟨d1, d2, _⟩ := c3.cons; rw [if_pos d1, d2]; rfl
    rw [hd, c2]
    -- one word more, then the rest
    have one' : ∀ (h' v' : Buf) (t' j k a b : UInt64) (x : Word) (r : Bytes), Cached 0 v' → v'.length < 2 ^ 22 → Keep h h' t.toNat h.length → t.toNat ≤ t'.toNat → t'.toNat ≤ h.length → Str h' j e r → IsWord (ownVars ++ own) h' k a b x → (k = 2 ∨ k = 5 → b.toNat ≤ t'.toNat) →
        Worded h t own ws ((wordsOf n (some x) r).map (x :: ·)) (words3 n j e t' h' (word3 w k a b) nm v') := by
      intro h' v' t' j k a b x r cv' vl' ke up ht' sj hx hb
      have st' : Reading' h' (word3 w k a b) nm t' own (ws ++ [x]) := by
        refine ⟨?_, st.below.push st.words.1 up k a b hb, st.names.keep ke up, by rw [ke.1]; exact ⟨ht', rm.2⟩, ke.1.trans st.whole⟩
        have := st.words.push (more := []) st.below ke k a b x (by simpa using hx); simpa using this
      have r' := ih j e t' h' (word3 w k a b) nm v' r own (ws ++ [x]) sj (by omega) cv' vl' st' (by rw [word3_eq]; simp; omega) hnm
      rw [List.getLast?_append] at r'
      simp only [List.getLast?_singleton, Option.some_or] at r'
      generalize words3 n j e t' h' (word3 w k a b) nm v' = q at r' ⊢
      refine ⟨⟨by have k2 := r'.keep.1; rw [ke.1] at k2; exact (ke.trans k2).wide _ _ (by omega) (by omega), by have := r'.keep.2.1; omega, by have := r'.keep.2.2; rw [ke.1] at this; exact this⟩, r'.small, r'.sizes, fun z => by rw [r'.refused z]; rfl, fun z => ?_⟩
      obtain ⟨ws', own', h1, h2⟩ := r'.fine z
      exact ⟨x :: ws', own', by rw [h1]; rfl, by simpa using h2⟩
    have one := fun h' t' j k a b x r => one' h' v t' j k a b x r cv vl
    have same : ∀ (j k a b : UInt64) (x : Word) (r : Bytes), Str h j e r → IsWord (ownVars ++ own) h k a b x → ¬ (k = 2 ∨ k = 5) → Worded h t own ws ((wordsOf n (some x) r).map (x :: ·)) (words3 n j e t h (word3 w k a b) nm v) :=
      fun j k a b x r sj hx hk => one h t j k a b x r (Keep.refl _ _ _) (Nat.le_refl _) rm.1 sj hx (fun q => absurd q hk)
    have skip : ∀ (j : UInt64) (r : Bytes), Str h j e r → Worded h t own ws (wordsOf n ws.getLast? r) (words3 n j e t h w nm v) := fun j r sj => ih j e t h w nm v r own ws sj he cv vl st (by omega) (by omega)
    have by1 : ∀ d : UInt64, d.toNat < 256 → (c.toUInt64 == d) = decide (c = d.toUInt8) := byte_is c
    rw [by1 32 (by decide), by1 9 (by decide), by1 10 (by decide), by1 35 (by decide), by1 92 (by decide), by1 34 (by decide), by1 48 (by decide), by1 47 (by decide)]
    simp only [show (32 : UInt64).toUInt8 = 32 from rfl, show (9 : UInt64).toUInt8 = 9 from rfl, show (10 : UInt64).toUInt8 = 10 from rfl, show (35 : UInt64).toUInt8 = 35 from rfl, show (92 : UInt64).toUInt8 = 92 from rfl, show (34 : UInt64).toUInt8 = 34 from rfl, show (48 : UInt64).toUInt8 = 48 from rfl, show (47 : UInt64).toUInt8 = 47 from rfl]
    by_cases b1 : c = 32 ∨ c = 9
    · rw [if_pos (by simpa using b1), wordsOf_cons]; simp only; rw [if_pos b1]; exact skip _ _ c3
    rw [if_neg (by simpa using b1)]
    by_cases b2 : c = 10
    · rw [if_pos (by simpa using b2), wordsOf_cons]; simp only; rw [if_neg b1, if_pos b2]; exact same (i + 1) 16 0 0 (.op "\n") l c3 (by show ("\n", (16 : UInt64)) ∈ opCodes; simp [opCodes]) (by decide)
    rw [if_neg (by simpa using b2)]
    by_cases b3 : c = 35
    · rw [if_pos (by simpa using b3), wordsOf_cons]; simp only; rw [if_neg b1, if_neg b2, if_pos b3]; exact skip _ _ (lineStop_eq N c3 (by have := c3.le; omega))
    rw [if_neg (by simpa using b3)]
    by_cases b4 : c = 92
    · rw [if_pos (by simpa using b4), wordsOf_cons]; simp only; rw [if_neg b1, if_neg b2, if_neg b3, if_pos b4]
      cases l with
      | nil => rw [if_neg (by decide)]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
      | cons d l =>
        rw [show (d :: l).headD 0 = d from rfl, byte_is d 10 (by decide), show (10 : UInt64).toUInt8 = 10 from rfl]
        by_cases q : d = 10
        · subst q; rw [if_pos (by decide)]; exact skip _ _ (by rw [show i + 2 = i + 1 + 1 by rw [UInt64.add_assoc]; rfl]; exact c3.cons.2.2.1)
        · rw [if_neg (by simpa using q)]; refine stop 0 _ (by decide) (by decide) (fun _ => ?_); split
          · rename_i r; cases r; exact absurd rfl q
          · rfl
    rw [if_neg (by simpa using b4)]
    by_cases b5 : c = 34
    · rw [if_pos (by simpa using b5), wordsOf_cons]; simp only; rw [if_neg b1, if_neg b2, if_neg b3, if_neg b4, if_pos b5]
      have Q := unquote_eq true N (i + 1) e t h l c3 he rm.1 rm.2
      rw [show maxSteps = N from hN]
      simp only [if_true] at Q
      generalize unquote N 1 (i + 1) e t h = q at Q ⊢
      by_cases z : q.ok = 1
      · rw [if_neg (by simp [z])]
        obtain ⟨u, r, h1, h2, h3, _⟩ := Q.fine z
        rw [h1]; exact one q.h q.t q.i 2 t q.t (.str u) r (Q.keep.wide _ _ (Nat.le_refl _) Q.up.2) Q.up.1 Q.up.2 h3 ⟨rfl, h2⟩ (fun _ => Nat.le_refl _)
      · rw [if_pos (by simpa using z)]
        refine ⟨⟨Q.keep.wide _ _ (Nat.le_refl _) Q.up.2, Q.up.1, Q.up.2⟩, ?_, ⟨hw, hnm⟩, fun r => ?_, fun r => absurd r z⟩
        · show q.ok.toNat ≤ 3; rcases Q.small with r | r | r <;> rw [r] <;> decide
        · rw [Q.refused r]
    rw [if_neg (by simpa using b5), isLet_eq]
    by_cases b6 : isLetter c = true
    · -- a name
      rw [if_pos b6, names_step n c l _ b6]
      obtain ⟨g1, g2⟩ := nameEnd_eq N s (by have := s.le; omega)
      generalize nameEnd N h i e = j at g1 g2 ⊢
      have ok := nameCode_eq g1 (all_take _ _)
      have ne : (c :: l).takeWhile nameChar ≠ [] := by rw [List.takeWhile_cons, if_pos (by rw [nameChar, b6]; rfl)]; simp
      generalize (c :: l).takeWhile nameChar = x at *
      generalize (c :: l).dropWhile nameChar = r at *
      generalize nameCode h i j = k at ok ⊢
      have par : (decide (j < e) && bget h j == 40) = decide (r.head? = some 40) := by
        cases r with
        | nil => simp [g2.nil.2]
        | cons d r => obtain ⟨d1, d2, _⟩ := g2.cons; rw [d2, byte_is d 40 (by decide)]; simp [d1, show (40 : UInt64).toUInt8 = 40 from rfl]
      rw [par]
      cases hs : specName x with
      | some y =>
        cases y with
        | none => rw [NameOk, hs] at ok; rw [show k = 1 from ok]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
        | some y => cases y with
          | fn f =>
            rw [NameOk, hs] at ok
            rcases ok with rfl | ⟨o1, o2, o3⟩
            · exact stop 2 _ (by decide) (by decide) (fun r => absurd r (by decide))
            · have ne1 : ∀ d : UInt64, d.toNat < 64 → ¬ (k == d) = true := fun d hd q => by rw [beq_iff_eq] at q; subst q; omega
              dsimp only
              rw [if_neg (ne1 1 (by decide)), if_neg (ne1 2 (by decide)), if_neg (by simp only [lt64, UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]; omega), if_pos (by simp only [lt64, UInt64.le_iff_toNat_le, UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]; omega)]
              have : (k - 64).toNat = k.toNat - 64 := sub_nat _ _ o2
              exact same j 4 (k - 64) 0 (.fn f) r g2 ⟨rfl, by rw [this]; exact o1, by rw [this]; omega⟩ (by decide)
          | op g =>
            rw [NameOk, hs] at ok
            rcases ok with rfl | ⟨o1, o2, o3⟩
            · exact stop 2 _ (by decide) (by decide) (fun r => absurd r (by decide))
            · have ne1 : ∀ d : UInt64, d.toNat ≤ 16 → ¬ (k == d) = true := fun d hd q => by rw [beq_iff_eq] at q; subst q; omega
              have k0 : k ≠ 0 := fun q => ne1 0 (by decide) (by simp [q])
              dsimp only
              rw [if_neg (ne1 1 (by decide)), if_neg (ne1 2 (by decide)), if_pos (by simp only [lt64, UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨by simpa using k0, by omega⟩)]
              exact same j k 0 0 (.op g) r g2 (by show (g, k) ∈ opCodes; simp [opCodes, o1]) (by rintro (q | q); exact ne1 2 (by decide) (by simp [q]); exact ne1 5 (by decide) (by simp [q]))
          | _ => rw [NameOk, hs] at ok; exact ok.elim
      | none =>
        rw [NameOk, hs] at ok
        have k3 : (k = 0 ∨ 100 ≤ k.toNat) := by rcases ok with o | o; exact .inl o.1; exact .inr o.2.1
        have ne1 : ∀ d : UInt64, 0 < d.toNat → d.toNat < 100 → ¬ (k == d) = true := fun d hd hd' q => by
          rw [beq_iff_eq] at q; subst q; rcases k3 with r | r; rw [r] at hd; exact absurd hd (by decide); omega
        dsimp only
        by_cases pq : r.head? = some 40
        · rw [if_pos pq, if_neg (ne1 1 (by decide) (by decide)), if_neg (ne1 2 (by decide) (by decide)),
          if_neg (by simp only [lt64, UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨q1, q2⟩; rcases k3 with r | r; simp [r] at q1; omega),
          if_neg (by simp only [lt64, UInt64.le_iff_toNat_le, UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨q1, q2⟩; rcases k3 with r | r; rw [r] at q1; exact absurd q1 (by decide); omega), if_pos (by simpa using pq)]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
        rw [if_neg pq, if_neg (ne1 1 (by decide) (by decide)), if_neg (ne1 2 (by decide) (by decide)),
          if_neg (by simp only [lt64, UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨q1, q2⟩; rcases k3 with r | r; simp [r] at q1; omega),
          if_neg (by simp only [lt64, UInt64.le_iff_toNat_le, UInt64.reduceToNat, Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨q1, q2⟩; rcases k3 with r | r; rw [r] at q1; exact absurd q1 (by decide); omega), if_neg (by simpa using pq)]
        rcases ok with ⟨rfl, o1⟩ | ⟨o1, o2, o3⟩
        · -- a name of the program's own
          rw [if_neg (by decide)]
          have lown : own.length ≤ 1000000 := by have := st.names.1; omega
          obtain ⟨j', j1, j2⟩ := nameAt_eq st.names rm.2 (by omega) g1 own.length N 0 0 rfl (by omega) (by omega) (by simp)
          generalize nameAt N h i j 0 nm = p at j1 ⊢
          have pn : (p / 2 + 12).toNat = 12 + j' := by rw [add_nat _ _ (by rw [UInt64.toNat_div, j1]; simp only [UInt64.reduceToNat]; rcases j2 with j2 | j2 <;> omega), UInt64.toNat_div, j1]; simp only [UInt64.reduceToNat]; omega
          have l12 : ownVars.length = 12 := rfl
          rcases j2 with ⟨j2, j3⟩ | ⟨j2, j3⟩
          · rw [if_pos (by rw [lt64, snz, st.names.1, j1]; omega)]
            exact same j 3 (p / 2 + 12) 0 (.name x) r g2 ⟨rfl, by rw [pn, List.getElem?_append_right (by omega), l12, Nat.add_sub_cancel_left]; exact j3⟩ (by decide)
          · rw [if_neg (by rw [lt64, snz, st.names.1, j1]; omega)]
            have eb : bpush (bpush nm i) j = nm ++ [i, j] := by simp [bpush_eq]
            rw [eb]
            have lg := g1.le
            have nn : Names (own ++ [x]) h (nm ++ [i, j]) t.toNat := by
              refine ⟨by simp [st.names.1]; omega, fun a ha => ?_, ?_⟩
              · simp at ha; rw [getD_append, getD_append]
                by_cases q : a < own.length
                · rw [if_pos (by rw [st.names.1]; omega), if_pos (by rw [st.names.1]; omega), List.getElem_append_left q]; exact st.names.2.1 a q
                · have : a = own.length := by omega
                  subst this
                  rw [if_neg (by rw [st.names.1]; omega), if_neg (by rw [st.names.1]; omega), st.names.1]
                  simp only [Nat.sub_self, Nat.add_sub_cancel_left, List.getElem_concat_length]
                  exact ⟨g1, by show j.toNat ≤ _; have := g2.le; omega⟩
              · rw [← List.append_assoc, List.nodup_append]
                refine ⟨st.names.2.2, by simp, ?_⟩
                intro a ha b hb q; simp at hb; subst hb; subst q
                rcases List.mem_append.1 ha with q | q; exact o1 q; exact j3 q
            have wx : IsWord (ownVars ++ (own ++ [x])) h 3 (p / 2 + 12) 0 (.name x) := ⟨rfl, by rw [pn, List.getElem?_append_right (by omega), l12, Nat.add_sub_cancel_left, j2]; simp⟩
            have st' : Reading' h (word3 w 3 (p / 2 + 12) 0) (nm ++ [i, j]) t (own ++ [x]) (ws ++ [.name x]) :=
              ⟨by rw [← List.append_assoc]; exact st.words.push (more := [x]) st.below (Keep.refl h _ t.toNat) 3 _ 0 _ (by rw [List.append_assoc]; exact wx), st.below.push st.words.1 (Nat.le_refl _) _ _ _ (fun q => absurd q (by decide)), nn, rm, st.whole⟩
            have r' := ih j e t h _ _ v r _ _ g2 he cv vl st' (by rw [word3_eq]; simp; omega) (by simp; omega)
            rw [List.getLast?_append] at r'
            simp only [List.getLast?_singleton, Option.some_or] at r'
            generalize words3 n j e t h (word3 w 3 (p / 2 + 12) 0) (nm ++ [i, j]) v = q at r' ⊢
            refine ⟨r'.keep, r'.small, r'.sizes, fun z => by rw [r'.refused z]; rfl, fun z => ?_⟩
            obtain ⟨ws', own', h1, h2⟩ := r'.fine z
            exact ⟨.name x :: ws', x :: own', by rw [h1]; rfl, by simpa using h2⟩
        · rw [if_pos (by rw [UInt64.le_iff_toNat_le]; exact o2)]
          have : (k - 100).toNat = k.toNat - 100 := sub_nat _ _ o2
          exact same j 3 (k - 100) 0 (.name x) r g2 ⟨rfl, by rw [this, List.getElem?_append_left (by rw [show ownVars.length = 12 from rfl]; omega)]; exact o1⟩ (by decide)
    rw [if_neg (by simpa using b6), wordsOf_cons]; simp only; rw [if_neg b1, if_neg b2, if_neg b3, if_neg b4, if_neg b5, if_neg b6]
    have num := plainNum_eq s rm.2
    generalize plainNum h i e = q at num ⊢
    have dd : (((l.headD 0).toUInt64 == 120) || ((l.headD 0).toUInt64 == 88)) = decide (l.head? = some 120 ∨ l.head? = some 88) := by
      rw [byte_is _ 120 (by decide), byte_is _ 88 (by decide)]
      cases l with
      | nil => decide
      | cons d l => simp [show (120 : UInt64).toUInt8 = 120 from rfl, show (88 : UInt64).toUInt8 = 88 from rfl]
    cases hu : unsigned (c :: l) with
    | some p =>
      obtain ⟨m, k, r⟩ := p
      rw [hu] at num; obtain ⟨m1, m2, _⟩ := num
      have got : (q.got == 1) = true := by simp [m1.1]
      rw [dd]; dsimp only
      by_cases z : c = 48 ∧ (l.head? = some 120 ∨ l.head? = some 88)
      · rw [if_pos z, if_pos got, if_pos (by simp only [z.1, z.2, decide_true, Bool.true_and, Bool.true_or])]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
      rw [if_neg z, if_pos got]
      have val := reads_num false m1
      have z' : (decide (c = 48) && decide (l.head? = some 120 ∨ l.head? = some 88)) = false := by rw [Bool.eq_false_iff]; simpa using z
      rw [z', Bool.false_or]
      cases hv : (Decimal.mk false m k).whole with
      | none => rw [hv] at val; rw [show q.why = 2 from val, if_pos (by decide)]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
      | some y =>
        obtain ⟨a, ex⟩ := y
        rw [hv] at val; obtain ⟨v1, v2⟩ := val
        cases ex with
        | false => rw [v2, if_pos (by decide)]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
        | true => rw [v2, if_neg (by decide)]; dsimp only; exact same q.to 1 q.k 0 (.num a) r m2 ⟨rfl, by simpa using v1⟩ (by decide)
    | none =>
      rw [hu] at num
      have ng : ¬ (q.got == 1) = true := by rw [show q.got = 0 from num]; decide
      rw [if_neg ng]; dsimp only
      -- does a `/` divide?
      have last : ((if 0 < bsize w then valueEnds (bget w (bsize w - 3)) (bget w (bsize w - 2)) else 0) == 0) = decide ((ws.getLast?.map endsValue).getD false = false) := by
        rcases List.eq_nil_or_concat ws with rfl | ⟨ws', y, rfl⟩
        · have := st.words.1; simp at this; rw [if_neg (by rw [lt64, swz, this]; decide)]; rfl
        · rw [List.concat_eq_append] at st ⊢
          have := st.words.1; simp at this
          rw [if_pos (by rw [lt64, swz, this]; simp only [UInt64.reduceToNat]; omega), valueEnds_eq (getLast_word st.words (by omega))]
          simp
      rw [last]
      by_cases z : c = 47 ∧ (ws.getLast?.map endsValue).getD false = false
      · rw [if_pos z, if_pos (by simpa using z)]; 
        have sl := c3.le
        have se := slashEnd_eq N h (i + 1) e l c3 (by omega) (by omega)
        cases hq : slashed' l with
        | none => rw [hq] at se; have se : slashEnd N h (i + 1) e = 0 := se; rw [se, if_pos (by decide)]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
        | some x =>
          obtain ⟨u, r⟩ := x
          rw [hq] at se; obtain ⟨s1, s2⟩ := se
          generalize slashEnd N h (i + 1) e = j at s1 s2 ⊢
          have l1 := s1.le; have l2 := s2.le; simp only [List.length_cons] at l2
          rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj]; simp only [UInt64.reduceToNat]; omega)]
          have bh : (bsize h).toNat = h.length := size_at h (by omega)
          have C := compile_eq (m := bsize h) s1 (by omega : j.toNat ≤ t.toNat) (by omega) (by omega) (by omega) st.whole cv vl
          generalize compile (i + 1) j t (bsize h) h v = g at C ⊢
          have ck := C.keep; rw [bh] at ck
          dsimp only
          by_cases ok : g.ok = 1
          · obtain ⟨p, hp, _⟩ := C.fine ok
            rw [if_neg (by simp [hp]), if_neg (by simp [ok])]
            have n0 : g.ok ≠ 0 := by rw [ok]; decide
            exact one' g.h g.v t (j + 1) 5 (i + 1) j (.ere u) r (C.cached n0).1 (C.size n0) ck (Nat.le_refl _) rm.1 (ck.str s2.cons.2.2.1 (.inl he)) ⟨rfl, ck.str s1 (.inl (by omega)), by simp [hp]⟩ (fun _ => by omega)
          · rw [show (g.ok != 1) = true by simpa using ok, if_pos rfl]
            refine ⟨⟨ck, Nat.le_refl _, rm.1⟩, ?_, ⟨hw, hnm⟩, fun r => ?_, fun r => absurd r ok⟩
            · show g.ok.toNat ≤ 3; rcases C.small with r | r | r <;> rw [r] <;> decide
            · rw [if_pos (by rw [C.refused r]; rfl)]
      rw [if_neg z, if_neg (by simpa using z)]
      obtain ⟨sg, sto⟩ := signAt_eq c l i
      have sp : ∀ (G : String → Option (List Word)), (match signs.find? (fun s => (txt s).isPrefixOf (c :: l)) with
          | some s => if s = "**" ∨ s = "**=" ∨ s = ">>" then none else G s
          | none => none) = match specSign (c :: l) with | some s => G s | none => none := by
        intro G; rw [specSign]; cases signs.find? (fun s => (txt s).isPrefixOf (c :: l)) with
        | none => rfl
        | some s => simp only; split <;> rfl
      rw [sp]
      generalize hq : signAt c.toUInt64 (l.headD 0).toUInt64 i = q at sg sto ⊢
      generalize (signAt c.toUInt64 (l.headD 0).toUInt64 0).to = len at sg sto
      cases hs : specSign (c :: l) with
      | none =>
        rw [hs] at sg
        have : (q.k == 0 || q.k == 2) = true := by rcases sg with r | r <;> simp [r]
        rw [if_pos this]; rcases sg with r | r
        · rw [r]; exact stop 0 _ (by decide) (by decide) (fun _ => rfl)
        · rw [r]; exact stop 2 _ (by decide) (by decide) (fun r => absurd r (by decide))
      | some g =>
        rw [hs] at sg
        rcases sg with r | ⟨r1, r2⟩
        · rw [r, if_pos (by decide)]; exact stop 2 _ (by decide) (by decide) (fun r => absurd r (by decide))
        · have big : ∀ p ∈ signCodes, p.2 ≠ 0 ∧ p.2 ≠ 2 ∧ p.2 ≠ 5 := by decide
          have b := big _ r1
          have pre : (txt g).isPrefixOf (c :: l) = true := by
            rw [specSign] at hs; split at hs
            · rename_i s' h'; split at hs; cases hs; cases hs; simpa using List.find?_some h'
            · cases hs
          obtain ⟨t', ht'⟩ := List.isPrefixOf_iff_prefix.1 pre
          have pos : 0 < (txt g).length := by
            have : ∀ p ∈ signCodes, 0 < (txt p.1).length := by decide
            exact this _ r1
          obtain ⟨u, u1, u2⟩ := (s.of_eq ht'.symm).append
          have : q.to = u := UInt64.toNat_inj.1 (by have := u1.le; have := u2.le; have := UInt64.toNat_lt e; rw [sto, add_nat _ _ (by omega), r2]; omega)
          rw [if_neg (by simp [b.1, b.2.1])]; simp only
          have dr : l.drop ((txt g).length - 1) = t' := by
            have : (c :: l).drop (txt g).length = t' := by rw [← ht']; simp
            rw [← this]; conv => rhs; rw [show (txt g).length = (txt g).length - 1 + 1 by omega, List.drop_succ_cons]
          rw [dr, this]
          exact same u q.k 0 0 (.op g) t' u2 (by show (g, q.k) ∈ opCodes; simp [opCodes, r1]) (by simp [b.2])
