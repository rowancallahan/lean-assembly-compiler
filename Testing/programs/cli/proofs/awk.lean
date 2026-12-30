-- uses: AwkSpec Whole ReadNum WordLoop StartProof
-- lib: Print
/-! ## awk: the program does what `spec` says
All proofs before this one are parts of it: words (WordLoop.lean), tree (RuleRead.lean), values and fields (Mem*.lean), the interpreter (ExecProof.lean), rules, lines and files (FileProof.lean), options (StartProof.lean). -/
/-! ### The reason goes out -/
theorem reason_eq (x : List UInt8) (o : Bytes) :
    reason x 1 o = o ++ Reason.program.text ∧ reason x 2 o = o ++ txt " is not a whole number; this awk calculates with whole numbers only" ∧ reason x 3 o = o ++ txt " is too large; this awk calculates with whole numbers up to 2^53" ∧
    reason x 4 o = o ++ Reason.zero.text ∧ reason x 5 o = o ++ Reason.field.text ∧ reason x 7 o = o ++ Reason.pattern.text ∧ reason x 8 o = o ++ Reason.steps.text ∧
    reason x 20 o = o ++ txt "this awk does not have arrays yet" ∧ reason x 21 o = o ++ txt "there is no room left for texts" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [reason]; repeat rw [if_neg (by decide)]
     try rw [if_pos (by decide)]
     simp only [say_eq, List.append_assoc]; exact congrArg (o ++ ·) (by decide +kernel))
theorem format_text (x : List UInt8) (o : Bytes) : reason x 9 o = o ++ Reason.format.text := by
  rw [reason]; repeat rw [if_neg (by decide)]
  rw [if_pos (by decide)]; simp only [say_eq, List.append_assoc]; exact congrArg (o ++ ·) (by decide +kernel)
/-- the two ways in which the program may say less than the specification -/
def Unready (out : Bytes) : Prop := out = (Answer.mk 2 true (txt "awk: this awk does not have arrays yet\n")).bytes ∨ out = (Answer.mk 2 true (txt "awk: there is no room left for texts\n")).bytes
def wrong (q : Reason) : Answer := .mk 2 true (txt "awk: " ++ q.text ++ [10])
theorem why_plain (x : List UInt8) (e a b : UInt64) (h : Buf) (t : Bytes) (h2 : e ≠ 2) (h3 : e ≠ 3) (r : ∀ o, reason x e o = o ++ t) : why x e a b h = (Answer.mk 2 true (txt "awk: " ++ t ++ [10])).bytes := by
  rw [why]
  rw [show (e == 2 || e == 3) = false by simp [h2, h3], if_neg (by decide), r, say_eq, show unpack 8 138419074913 = txt "awk: " by decide +kernel]; simp [put, Answer.bytes]
theorem why_eq (x : List UInt8) (r : Ans) (q : Reason) (w : Why r q) : why x r.e r.a r.b r.s.h = (wrong q).bytes := by
  have R := reason_eq x
  have num : ∀ {t : Bytes} {v : Bytes} (e : UInt64), (e == 2 || e == 3) = true → Str r.s.h r.a r.b v ∧ r.s.h.length < 2 ^ 32 → (∀ o, reason x e o = o ++ t) → why x e r.a r.b r.s.h = (Answer.mk 2 true (txt "awk: " ++ (v ++ t) ++ [10])).bytes := by
    intro t v e he ⟨s, hh⟩ rr
    rw [why]
    rw [he, if_pos rfl, rr, say_eq, outAt_eq v _ _ _ _ _ s (by have := s.le; omega)]
    rw [show unpack 8 138419074913 = txt "awk: " by decide +kernel]; simp [put, Answer.bytes]
  cases q with
  | program => rw [show r.e = 1 from w]; exact why_plain x 1 _ _ _ _ (by decide) (by decide) fun o => (R o).1
  | notWhole v => rw [w.1]; exact num 2 rfl w.2 fun o => (R o).2.1
  | large v => rw [w.1]; exact num 3 rfl w.2 fun o => (R o).2.2.1
  | zero => rw [show r.e = 4 from w]; exact why_plain x 4 _ _ _ _ (by decide) (by decide) fun o => (R o).2.2.2.1
  | field => rw [show r.e = 5 from w]; exact why_plain x 5 _ _ _ _ (by decide) (by decide) fun o => (R o).2.2.2.2.1
  | format => rw [show r.e = 9 from w]; exact why_plain x 9 _ _ _ _ (by decide) (by decide) fun o => format_text x o
  | pattern => rw [show r.e = 7 from w]; exact why_plain x 7 _ _ _ _ (by decide) (by decide) fun o => (R o).2.2.2.2.2.1
  | steps => rw [show r.e = 8 from w]; exact why_plain x 8 _ _ _ _ (by decide) (by decide) fun o => (R o).2.2.2.2.2.2.1
theorem why20 (x a b h) : Unready (why x 20 a b h) := .inl (why_plain x 20 a b h _ (by decide) (by decide) fun o => (reason_eq x o).2.2.2.2.2.2.2.1)
theorem why21 (x a b h) : Unready (why x 21 a b h) := .inr (why_plain x 21 a b h _ (by decide) (by decide) fun o => (reason_eq x o).2.2.2.2.2.2.2.2)
theorem why1 (x a b h) : why x 1 a b h = (wrong .program).bytes := why_plain x 1 a b h _ (by decide) (by decide) fun o => (reason_eq x o).1
/-! ### The first state -/
theorem zerosN_eq (n : Nat) : ∀ (k : UInt64) (b : Buf), k.toNat ≤ n → zerosN n k b = b ++ List.replicate k.toNat 0 := by
  induction n with
  | zero => intro k b h; rw [zerosN, show k.toNat = 0 by omega]; simp
  | succ n ih =>
    intro k b h; rw [zerosN]
    by_cases q : k = 0
    · subst q; simp
    · obtain ⟨h1, h2⟩ := pred_nat k q
      rw [if_neg (by simpa using q), ih _ _ (by omega), h1, bpush_eq, List.append_assoc]; congr 1
      rw [show k.toNat = (k.toNat - 1) + 1 by omega, List.replicate_succ]; simp
theorem getD_zeros (n j : Nat) : (List.replicate n (0 : UInt64)).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
/-- the state in which the program begins -/
theorem first_state {h v nm : Buf} {t : UInt64} {own : List Bytes} {vs : List (Bytes × Val)} (V : Vals h v nm t own vs) (t0 : 0 < t.toNat) (T : Buf) (r : UInt64) (hr : r.toNat ≤ 500001) :
    State { c := h.take t.toNat, names := ownVars ++ own, t := T, r := r.toNat } { v := stateV v r t 2000000, h := h, o := [] } ⟨vs, [], .field [], [], [], [], 0⟩ := by
  have hs := V.size; have up := V.up; have cl := V.cells; have nn := V.names.1; have nf := V.few
  have n12 : (ownVars ++ own).length = 12 + own.length := by rw [List.length_append, own12]
  have cc : (t + (2000000 - t) / 2).toNat = t.toNat + (2000000 - t.toNat) / 2 := by
    rw [add_nat _ _ (by rw [UInt64.toNat_div, sub_nat _ _ (by simp only [UInt64.reduceToNat]; exact up)]; simp only [UInt64.reduceToNat]; omega), UInt64.toNat_div, sub_nat _ _ (by simp only [UInt64.reduceToNat]; exact up)]; simp only [UInt64.reduceToNat]
  have szv : (bsize v).toNat = 12 + 3 * (12 + own.length) := by rw [size_at _ (by omega), cl]
  have r3 : (r + 300001).toNat = r.toNat + 300001 := by
    have : (300001 : UInt64).toNat = 300001 := by decide +kernel
    rw [add_nat _ _ (by omega), this]
  generalize hs' : Mem.mk (stateV v r t 2000000) h [] = s
  have A : ∀ j, s.at j = if j = 0 ∨ j = 7 then t else if j = 1 ∨ j = 8 then t + (2000000 - t) / 2 else if j = 9 then t + (t + (2000000 - t) / 2 - t) / 2 else if j = 10 then bsize v else if j = 11 then 4 else if j = 14 then bsize v + r + 1 else v.getD j 0 := by
    intro j; subst hs'
    show (stateV v r t 2000000).getD j 0 = _
    have z1 : ∀ (b : Buf), (bpush b 0).getD j 0 = b.getD j 0 := by
      intro b; rw [bpush_eq, getD_append]; split
      · rfl
      · rename_i q; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.1 q)]
        cases j - b.length <;> rfl
    rw [stateV]
    rw [z1, zerosN_eq _ _ _ (by omega), getD_append]
    simp only [bset_len]
    have l0 : ∀ (b : Buf) (i x : UInt64), (bset b i x).length = b.length := bset_len
    by_cases jl : j < v.length
    · rw [if_pos jl]
      rw [getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega),
        getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [l0, UInt64.reduceToNat]; omega), getD_set' _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]
      simp only [UInt64.reduceToNat]
      by_cases q0 : j = 0; subst q0; simp
      by_cases q1 : j = 1; subst q1; simp
      by_cases q7 : j = 7; subst q7; simp
      by_cases q8 : j = 8; subst q8; simp
      by_cases q9 : j = 9; subst q9; simp
      by_cases q10 : j = 10; subst q10; simp
      by_cases q11 : j = 11; subst q11; simp
      by_cases q14 : j = 14; subst q14; simp
      rw [if_neg (Ne.symm q14), if_neg (Ne.symm q11), if_neg (Ne.symm q10), if_neg (Ne.symm q9), if_neg (Ne.symm q8), if_neg (Ne.symm q7), if_neg (Ne.symm q1), if_neg (Ne.symm q0), if_neg (show ¬ (j = 0 ∨ j = 7) by omega), if_neg (show ¬ (j = 1 ∨ j = 8) by omega), if_neg q9, if_neg q10, if_neg q11, if_neg q14]
    · rw [if_neg jl, getD_zeros, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have low : ∀ j, j < 13 → j ≠ 0 → j ≠ 1 → j ≠ 7 → j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → s.at j = 0 := fun j h1 a b c d e f g => by rw [A, if_neg (by omega), if_neg (by omega), if_neg e, if_neg f, if_neg g, if_neg (by omega)]; exact V.low j (by omega)
  have hi : ∀ j, 12 ≤ j → j ≠ 14 → s.at j = v.getD j 0 := fun j hj j14 => by rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have a0 : s.at 0 = t := by rw [A]; rfl
  have a1 : s.at 1 = t + (2000000 - t) / 2 := by rw [A]; rfl
  have a7 : s.at 7 = t := by rw [A]; rfl
  have a8 : s.at 8 = t + (2000000 - t) / 2 := by rw [A]; rfl
  have hh : s.h = h := by subst hs'; rfl
  have lo : s.lo = t.toNat := by unfold Mem.lo; rw [a1, a8, if_pos rfl, a7]
  have pp : s.p = t.toNat := by unfold Mem.p; rw [a0]
  have cv : Cached (12 + 3 * (12 + own.length) + (r.toNat + 300001)) s.v ∧ s.v.length = 12 + 3 * (12 + own.length) + (r.toNat + 300001) + 1 := by
    subst hs'; show Cached _ (stateV v r t 2000000) ∧ (stateV v r t 2000000).length = _; rw [stateV]; rw [zerosN_eq _ _ _ (by omega), bpush_eq]
    exact ⟨⟨_, [], rfl, by simp only [List.length_append, bset_len, List.length_replicate, cl, r3], .nil⟩, by simp only [List.length_append, bset_len, List.length_replicate, cl, r3]; exact rfl⟩
  obtain ⟨cv, vl⟩ := cv
  have not5 : ∀ j x, 0 < j → (ownVars ++ own)[j]? = some x → v.getD (12 + 3 * j) 0 ≠ 5 := by
    intro j x j0 hx e
    have := V.vars j x j0 hx; rw [e] at this
    rcases this with ⟨_, h, _⟩ | h
    · exact absurd h (by decide)
    · cases hy : (look vs x).getD .none <;> rw [hy] at h
      · exact absurd (show (5 : UInt64) = 1 from h) (by decide)
      all_goals exact absurd h.1 (by decide)
  refine ⟨⟨by rw [hh]; exact hs, by rw [n12]; exact cv, by rw [vl]; omega, ⟨⟨own, rfl⟩, V.names.2.2⟩, by rw [a7]; simp only [List.length_take]; omega, by rw [a8, cc]; simp only [List.length_take]; omega, by rw [lo, pp, a1, a8, cc]; exact ⟨Nat.le_refl _, by omega, .inl rfl⟩, ?_, fun i hi => ?_, .inl (low 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩,
    fun j x j0 hx => ?_, ⟨fun j x j0 hx => ?_, fun j x j0 hx k5 => ?_, fun j x j0 j12 hx => ?_, rfl, ?_, ⟨?_, show 0 < 50000 by decide, fun _ h => absurd h (by simp)⟩, ⟨[], ⟨⟨?_, by simp⟩, fun j e h => by simp at h, by simp⟩, fun _ _ _ _ => rfl, rfl⟩⟩, ?_, fun i x hx => by simp at hx, ⟨[], ⟨by rw [A]; rfl, rfl⟩, ?_, ?_⟩, by subst hs'; rfl, ?_, fun k hk => ?_⟩
  · rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, szv, n12]
  · simp only [List.length_take] at hi; rw [hh]; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take, if_pos (by omega)]
  · rw [hi _ (by omega) (by omega), hi _ (by omega) (by omega), hi _ (by omega) (by omega)]
    exact ((V.vars j x j0 hx).mono (h' := s.h) (Q := Live s) fun w sw o => ⟨by rw [hh]; exact sw, .inl (by rw [a7]; exact o)⟩).imp (fun z => ⟨.inl z.2.1, z.2.2⟩) fun z => (isV_R _ _ _ _ _).2 z
  · have n5 := not5 j x j0 hx
    rw [hi _ (by omega) (by omega)]
    refine ⟨?_, (V.known j x j0 hx).trans ?_⟩
    · exact (decide_eq_false n5).symm
    · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨fun h => ⟨h, n5⟩, fun h => h.1⟩
  · rw [hi _ (by omega) (by omega)] at k5; exact absurd k5 (not5 j x j0 hx)
  · exact V.base j x j0 j12 (by rw [← hx]; exact (List.getElem?_append_left (by rw [own12]; exact j12)).symm)
  · rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, Ctx.f_eq, n12, add_nat _ _ (by rw [add_nat _ _ (by omega)]; simp only [UInt64.reduceToNat]; omega), add_nat _ _ (by omega), szv]; simp only [UInt64.reduceToNat]; omega
  · rw [Ctx.f_eq, n12, hi _ (by omega) (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · rw [hi 13 (by omega) (by omega), V.low 13 (by omega)]; rfl
  · rw [low 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), low 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact ⟨rfl, by simp, .inl rfl⟩
  · rw [low 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), low 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact Str.empty (by simp)
  · rw [low 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact .inl (by simp)
  · rw [low 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact ⟨rfl, (by decide : 0 < 256)⟩
  · rw [n12, hi _ (by omega) (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
/-- the first cells of v -/
def first48 : Buf := List.replicate 12 0 ++ [0, 0, 0, 2, 0, 0, 2, 0, 0, 3, 0, 1, 3, 0, 1, 3, 1, 2, 3, 2, 3, 1, 0, 0, 2, 0, 0, 2, 0, 0, 3, 3, 7, 3, 3, 7]
theorem first48_len : first48.length = 48 := by decide
/-- a name of the program has no value at first -/
theorem no_first {own h nm t j x} (N : Names own h nm t) (big : 12 ≤ j) (hx : (ownVars ++ own)[j]? = some x) : look firstVars x = none := by
  have new : x ∉ ownVars := by
    intro m; obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 m
    have il := (List.getElem?_eq_some_iff.1 hi).1
    have h2 : (ownVars ++ own)[i]? = some x := by rw [List.getElem?_append_left il]; exact hi
    have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hx).1 N.2.2).1 (hx.trans h2.symm)
    rw [own12] at il; omega
  have k : ∀ p ∈ firstVars, p.1 ∈ ownVars := by decide +revert
  rw [look, List.find?_eq_none.2 fun p hp q => new (by have := k p hp; simp at q; rwa [q] at this)]; rfl
/-- the names and what they begin with -/
theorem first_vals {h nm : Buf} {t : UInt64} {own : List Bytes} (hs : h.length = 2000000) (up : t.toNat ≤ 2000000) (t7 : 7 ≤ t.toNat) (N : Names own h nm t.toNat) (nf : nm.length ≤ 2000002) (h7 : ∀ j, j < 7 → h.getD j 0 = [(32 : UInt64), 10, 28, 37, 46, 54, 103].getD j 0) :
    Vals h (zerosN 1099511627776 (bsize nm / 2 * 3) (ownV (zerosN 1099511627776 12 bnew))) nm t own firstVars := by
  have nn := N.1
  have e1 : (bsize nm / 2 * 3).toNat = 3 * own.length := by rw [UInt64.toNat_mul, UInt64.toNat_div, size_at _ (by omega), nn]; simp only [UInt64.reduceToNat]; omega
  have e2 : ownV (zerosN 1099511627776 12 bnew) = first48 := by rw [zerosN_eq _ _ _ (by decide)]; rfl
  rw [zerosN_eq _ _ _ (by omega), e1, e2]
  have piece : ∀ (a b : UInt64) (w : Bytes), a.toNat + w.length = b.toNat → b.toNat ≤ 7 → (∀ k (hk : k < w.length), [(32 : UInt64), 10, 28, 37, 46, 54, 103].getD (a.toNat + k) 0 = w[k].toUInt64) → Str h a b w :=
    fun a b w h1 h2 h3 => ⟨h1, by omega, fun k hk => by rw [h7 _ (by omega)]; exact h3 k hk⟩
  refine ⟨hs, up, N, nf, by simp [first48_len]; omega, fun j hj => ?_, fun j x j0 hx => ?_, fun j x j0 j12 hx => ?_, fun j x j0 hx => ?_⟩
  · rw [getD_append, if_pos (by simp [first48_len]; omega)]
    have : ∀ j, j < 15 → first48.getD j 0 = 0 := by decide
    exact this j hj
  · by_cases big : 12 ≤ j
    · rw [getD_append, if_neg (by simp [first48_len]; omega), getD_zeros, no_first N big hx]; rfl
    · have jl : j < ownVars.length := by rw [own12]; omega
      rw [List.getElem?_append_left jl] at hx
      rw [getD_append, if_pos (by simp [first48_len]; omega)]
      have : ∀ j, j < 12 → 0 < j → (look firstVars (ownVars[j]?.getD [])).isSome = decide (first48.getD (12 + 3 * j) 0 ≠ 0) := by decide +kernel
      have := this j (by omega) j0; rwa [hx] at this
  · have : ∀ j, j < 12 → 0 < j → (look firstVars (ownVars[j]?.getD [])).isSome = true := by decide +kernel
    have := this j j12 j0; rwa [hx] at this
  · by_cases big : 12 ≤ j
    · rw [getD_append, getD_append, getD_append, if_neg (by simp [first48_len]; omega), if_neg (by simp [first48_len]; omega), if_neg (by simp [first48_len]; omega), getD_zeros, getD_zeros, getD_zeros]
      rw [no_first N big hx]; exact .inl ⟨trivial, rfl, rfl⟩
    · have jl : j < ownVars.length := by rw [own12]; omega
      rw [List.getElem?_append_left jl] at hx
      rw [getD_append, getD_append, getD_append, if_pos (by simp [first48_len]; omega), if_pos (by simp [first48_len]; omega), if_pos (by simp [first48_len]; omega)]
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hx <;> right
      · exact ⟨rfl, by decide, by decide⟩
      · exact ⟨rfl, by decide, by decide⟩
      · exact ⟨rfl, piece 0 1 _ (by decide) (by decide) (by decide), by show (1 : UInt64).toNat ≤ _; simp only [UInt64.reduceToNat]; omega⟩
      · exact ⟨rfl, piece 0 1 _ (by decide) (by decide) (by decide), by show (1 : UInt64).toNat ≤ _; simp only [UInt64.reduceToNat]; omega⟩
      · exact ⟨rfl, piece 1 2 _ (by decide) (by decide) (by decide), by show (2 : UInt64).toNat ≤ _; simp only [UInt64.reduceToNat]; omega⟩
      · exact ⟨rfl, piece 2 3 _ (by decide) (by decide) (by decide), by show (3 : UInt64).toNat ≤ _; simp only [UInt64.reduceToNat]; omega⟩
      · exact rfl
      · exact ⟨rfl, by decide, by decide⟩
      · exact ⟨rfl, by decide, by decide⟩
      · exact ⟨rfl, piece 3 7 _ (by decide) (by decide) (by decide), by show (7 : UInt64).toNat ≤ _; simp only [UInt64.reduceToNat]; omega⟩
      · exact ⟨rfl, piece 3 7 _ (by decide) (by decide) (by decide), by show (7 : UInt64).toNat ≤ _; simp only [UInt64.reduceToNat]; omega⟩
/-! ### The whole program -/
/-- the constants alone, cut out of the heap -/
theorem str_take {h : Buf} {a b : UInt64} {w : Bytes} {t : Nat} (s : Str h a b w) (hb : b.toNat ≤ t) : Str (h.take t) a b w :=
  ⟨s.1, by simp only [List.length_take]; have := s.2.1; omega, fun k hk => by
    have := s.1; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take, if_pos (by omega)]; simpa only [List.getD_eq_getElem?_getD] using s.2.2 k hk⟩
theorem take_str {h h' : Buf} {a b : UInt64} {w : Bytes} {t : Nat} (ht : t ≤ h'.length) (k : ∀ i, i < t → h'.getD i 0 = h.getD i 0) (s : Str (h.take t) a b w) : Str h' a b w ∧ b.toNat ≤ t := by
  have l1 := s.1; have l2 := s.2.1; simp only [List.length_take] at l2
  refine ⟨⟨l1, by omega, fun j hj => ?_⟩, by omega⟩
  rw [k _ (by omega)]; have := s.2.2 j hj; simp only [List.getD_eq_getElem?_getD] at this ⊢; rwa [List.getElem?_take, if_pos (by omega)] at this
theorem words_take {names h w ws} {t : Nat} (W : Words names h w ws) (B : Below w t) : Words names (h.take t) w ws := by
  refine ⟨W.1, fun j hj => ?_⟩
  have p := W.2 j hj
  cases hw : ws[j] <;> rw [hw] at p
  case str => exact ⟨p.1, str_take p.2 (B j (.inl p.1))⟩
  case ere => exact ⟨p.1, str_take p.2.1 (B j (.inr p.1)), p.2.2⟩
  all_goals exact p
/-- the first seven bytes of the heap -/
theorem ownH_eq : ∃ H : Buf, ownH (zerosN 1099511627776 2000000 bnew) = H ∧ H.length = 2000000 ∧ ∀ j, j < 7 → H.getD j 0 = [(32 : UInt64), 10, 28, 37, 46, 54, 103].getD j 0 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [ownH, zerosN_eq _ _ _ (by decide)]; simp only [bset_len, List.length_append, List.length_replicate]; rfl
  · rw [zerosN_eq _ _ _ (by decide)]
    have hl : (bnew ++ List.replicate (2000000 : UInt64).toNat 0).length = 2000000 := by rw [List.length_append, List.length_replicate]; rfl
    generalize bnew ++ List.replicate (2000000 : UInt64).toNat (0 : UInt64) = b at hl
    have l0 : ∀ (b : Buf) (i x : UInt64), (bset b i x).length = b.length := bset_len
    intro j hj
    rw [ownH, getD_set' _ _ _ _ (by simp only [l0, hl]; decide), getD_set' _ _ _ _ (by simp only [l0, hl]; decide), getD_set' _ _ _ _ (by simp only [l0, hl]; decide), getD_set' _ _ _ _ (by simp only [l0, hl]; decide),
      getD_set' _ _ _ _ (by simp only [l0, hl]; decide), getD_set' _ _ _ _ (by simp only [l0, hl]; decide), getD_set' _ _ _ _ (by simp only [hl]; decide)]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
/-- what goes out at the end -/
theorem answerR_eq {c : Ctx} {r : Ans} {m : Except Reason (Unit × Awk)} (x : List UInt8) (p : Sim c r m (fun _ _ _ _ _ => True)) :
    answerR x r = (match m with | .error q => wrong q | .ok (_, s) => (⟨s.status.toUInt8, false, s.out⟩ : Answer)).bytes ∨ Unready (answerR x r) := by
  rw [answerR]; dsimp only
  rcases p with e | e | p
  · rw [e, if_pos (by decide)]; exact .inr (why20 _ _ _ _)
  · rw [e, if_pos (by decide)]; exact .inr (why21 _ _ _ _)
  · left; cases m with
    | error q => rw [if_pos (by simpa using p.ne)]; exact why_eq x r q p
    | ok y =>
      obtain ⟨_, st⟩ := y
      obtain ⟨e, S, _⟩ := p
      rw [e, if_neg (by decide), bget_at' r.s 6 6 rfl, S.out]
      have : (r.s.at 6).toUInt8 = st.status.toUInt8 := by rw [← S.status.1]; rfl
      simp only [put, Answer.bytes, this, List.append_assoc]; rfl
theorem start1_eq {x : List UInt8} {e p : UInt64} {o : Buf} {a : Bytes} {names fs : List Bytes} {opts : List (UInt8 × Bytes)} (ha : Seg x p e (words (a :: names))) (h0 : ∀ b ∈ a :: names, 0 ∉ b) (hf : Seg x e (len x) (fs.flatMap fun f => size4 f.length ++ f)) (hl : Listed x [] opts o) (hc : opts.length < 2 ^ 33) :
    start1 x e p o = (match program a with
      | none => wrong .program
      | some rs => match given opts firstVars with
        | none => wrong .program
        | some vs => match (runAll maxSteps rs ((if names = [] then [[]] else names).zip fs)) ⟨vs, [], .field [], [], [], [], 0⟩ with
          | .error q => wrong q
          | .ok (_, s) => (⟨s.status.toUInt8, false, s.out⟩ : Answer)).bytes ∨ Unready (start1 x e p o) := by
  obtain ⟨g1, g2, g3, g4⟩ := arg_step ha (h0 a (by simp))
  have hx := ha.1
  rw [start1]; dsimp only
  generalize argEnd (len' x) x p = i at g1 g2 g3 ⊢
  have l1 := g1.le; have sz := g1.size; have l3 := g3.le
  have j7 : (7 + (i - p)).toNat = 7 + a.length := by rw [add_nat _ _ (by rw [sz]; simp only [UInt64.reduceToNat]; omega), sz]; rfl
  by_cases big : (2000000 : UInt64) ≤ 7 + (i - p)
  · rw [if_pos big]; exact .inr (why21 _ _ _ _)
  rw [if_neg big]
  rw [UInt64.le_iff_toNat_le, j7] at big; simp only [UInt64.reduceToNat] at big
  generalize 7 + (i - p) = j at j7 ⊢
  obtain ⟨H, hH, h1, h2⟩ := ownH_eq
  rw [hH]
  obtain ⟨m1, m2⟩ := loadAt_eq a 1099511627776 p i 7 H g1 (by omega) (by rw [h1]; decide) (by rw [h1]; simp only [UInt64.reduceToNat]; omega) j (by rw [j7]; rfl)
  generalize loadAt 1099511627776 x p i 7 H = H1 at m1 m2 ⊢
  have hl1 : H1.length = 2000000 := m2.1.trans h1
  have W := words3_eq maxSteps 7 j j H1 [] [] (bpush bnew 0) a [] [] m1 (Nat.le_refl _) ⟨[], [], rfl, rfl, .nil⟩ (by decide) ⟨⟨rfl, fun j hj => absurd hj (by simp)⟩, fun j q => absurd q (by simp), ⟨rfl, fun j hj => absurd hj (by simp), by decide⟩, by rw [hl1]; exact ⟨by omega, by decide⟩, hl1⟩ (by simp) (by simp)
  have W : Worded H1 j [] [] (wordsOf maxSteps none a) (words3 1099511627776 7 j j H1 bnew bnew (bpush bnew 0)) := W
  generalize words3 1099511627776 7 j j H1 bnew bnew (bpush bnew 0) = r at W ⊢
  by_cases k1 : r.ok = 1
  rotate_left
  · rw [if_pos (by simpa using k1)]
    rcases W.small with z | z | z
    · rw [z]; left; rw [program, W.refused z]; exact why1 _ _ _ _
    · exact absurd z k1
    · rw [z]; exact .inr (why21 _ _ _ _)
  rw [if_neg (by simpa using k1)]
  obtain ⟨ws, own, w1, w2⟩ := W.fine k1
  rw [List.nil_append, List.nil_append] at w2
  have sizes := W.sizes
  have hl2 : r.h.length = 2000000 := W.keep.1.1.trans hl1
  have rt : r.t.toNat ≤ 2000000 := by have := W.keep.2.2; omega
  have jt := W.keep.2.1
  have sw : Short r.w := by unfold Short; omega
  have RR := rules_eq (words_take w2.words w2.below) sw maxSteps 0 ws bnew bnew [] ⟨0, rfl, Nat.zero_le _, rfl⟩ (by show (0 : Nat) ≤ _; omega) (by show (0 : Nat) ≤ _; omega) rfl
  have RR : Ruled (ownVars ++ own) (r.h.take r.t.toNat) bnew [] (rulesAt maxSteps ws) (rulesOf 1099511627776 0 r.w bnew bnew) := RR
  have pr : program a = rulesAt maxSteps ws := by rw [program, w1]; rfl
  rw [pr]
  generalize rulesOf 1099511627776 0 r.w bnew bnew = y at RR ⊢
  by_cases k2 : y.ok = 1
  rotate_left
  · rw [if_pos (by simpa using k2)]
    rcases RR.small with z | z | z
    · rw [z]; left; rw [RR.refused z]; exact why1 _ _ _ _
    · exact absurd z k2
    · rw [z]; exact .inr (why21 _ _ _ _)
  rw [if_neg (by simpa using k2)]
  obtain ⟨rs, r1, r2⟩ := RR.fine k2
  rw [r1]; dsimp only
  rw [List.nil_append] at r2
  have h7 : ∀ k, k < 7 → r.h.getD k 0 = [(32 : UInt64), 10, 28, 37, 46, 54, 103].getD k 0 := fun k hk => by
    rw [W.keep.1.cells (.inl (by omega)), m2.cells (.inl (by simp only [UInt64.reduceToNat]; omega))]; exact h2 k hk
  have V := first_vals hl2 rt (by omega) w2.names sizes.2 h7
  have ol := listed_len opts o hl
  have B := startV_eq opts 1099511627776 0 [] o _ _ _ _ _ _ hl rfl (by rw [List.nil_append]; omega) (by omega) hx V
  rw [List.nil_append] at B
  generalize startV 1099511627776 x 0 o r.h r.t (zerosN 1099511627776 (bsize r.nm / 2 * 3) (ownV (zerosN 1099511627776 12 bnew))) r.nm = q at B ⊢
  by_cases k3 : q.ok = 1
  rotate_left
  · rw [if_pos (by simpa using k3)]
    rcases B.small with z | z | z
    · rw [z]; left; rw [B.refused z]; exact why1 _ _ _ _
    · exact absurd z k3
    · rw [z]; exact .inr (why21 _ _ _ _)
  rw [if_neg (by simpa using k3)]
  obtain ⟨vs, more, b1, b2, b3, b4⟩ := B.fine k3
  rw [b1]; dsimp only
  have yl := RR.few.2; have rl := r2.length
  have rc : (bsize y.l / 4).toNat = rs.length := by rw [UInt64.toNat_div, size_at _ (by omega), rl]; simp only [UInt64.reduceToNat]; omega
  have S := first_state b2 (by omega) y.t (bsize y.l / 4) (by omega)
  have R : Rules' { c := q.h.take q.t.toNat, names := ownVars ++ (own ++ more), t := y.t, r := (bsize y.l / 4).toNat } rs y.l := by
    refine ⟨r2.other (fun a b w s => ?_) (fun i z hz => ?_), yl, rc⟩
    · obtain ⟨s1, s2⟩ := take_str (h' := q.h) (by rw [b2.size]; exact rt) (fun i hi => b3.cells (.inl hi)) s
      exact str_take s1 (by omega)
    · rw [← List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1]; exact hz
  refine answerR_eq x (wholeR_eq R hf ?_ S)
  by_cases n0 : names = []
  · subst n0; have : i + 1 = e := g3.nil_eq
    rw [if_neg (by rw [this, lt64]; omega), if_pos rfl]; exact .inr ⟨rfl, rfl, this, by omega⟩
  · have ne : i + 1 < e := by
      rw [lt64]; have : i + 1 ≠ e := fun z => n0 ((ops_end g3).1 z)
      have : (i + 1).toNat ≠ e.toNat := fun z => this (UInt64.toNat_inj.1 z)
      omega
    rw [if_pos ne, if_neg n0]; exact .inl ⟨rfl, g3, fun b hb => h0 b (by simp [hb])⟩
/-- **`awk` prints exactly what `spec` says, and its last two bytes are: 1 if the text is a reason, and the exit status.** For all arguments (without a 0 byte, at most 255) and all files. Or it says that it does not have something yet (arrays, printf), or that there is no room left: `Unready` -/
theorem awk_correct (args fs : List (List UInt8)) (h : Fine args fs []) : m (block args fs []) = (spec args fs).bytes ∨ Unready (m (block args fs [])) := by
  have ha := all_eq (f := 0) (w := 0x40000000000040) (F := []) (W := [70, 118]) h (masked _ _ (by decide)) (masked _ _ (by decide))
  obtain ⟨hw, hfiles, _⟩ := block_at h
  rw [List.append_nil] at hfiles
  generalize block args fs [] = x at *
  rw [m, spec]; dsimp only
  generalize getAll (len' x) x 1 (argsEnd x) 0 0x40000000000040 0 bnew = g at ha ⊢
  cases ho : options [] [70, 118] [] args with
  | none => rw [ho] at ha; have ha : g.ops = 0 := ha; rw [if_pos (by simp [ha])]; exact .inl (why1 _ _ _ _)
  | some y =>
    obtain ⟨l, ops⟩ := y
    rw [ho] at ha
    obtain ⟨h1, h2, h3, t, h4, h5⟩ := ha
    rw [List.nil_append] at h4
    cases ops with
    | nil => rw [if_pos (by simp [(ops_end h2).2 rfl])]; exact .inl (why1 _ _ _ _)
    | cons a names =>
      have ne : g.ops ≠ argsEnd x := fun z => absurd ((ops_end h2).1 z) (by simp)
      rw [if_neg (by simp [h1, ne]), h4]
      have hc := options_count _ _ _ _ _ _ ho
      have := hw.1; have := hw.2; have := hfiles.1
      rcases start1_eq h2 h3 hfiles h5 (by simp only [List.length_nil] at hc; omega) with z | z
      · left; rw [z]; dsimp only
        cases program a with
        | none => rfl
        | some rs =>
          dsimp only
          cases given l firstVars with
          | none => rfl
          | some vs =>
            dsimp only
            show _ = Answer.bytes (match (runAll maxSteps rs _) _ with | .error r => _ | .ok (_, s) => _)
            cases (runAll maxSteps rs ((if names = [] then [[]] else names).zip fs)) ⟨vs, [], .field [], [], [], [], 0⟩ <;> rfl
      · exact .inr z
/-! ### What this theorem does not say
Not when the second case happens: a program that always answers "not yet" would satisfy it too. That ordinary programs get the first case is only tested, by the fuzzer on the compiled program. (Lean cannot run `m` in reasonable time: there every number of the 2,000,000 is a step.) -/
def gives (args fs : List String) (o : String) : Bool := spec (args.map (·.toUTF8.toList)) (fs.map (·.toUTF8.toList)) |>.bytes |> (· == o.toUTF8.toList ++ [0, 0])
#guard gives ["{ print $2 }"] ["a b c\nd e\n"] "b\ne\n"
#guard gives ["-F:", "-v", "k=3", "$1 > k { s += $1 } END { print s, NR }", "f"] ["5:x\n2:y\n7:z\n"] "12 3\n"
#guard gives ["BEGIN { for (i = 1; i <= 3; i++) t = t i; print t }"] [""] "123\n"
example : Fine [txt "{ print $2 }", txt "f"] [txt "a b\n"] [] := ⟨by decide, by decide, by decide⟩
/-- without a program: the first case, for the program too -/
example : m (block [] [] []) = (wrong .program).bytes := by
  rw [m]
  have ha := all_eq (args := []) (files := []) (inp := []) (f := 0) (w := 0x40000000000040) (F := []) (W := [70, 118]) ⟨by decide, by decide, by decide⟩ (masked _ _ (by decide)) (masked _ _ (by decide))
  generalize getAll _ _ 1 _ 0 0x40000000000040 0 bnew = g at ha ⊢
  rw [show options [] [70, 118] [] [] = some ([], []) by simp [options]] at ha
  obtain ⟨_, h2, _⟩ := ha
  rw [if_pos (by simp [(ops_end h2).2 rfl])]; exact why1 _ _ _ _
