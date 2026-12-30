-- uses: MemSub
/-! ### `printf` and `sprintf` (lib/AwkForm.lean) -/
theorem fillAt_eq (c : UInt8) : ∀ (n : Nat) (k t : UInt64) (h : Buf), k.toNat < n → h.length < 2 ^ 32 → t.toNat + k.toNat ≤ h.length → ∀ u : UInt64, u.toNat = t.toNat + k.toNat →
    Str (fillAt n k c.toUInt64 t h) t u (List.replicate k.toNat c) ∧ Keep h (fillAt n k c.toUInt64 t h) t.toNat u.toNat := by
  intro n
  induction n with
  | zero => intro k _ _ hk; exact absurd hk (Nat.not_lt_zero _)
  | succ n ih =>
    intro k t h hk hh ht u hu
    rw [fillAt]
    by_cases z : k = 0
    · subst z; rw [if_pos (by decide)]
      have : u = t := UInt64.toNat_inj.1 (by simpa using hu)
      rw [this]; exact ⟨Str.empty (by simpa using ht), Keep.refl _ _ _⟩
    · have k0 : k.toNat ≠ 0 := fun e => z (UInt64.toNat_inj.1 e)
      rw [if_neg (by simpa using z)]
      have k1 : (k - 1).toNat = k.toNat - 1 := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
      have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
      have b0 := bset_keep h t c.toUInt64
      obtain ⟨r1, r2⟩ := ih (k - 1) (t + 1) (bset h t c.toUInt64) (by omega) (by rw [bset_len]; exact hh) (by rw [bset_len]; omega) u (by omega)
      have o := r2.str (Str.one c (by rw [bset_len]; omega) (by rw [bset_len]; exact hh) (bset_get h t _ (by omega))) (.inl (Nat.le_refl _))
      refine ⟨?_, b0.then (by rw [t1] at r2; exact r2) (by omega) (by omega)⟩
      have e : k.toNat = (k.toNat - 1) + 1 := by omega
      rw [e, List.replicate_succ, ← k1]; exact o.join r1
/-- the flags -/
theorem flagAt_eq {h : Buf} {e : UInt64} (l : Bytes) : ∀ (n : Nat) (i : UInt64) (f : Spec'), Str h i e l → l.length < n →
    ∃ d, flagAt n h i e (if f.left then 1 else 0) (if f.zero then 1 else 0) = d ∧ d.l = (if (readFlags f l).1.left then 1 else 0) ∧ d.z = (if (readFlags f l).1.zero then 1 else 0) ∧
      Str h d.to e (readFlags f l).2 ∧ (readFlags f l).2.length ≤ l.length ∧ (readFlags f l).1.width = f.width ∧ (readFlags f l).1.prec = f.prec := by
  induction l with
  | nil =>
    intro n i f s hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [flagAt, if_pos (by simpa using s.nil.2)]; exact ⟨_, rfl, rfl, rfl, s, Nat.le_refl _, rfl, rfl⟩
  | cons c l ih =>
    intro n i f s hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, h4⟩ := s.cons
    rw [flagAt, if_neg (by simpa using h1)]; dsimp only; rw [h2]
    have e45 : (c.toUInt64 == 45) = (c == 45) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact u64_eq _ 45
    have e48 : (c.toUInt64 == 48) = (c == 48) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact u64_eq _ 48
    rw [e45, e48]
    by_cases q : c = 45
    · subst q; rw [if_pos (by decide)]
      obtain ⟨d, r1, r2, r3, r4, r5, r6⟩ := ih n (i + 1) { f with left := true } (by assumption) (by simp at hn; omega)
      exact ⟨d, r1, r2, r3, r4, by rw [readFlags]; simp only [List.length_cons]; omega, r6⟩
    by_cases q' : c = 48
    · subst q'; rw [if_neg (by decide), if_pos (by decide)]
      obtain ⟨d, r1, r2, r3, r4, r5, r6⟩ := ih n (i + 1) { f with zero := true } (by assumption) (by simp at hn; omega)
      exact ⟨d, r1, r2, r3, r4, by rw [readFlags]; simp only [List.length_cons]; omega, r6⟩
    rw [if_neg (by simpa using q), if_neg (by simpa using q')]
    have : readFlags f (c :: l) = (f, c :: l) := by rw [readFlags.eq_def]; split <;> simp_all
    rw [this]; exact ⟨_, rfl, rfl, rfl, s, Nat.le_refl _, rfl, rfl⟩
/-- the point and the digits behind it -/
def pointed (f : Spec') : Bytes → Spec' × Bytes
  | 46 :: l => ({ f with prec := some (valueOfDigits (l.takeWhile isDigit)) }, l.dropWhile isDigit)
  | l => (f, l)
theorem pointed_not (f : Spec') (l : Bytes) (h : ¬ l.head? = some 46) : pointed f l = (f, l) := by rw [pointed.eq_def]; split <;> simp_all
/-- all that stands between the % and its letter; the text behind it -/
def direct (l : Bytes) : Spec' × Bytes :=
  let (f, l) := readFlags ⟨false, false, 0, none⟩ l
  let f := { f with width := valueOfDigits (l.takeWhile isDigit) }; let l := l.dropWhile isDigit
  pointed f l
/-- the numbers of the program and what they mean; large ones are only known to be large -/
structure DirIs (l z w p : UInt64) (f : Spec') : Prop where
  l : l = if f.left then 1 else 0
  z : z = if f.zero then 1 else 0
  w : w.toNat = min f.width (2 ^ 40)
  p : p.toNat = match f.prec with | none => 0 | some k => 1 + min k (2 ^ 40)
theorem dropWhile_le (f : UInt8 → Bool) (l : Bytes) : (l.dropWhile f).length ≤ l.length := (List.dropWhile_suffix f).length_le
theorem dirAt_eq {h : Buf} {i e : UInt64} {l : Bytes} (s : Str h i e l) (hh : h.length < 2 ^ 32) :
    DirIs (dirAt h i e).l (dirAt h i e).z (dirAt h i e).w (dirAt h i e).p (direct l).1 ∧ Str h (dirAt h i e).to e (direct l).2 ∧ (direct l).2.length ≤ l.length := by
  have le := s.le; have s2 := s.2.1; have s1 := s.1
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [dirAt, hn]; dsimp only
  obtain ⟨d, r1, r2, r3, r4, r5, r6, r7⟩ := flagAt_eq l n i ⟨false, false, 0, none⟩ s (by omega)
  rw [show flagAt n h i e 0 0 = d from r1, direct]; dsimp only
  generalize readFlags ⟨false, false, 0, none⟩ l = y at *; obtain ⟨f, l1⟩ := y; dsimp only at r2 r3 r4 r5 r6 r7 ⊢
  obtain ⟨g1, g2⟩ := digEnd_eq n r4 (by omega)
  have dig : ∀ l : Bytes, ∀ c ∈ l.takeWhile isDigit, isDigit c = true := fun l c hc => List.all_eq_true.1 List.all_takeWhile c hc
  have wx := expo_eq (l1.takeWhile isDigit) n d.to 0 0 g1 (by have := (List.takeWhile_prefix isDigit (l := l1)).length_le; omega) (dig _) (by decide)
  have dl := dropWhile_le isDigit l1
  generalize digEnd n h d.to e = q at *
  generalize l1.dropWhile isDigit = l2 at *
  by_cases p46 : l2.head? = some 46
  · obtain ⟨l3, rfl⟩ : ∃ l3, l2 = 46 :: l3 := by cases l2 with | nil => simp at p46 | cons a b => simp at p46; exact ⟨b, by rw [p46]⟩
    obtain ⟨h1, h2, h3, h4⟩ := g2.cons
    have g2' : Str h (q + 1) e l3 := by assumption
    rw [if_neg (by rw [h2]; simp [h1])]; dsimp only
    obtain ⟨k1, k2⟩ := digEnd_eq n g2' (by simp only [List.length_cons] at dl; omega)
    have px := expo_eq (l3.takeWhile isDigit) n (q + 1) 0 0 k1 (by have := (List.takeWhile_prefix isDigit (l := l3)).length_le; simp only [List.length_cons] at dl; omega) (dig _) (by decide)
    refine ⟨⟨r2, r3, wx, ?_⟩, k2, by have := dropWhile_le isDigit l3; show (l3.dropWhile isDigit).length ≤ _; simp only [List.length_cons] at dl; omega⟩
    rw [add_nat _ _ (by rw [px]; simp only [UInt64.reduceToNat]; omega), px]; rfl
  · have no : (!(decide (q < e) && bget h q == 46)) = true := by
      cases l2 with
      | nil => simp [g2.nil.2]
      | cons a b =>
        have h2 := g2.cons.2.1
        have : (a.toUInt64 == 46) = (a == 46) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact u64_eq _ 46
        rw [h2, this]; simp at p46; simp [p46]
    rw [if_pos no]
    rw [pointed_not _ _ p46]
    exact ⟨⟨r2, r3, wx, by dsimp only; rw [r7]; rfl⟩, g2, by dsimp only; omega⟩
/-! ### One piece -/
/-- r wrote the text w to t, up to r.a, and changed nothing below t; or there is no room -/
def Puts (s : Mem) (t : UInt64) (r : Ans) (m : Except Reason Bytes) : Prop := r.e = 21 ∨ match m with
  | .error q => Why r q
  | .ok w => r.e = 0 ∧ r.s = Mem.mk s.v r.s.h s.o ∧ Keep s.h r.s.h t.toNat 2000000 ∧ Str r.s.h t r.a w ∧ r.a.toNat ≤ (s.at 1).toNat
theorem Puts.after {s t} {h' : Buf} {r m} (p : Puts (Mem.mk s.v h' s.o) t r m) (k : Keep s.h h' t.toNat 2000000) : Puts s t r m := by
  rcases p with p | p
  · exact .inl p
  · refine .inr ?_
    cases m with
    | error q => exact p
    | ok w => obtain ⟨p1, p2, p3, p4⟩ := p; exact ⟨p1, p2, (k.trans p3).wide _ _ (by omega) (by omega), p4⟩
theorem emit_eq {h : Buf} {p q t : UInt64} {w : Bytes} (hh : h.length < 2 ^ 32) (s : Str h p q w) (b z d : UInt64) (g : Bool) (top : Nat) (ht : top < h.length)
    (room : t.toNat + b.toNat + 1 + z.toNat + w.length + d.toNat ≤ top) (away : q.toNat ≤ t.toNat ∨ t.toNat + b.toNat + 1 + z.toNat + w.length ≤ p.toNat) :
    Str (emit b (if g then 1 else 0) z p q d t h).h t (emit b (if g then 1 else 0) z p q d t h).t (List.replicate b.toNat 32 ++ (if g then [45] else []) ++ List.replicate z.toNat 48 ++ w ++ List.replicate d.toNat 32) ∧
    Keep h (emit b (if g then 1 else 0) z p q d t h).h t.toNat (top + 1) ∧ (emit b (if g then 1 else 0) z p q d t h).t.toNat ≤ top := by
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have s1 := s.1
  rw [emit, hn]; dsimp only
  have qp : (q - p).toNat = w.length := by rw [sub_nat _ _ (by omega)]; omega
  have tb : (t + b).toNat = t.toNat + b.toNat := add_nat _ _ (by omega)
  have g1 : (if g then (1 : UInt64) else 0).toNat = if g then 1 else 0 := by cases g <;> rfl
  have g2 : (if g then 1 else 0) ≤ 1 := by cases g <;> decide
  have u0 : (t + b + (if g then 1 else 0)).toNat = t.toNat + b.toNat + if g then 1 else 0 := by rw [add_nat _ _ (by rw [g1]; omega), g1, tb]
  obtain ⟨a1, k1⟩ := fillAt_eq 32 n b t h (by omega) hh (by omega) (t + b) tb
  rw [show (32 : UInt8).toUInt64 = 32 from rfl] at a1 k1
  generalize fillAt n b 32 t h = h1 at *
  have k2 := bset_keep h1 (t + b) 45
  have c2 := bset_get h1 (t + b) 45 (by rw [k1.1]; omega)
  have a2 : Str (bset h1 (t + b) 45) t (t + b + (if g then 1 else 0)) (List.replicate b.toNat 32 ++ (if g then [45] else [])) := by
    refine (k2.str a1 (.inl (Nat.le_refl _))).join ?_
    cases g with
    | true => exact Str.one 45 (by rw [k2.1, k1.1]; omega) (by rw [k2.1, k1.1]; exact hh) c2
    | false =>
      have : t + b + (if false = true then 1 else 0) = t + b := by simp
      rw [this]; exact Str.empty (by rw [k2.1, k1.1]; omega)
  generalize bset h1 (t + b) 45 = h2 at *
  generalize t + b + (if g then 1 else 0) = u at *
  have l2 : h2.length = h.length := k2.1.trans k1.1
  have uz : (u + z).toNat = u.toNat + z.toNat := add_nat _ _ (by omega)
  obtain ⟨a3, k3⟩ := fillAt_eq 48 n z u h2 (by omega) (by omega) (by omega) (u + z) uz
  rw [show (48 : UInt8).toUInt64 = 48 from rfl] at a3 k3
  generalize fillAt n z 48 u h2 = h3 at *
  have l3 : h3.length = h.length := k3.1.trans l2
  have x0 : (u + z + (q - p)).toNat = (u + z).toNat + w.length := by rw [add_nat _ _ (by omega), qp]
  have s3 : Str h3 p q w := by
    refine k3.str (k2.str (k1.str s ?_) ?_) ?_ <;> (split at u0 <;> omega)
  obtain ⟨a4, k4⟩ := again_eq w n p q (u + z) h3 s3 (by omega) (by omega) (by omega) (by omega) (u + z + (q - p)) x0
  generalize again n p q (u + z) h3 = h4 at *
  have l4 : h4.length = h.length := k4.1.trans l3
  generalize u + z + (q - p) = x at *
  have xd : (x + d).toNat = x.toNat + d.toNat := add_nat _ _ (by omega)
  obtain ⟨a5, k5⟩ := fillAt_eq 32 n d x h4 (by omega) (by omega) (by omega) (x + d) xd
  rw [show (32 : UInt8).toUInt64 = 32 from rfl] at a5 k5
  generalize fillAt n d 32 x h4 = h5 at *
  refine ⟨((((k5.str (k4.str (k3.str a2 (.inl (Nat.le_refl _))) (.inl (by omega))) (.inl (by omega))).join (k5.str (k4.str a3 (.inl (Nat.le_refl _))) (.inl (by omega)))).join (k5.str a4 (.inl (Nat.le_refl _)))).join a5), ?_, by omega⟩
  exact ((((k1.trans k2).trans k3).trans k4).trans k5).wide _ _ (by omega) (by omega)
/-- the memory of a running program, as far as it matters here -/
structure Roomy (s : Mem) (t : UInt64) : Prop where
  size : s.h.length = 2000000
  top : (s.at 1).toNat ≤ 2000000
  t : t.toNat ≤ (s.at 1).toNat
theorem fieldR_eq {s t} (F : Roomy s t) {p q w0 z : UInt64} {w : Bytes} (st : Str s.h p q w) (f : Spec') (g : Bool) (hw : w0.toNat = f.width) (hz : z.toNat < 2 ^ 40) (w16 : f.width < 2 ^ 40)
    (away : q.toNat ≤ t.toNat ∨ t.toNat + max f.width ((if g then 1 else 0) + z.toNat + w.length) + 1 ≤ p.toNat) :
    Puts s t (fieldR s (if f.left then 1 else 0) w0 (if g then 1 else 0) z p q t) (.ok (f.put ((if g then [45] else []) ++ List.replicate z.toNat 48 ++ w))) := by
  have s1 := st.1; have s2 := st.2.1; have fs := F.size; have ft := F.top; have f3 := F.t
  rw [fieldR]; dsimp only
  have qp : (q - p).toNat = w.length := by rw [sub_nat _ _ (by omega)]; omega
  have g1 : (if g then (1 : UInt64) else 0).toNat = if g then 1 else 0 := by cases g <;> rfl
  have g2 : (if g then 1 else 0) ≤ 1 := by cases g <;> decide
  have x0 : ((if g then 1 else 0) + z + (q - p)).toNat = (if g then 1 else 0) + z.toNat + w.length := by
    rw [add_nat _ _ (by rw [add_nat _ _ (by rw [g1]; omega), g1, qp]; omega), add_nat _ _ (by rw [g1]; omega), g1, qp]
  generalize hx : (if g then 1 else 0) + z + (q - p) = x at *
  have b0 : (if x < w0 then w0 - x else 0).toNat = f.width - x.toNat := by
    split
    · rename_i c; rw [lt64] at c; rw [sub_nat _ _ (by omega), hw]
    · rename_i c; rw [lt64] at c; show 0 = _; omega
  generalize (if x < w0 then w0 - x else 0) = b at *
  have room : (x + b + 1 < bget s.v 1 - t) ↔ x.toNat + b.toNat + 1 < (s.at 1).toNat - t.toNat := by
    rw [lt64, bget_at' s 1 1 rfl, sub_nat _ _ f3, add_nat _ _ (by rw [add_nat _ _ (by omega)]; simp only [UInt64.reduceToNat]; omega), add_nat _ _ (by omega)]; rfl
  by_cases r : x + b + 1 < bget s.v 1 - t
  rotate_left
  · rw [if_pos (by simpa using r)]; exact .inl rfl
  rw [if_neg (by simpa using r)]
  rw [room] at r
  have zero : (0 : UInt64).toNat = 0 := rfl
  have len : ((if g then [45] else []) ++ List.replicate z.toNat 48 ++ w : Bytes).length = x.toNat := by
    rw [x0]; simp only [List.length_append, List.length_replicate]; cases g <;> rfl
  rw [Spec'.put, len]
  cases hl : f.left with
  | true =>
    obtain ⟨e1, e2, e3⟩ := emit_eq (t := t) (by omega) st 0 z b g ((s.at 1).toNat - 1) (by omega) (by rw [zero]; omega) (by rw [zero]; omega)
    simp only [if_true, beq_self_eq_true]
    refine .inr ⟨rfl, rfl, e2.wide _ _ (Nat.le_refl _) (by omega), ?_, by dsimp only [ok3]; omega⟩
    rw [b0, zero] at e1; dsimp only [ok3]; simpa using e1
  | false =>
    obtain ⟨e1, e2, e3⟩ := emit_eq (t := t) (by omega) st b z 0 g ((s.at 1).toNat - 1) (by omega) (by rw [zero]; omega) (by omega)
    simp only [Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl]
    refine .inr ⟨rfl, rfl, e2.wide _ _ (Nat.le_refl _) (by omega), ?_, by dsimp only [ok3]; omega⟩
    rw [b0, zero] at e1; rw [pad, len]; dsimp only [ok3]; simpa using e1
/-! ### One value -/
def cutTo (p : Option Nat) (y : Bytes) : Bytes := match p with | some k => y.take k | none => y
/-- the value x behind the letter c -/
def onePiece (f : Spec') (c : UInt8) (x : Val) : Except Reason Bytes :=
  if c = 100 ∨ c = 105 then return f.number (← x.toNum true) else
  if c = 115 then return f.put (match f.prec with | some k => x.text.take k | none => x.text) else
  if c = 99 then (if x.isNum then do let k ← x.toNum true; return f.put [(k % 256).natAbs.toUInt8] else return f.put [x.text.headD 0]) else throw .format
theorem asNum_same (s : Mem) (c k a b : UInt64) : (asNum s c k a b).s = s := by
  rw [asNum]; split; rfl; split; rfl; dsimp only; split; rfl; split <;> rfl
/-- the number of a value: no room is needed -/
theorem cutNum {c s st k a b x} (S : State c s st) (V : IsV s k a b x) :
    (match x.toNum true with | .ok n => (asNum s 1 k a b).e = 0 ∧ IsNum (asNum s 1 k a b).a n | .error q => (asNum s 1 k a b).e ≠ 0 ∧ Why (asNum s 1 k a b) q) := by
  have zero20 : (0 : UInt64) ≠ 20 ∧ (0 : UInt64) ≠ 21 := by decide
  have no : (asNum s 1 k a b).e ≠ 20 ∧ (asNum s 1 k a b).e ≠ 21 := by
    rw [asNum]; split; exact ⟨zero20.1, zero20.2⟩; split; exact ⟨zero20.1, zero20.2⟩; dsimp only; split; exact ⟨zero20.1, zero20.2⟩
    split
    · rename_i q
      have : (readNum s.h a b).why = 2 := by simpa using q
      show (readNum s.h a b).why + 1 ≠ 20 ∧ (readNum s.h a b).why + 1 ≠ 21
      rw [this]; decide
    · exact ⟨zero20.1, zero20.2⟩
  have q := asNum_eq S true V
  rcases q with q | q | q
  · exact absurd q no.1
  · exact absurd q no.2
  · cases h : x.toNum true with
    | ok n => rw [h] at q; exact ⟨q.1, q.2.2.2.2⟩
    | error r =>
      rw [h] at q; refine ⟨?_, q⟩
      have q : Why (asNum s 1 k a b) r := q
      cases r <;> first | exact absurd q (by intro h; exact h) | (intro z; rw [Why, z] at q; first | exact absurd q (by decide) | exact absurd q.1 (by decide))
theorem number_put (f : Spec') (n : Int) (d : Bytes) (z : Nat) (hd : d = if n = 0 ∧ f.prec = some 0 then [] else digits n.natAbs)
    (hz : z = if f.zero = true ∧ f.left = false ∧ f.prec = none then f.width - ((if n < 0 then 1 else 0) + d.length) else match f.prec with | none => 0 | some k => k - d.length) :
    f.number n = f.put ((if decide (n < 0) then [45] else []) ++ List.replicate z 48 ++ d) := by
  have sl : (if n < 0 then [45] else [] : Bytes).length = if n < 0 then 1 else 0 := by split <;> rfl
  have se : (if decide (n < 0) = true then [45] else [] : Bytes) = if n < 0 then [45] else [] := by by_cases q : n < 0 <;> simp [q]
  rw [Spec'.number, se]
  generalize (if n < 0 then [45] else [] : Bytes) = sg at *
  by_cases a : f.zero = true ∧ f.left = false ∧ f.prec = none
  · obtain ⟨a1, a2, a3⟩ := a
    rw [if_pos ⟨a1, a2, a3⟩] at hz
    rw [a3] at hd ⊢
    have hd : d = digits n.natAbs := by simpa using hd
    rw [show (f.zero && !f.left && (none : Option Nat).isNone) = true by simp [a1, a2]]
    simp only [if_true, reduceCtorEq, and_false, if_false, Option.getD_none]
    rw [Spec'.put, a2]; simp only [Bool.false_eq_true, if_false]
    rw [pad, pad, pad, ← hd]
    simp only [Nat.zero_sub, List.replicate_zero, List.nil_append]
    have l1 : (sg ++ List.replicate z 48 ++ d).length = sg.length + z + d.length := by simp [Nat.add_assoc]
    rw [l1, sl, show f.width - ((if n < 0 then 1 else 0) + z + d.length) = 0 by omega, show f.width - (if n < 0 then 1 else 0) - d.length = z by omega]
    simp
  · rw [if_neg a] at hz
    rw [if_neg (by intro h; apply a; simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h; exact ⟨h.1.1, h.1.2, h.2⟩)]
    congr 1; rw [List.append_assoc]; congr 1
    rw [hd] at hz ⊢
    by_cases b : n = 0 ∧ f.prec = some 0
    · rw [if_pos b] at hz ⊢; rw [if_pos b]; rw [b.2] at hz; simp at hz; simp [hz]
    · rw [if_neg b] at hz ⊢; rw [if_neg b, pad]
      cases hp : f.prec with
      | none => rw [hp] at hz; simp at hz; simp [hz]
      | some k => rw [hp] at hz; simp [hz]
/-- the memory of a state, for a text at t behind everything that is kept -/
theorem State.roomy {c s st t} (S : State c s st) (h : t.toNat ≤ (s.at 1).toNat) : Roomy s t := ⟨S.laid.hsize, S.laid.top, h⟩
section
variable {c : Ctx} {s : Mem} {st : Awk} (S : State c s st) {k a b t : UInt64} {x : Val} (V : IsV s k a b x) {l z w p : UInt64} {f : Spec'} (D : DirIs l z w p f)
  (w16 : f.width ≤ 65536) (p16 : f.prec.getD 0 ≤ 65536) (t0 : s.p ≤ t.toNat) (t1 : t.toNat + f.width + p.toNat + 100 < (s.at 1).toNat)
include S V D w16 p16 t0 t1
omit V t0 in
theorem spaceFor : w.toNat = f.width ∧ p.toNat ≤ f.prec.getD 0 + 1 ∧ (t + w + p + 20).toNat = t.toNat + f.width + p.toNat + 20 := by
  have tp := S.laid.top
  have w1 : w.toNat = f.width := by rw [D.w]; omega
  have p1 : p.toNat ≤ f.prec.getD 0 + 1 := by rw [D.p]; cases f.prec with | none => simp | some k => simp only [Option.getD_some]; omega
  refine ⟨w1, p1, ?_⟩
  rw [add_nat _ _ (by rw [add_nat _ _ (by rw [add_nat _ _ (by omega)]; omega), add_nat _ _ (by omega)]; simp only [UInt64.reduceToNat]; omega), add_nat _ _ (by rw [add_nat _ _ (by omega)]; omega), add_nat _ _ (by omega), w1, show (20 : UInt64).toNat = 20 from rfl]
theorem wholeF_eq : Puts s t (wholeF s l z w p t (t + w + p + 20) k a b) (do return f.number (← x.toNum true)) := by
  obtain ⟨w1, p1, u0⟩ := spaceFor S D w16 p16 t1
  have tp := S.laid.top; have hs := S.laid.hsize
  generalize t + w + p + 20 = u at *
  have N := cutNum S V
  rw [wholeF]; dsimp only
  have sm := asNum_same s 1 k a b
  cases hx : x.toNum true with
  | error q => rw [hx] at N; rw [if_pos (by simpa using N.1)]; exact .inr N.2
  | ok n =>
    rw [hx] at N; obtain ⟨N1, N2⟩ := N
    rw [if_neg (by rw [N1]; decide), sm]
    generalize (asNum s 1 k a b).a = m at *
    have sz := size_eq N2
    obtain ⟨d1, d2⟩ := digitsAt_eq 19 (size53 m) u s.h (Nat.lt_trans (UInt64.toNat_lt _) (by decide)) (by omega) (by omega)
    simp only [Nat.reduceAdd] at d1 d2
    rw [sz] at d1
    have small : (digits n.natAbs).length ≤ 17 := digits_upto 16 _ (Nat.lt_of_le_of_lt N2.1 (by decide))
    generalize digitsAt 20 (size53 m) u s.h = y at *
    have m0 : (m == 0) = decide (n = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; obtain ⟨h1, h2⟩ := N2; rw [h2]; simp only [UInt64.reduceToNat]; omega
    have pc : (p == 1) = decide (f.prec = some 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, D.p]; cases f.prec with | none => simp | some k => simp <;> omega
    have pz : (p == 0) = decide (f.prec = none) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, D.p]; cases f.prec with | none => simp | some k => simp
    have dl := d1.le; have d11 := d1.1; have d12 := d1.2.1
    obtain ⟨d, hd, D1, dl⟩ : ∃ d, d = (if n = 0 ∧ f.prec = some 0 then [] else digits n.natAbs) ∧ Str y.h u (if (m == 0 && p == 1) = true then u else y.t) d ∧ d.length ≤ 17 := by
      refine ⟨_, rfl, ?_⟩
      rw [m0, pc]
      by_cases q : n = 0 ∧ f.prec = some 0
      · rw [if_pos q, if_pos (by simpa using q)]; exact ⟨Str.empty (by omega), by simp⟩
      · rw [if_neg q, if_neg (by simpa using q)]; exact ⟨d1, small⟩
    generalize (if (m == 0 && p == 1) = true then u else y.t) = e at *
    have e1 := D1.1
    have eu : (e - u).toNat = d.length := by rw [sub_nat _ _ (by omega)]; omega
    rw [isNeg_eq N2]
    have g1 : (if n < 0 then (1 : UInt64) else 0).toNat = if n < 0 then 1 else 0 := by split <;> rfl
    have g2 : (if n < 0 then 1 else 0) ≤ 1 := by split <;> decide
    have g3 : (if decide (n < 0) then (1 : UInt64) else 0) = if n < 0 then 1 else 0 := by simp
    generalize (if n < 0 then (1 : UInt64) else 0) = G at *
    have ge : (G + (e - u)).toNat = (if n < 0 then 1 else 0) + d.length := by rw [add_nat _ _ (by rw [g1]; omega), g1, eu]
    obtain ⟨z', hz', Z⟩ : ∃ z' : UInt64, z' = (if (z == 1 && l == 0 && p == 0) = true then (if G + (e - u) < w then w - (G + (e - u)) else 0) else if (p == 0) = true then 0 else if e - u < p - 1 then p - 1 - (e - u) else 0) ∧
        z'.toNat = if f.zero = true ∧ f.left = false ∧ f.prec = none then f.width - ((if n < 0 then 1 else 0) + d.length) else match f.prec with | none => 0 | some k => k - d.length := by
      refine ⟨_, rfl, ?_⟩
      have c1 : (z == 1 && l == 0 && p == 0) = decide (f.zero = true ∧ f.left = false ∧ f.prec = none) := by
        rw [pz, D.z, D.l]; cases f.zero <;> cases f.left <;> cases f.prec <;> rfl
      rw [c1]
      by_cases q : f.zero = true ∧ f.left = false ∧ f.prec = none
      · rw [if_pos (by simpa using q), if_pos q]
        split
        · rename_i q'; rw [lt64, ge] at q'; rw [sub_nat _ _ (by omega), ge, w1]
        · rename_i q'; rw [lt64, ge, w1] at q'; show 0 = _; omega
      · rw [if_neg (by simpa using q), if_neg q, pz]
        have dp := D.p
        cases hp : f.prec with
        | none => simp
        | some k =>
          rw [hp] at dp p16; simp only [Option.getD_some] at p16; dsimp only at dp ⊢
          have pm : (p - 1).toNat = k := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
          rw [if_neg (by simp)]
          split
          · rename_i q'; rw [lt64, pm, eu] at q'; rw [sub_nat _ _ (by omega), pm, eu]
          · rename_i q'; rw [lt64, pm, eu] at q'; show 0 = _; omega
    rw [← hz']
    have zl : z'.toNat + d.length ≤ max f.width (max (f.prec.getD 0) 17) := by
      rw [Z]; split; omega
      cases hp : f.prec with
      | none => dsimp only; omega
      | some k => simp only [Option.getD_some]; omega
    have pd := D.p
    have R := fieldR_eq (s := Mem.mk s.v y.h s.o) (t := t) ⟨by rw [← hs]; exact d2.1, tp, by show t.toNat ≤ (s.at 1).toNat; omega⟩ (w0 := w) (z := z') D1 f (decide (n < 0)) w1 (by omega) (by omega)
      (.inr (by have : (if decide (n < 0) = true then 1 else 0) ≤ 1 := by split <;> decide
                have : f.prec.getD 0 ≤ p.toNat := by rw [pd]; revert p16; cases f.prec with | none => simp | some k => simp only [Option.getD_some]; omega
                omega))
    rw [← number_put f n d z'.toNat hd Z] at R
    rw [g3] at R; rw [D.l]
    exact R.after (d2.wide _ _ (by omega) (by omega))
theorem textF_eq : Puts s t (textF s l w p t (t + w + p + 20) k a b) (.ok (f.put (cutTo f.prec x.text))) := by
  obtain ⟨w1, p1, u0⟩ := spaceFor S D w16 p16 t1
  have L := S.laid; have tp := L.top; have hs := L.hsize
  generalize t + w + p + 20 = u at *
  have zero : (0 : UInt64).toNat = 0 := rfl
  -- the text a .. b - 1, cut at the point
  have cut : ∀ (h : Buf) (a b : UInt64) (y : Bytes), h.length = 2000000 → Str h a b y → Str h a (if (p != 0 && p - 1 < b - a) = true then a + (p - 1) else b) (cutTo f.prec y) := by
    intro h a b y hh s1
    have s2 := s1.1; have s3 := s1.2.1
    have pz : (p != 0) = decide (f.prec ≠ none) := by
      rw [bne, show (p == 0) = decide (f.prec = none) by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, D.p]; cases f.prec with | none => simp | some k => simp]; simp
    have ab : (b - a).toNat = y.length := by rw [sub_nat _ _ (by omega)]; omega
    have dp := D.p
    rw [pz]
    cases hp : f.prec with
    | none => rw [if_neg (by simp)]; exact s1
    | some k =>
      rw [hp] at dp p16; simp only [Option.getD_some] at p16; dsimp only [cutTo] at dp ⊢
      have pm : (p - 1).toNat = k := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
      by_cases q : p - 1 < b - a
      · rw [if_pos (by simpa using q)]; rw [lt64, pm, ab] at q
        have e := add_nat a (p - 1) (by omega)
        rw [pm] at e
        refine ⟨by rw [e, List.length_take]; omega, by omega, fun j hj => ?_⟩
        rw [List.length_take] at hj
        rw [s1.2.2 j (by omega), List.getElem_take]
      · rw [if_neg (by simpa using q)]; rw [lt64, pm, ab] at q
        rw [List.take_of_length_le (by omega)]; exact s1
  have le : ∀ (n : Bytes), (cutTo f.prec n).length ≤ n.length := by intro n; cases f.prec with | none => exact Nat.le_refl _ | some k => simp only [cutTo, List.length_take]; omega
  have low : ∀ (a b : UInt64) (y : Bytes), Str s.h a b y → b.toNat ≤ s.p → (if (p != 0 && p - 1 < b - a) = true then a + (p - 1) else b).toNat ≤ b.toNat := by
    intro a b y s1 bp
    have := (cut s.h a b y hs s1).1; have := le y; have := s1.1; omega
  have direct : ∀ (a b : UInt64) (y : Bytes), Str s.h a b y → b.toNat ≤ s.p → Puts s t (fieldR s l w 0 0 a (if (p != 0 && p - 1 < b - a) = true then a + (p - 1) else b) t) (.ok (f.put (cutTo f.prec y))) := by
    intro a b y s1 bp
    have := low a b y s1 bp
    have R := fieldR_eq (S.roomy (t := t) (by omega)) (w0 := w) (z := 0) (cut s.h a b y hs s1) f false w1 (by decide) (by omega) (.inl (by omega))
    rw [D.l]; simpa using R
  rw [textF]
  cases x with
  | none =>
    rw [show k = 1 from V, if_neg (by decide), if_pos (by decide)]
    have R := fieldR_eq (S.roomy (t := t) (by omega)) (w0 := w) (z := 0) (Str.empty (h := s.h) (i := 0) (by rw [zero]; omega)) f false w1 (by decide) (by omega) (.inl (by rw [zero]; omega))
    have : cutTo f.prec Val.none.text = [] := by cases f.prec <;> simp [cutTo, Val.text]
    rw [D.l, this]; simpa using R
  | num n =>
    obtain ⟨rfl, V⟩ := V
    rw [if_pos (by decide)]; dsimp only
    obtain ⟨y1, y2, y3⟩ := numText_eq V u s.h (by omega) (by omega)
    generalize numText a u s.h = y at *
    have c1 := cut y.h u y.t _ (y2.1.trans hs) y1
    have c2 := le (intText n)
    have y4 := y1.1
    have R := fieldR_eq (s := Mem.mk s.v y.h s.o) (t := t) ⟨y2.1.trans hs, tp, by show t.toNat ≤ (s.at 1).toNat; omega⟩ (w0 := w) (z := 0) c1 f false w1 (by decide) (by omega)
      (.inr (by simp only [Bool.false_eq_true, if_false, zero]; omega))
    rw [D.l]
    have R := R.after (s := s) (y2.wide _ _ (by omega) (by omega))
    show Puts _ _ _ (.ok (f.put (cutTo f.prec (intText n))))
    simpa using R
  | str y => obtain ⟨rfl, V1, V2⟩ := V; rw [if_neg (by decide), if_neg (by decide)]; exact direct a b y V1 (V2.below L)
  | field y => obtain ⟨rfl, V1, V2⟩ := V; rw [if_neg (by decide), if_neg (by decide)]; exact direct a b y V1 (V2.below L)
theorem byteF_eq : Puts s t (byteF s l w t (t + w + p + 20) k a b) (if x.isNum then do let k ← x.toNum true; return f.put [(k % 256).natAbs.toUInt8] else return f.put [x.text.headD 0]) := by
  obtain ⟨w1, p1, u0⟩ := spaceFor S D w16 p16 t1
  have L := S.laid; have tp := L.top; have hs := L.hsize
  generalize t + w + p + 20 = u at *
  have u1 : (u + 1).toNat = u.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have zero : (0 : UInt64).toNat = 0 := rfl
  have one : ∀ (m : UInt64) (c : UInt8), m = c.toUInt64 → Puts s t (fieldR (Mem.mk s.v (bset s.h u m) s.o) l w 0 0 u (u + 1) t) (.ok (f.put [c])) := by
    intro m c e; subst e
    have R := fieldR_eq (s := Mem.mk s.v (bset s.h u c.toUInt64) s.o) (t := t) ⟨by show (bset _ _ _).length = _; rw [bset_len, hs], tp, by show t.toNat ≤ (s.at 1).toNat; omega⟩ (w0 := w) (z := 0)
      (Str.one (h := bset s.h u c.toUInt64) (i := u) c (by rw [bset_len]; omega) (by rw [bset_len]; omega) (bset_get _ _ _ (by omega))) f false w1 (by decide) (by omega)
      (.inr (by simp only [Bool.false_eq_true, if_false, zero, List.length_singleton]; omega))
    have R := R.after (s := s) ((bset_keep s.h u c.toUInt64).wide _ _ (by omega) (by omega))
    rw [D.l]; simpa using R
  rw [byteF, isNumber_eq L V]
  by_cases q : x.isNum = true
  · rw [if_pos q, if_pos (by decide), if_pos q]; dsimp only
    have N := cutNum S V
    rw [asNum_same s 1 k a b]
    cases hx : x.toNum true with
    | error q => rw [hx] at N; rw [if_pos (by simpa using N.1)]; exact .inr N.2
    | ok n =>
      rw [hx] at N; obtain ⟨N1, N2⟩ := N
      rw [if_neg (by rw [N1]; decide)]
      refine one _ _ (UInt64.toNat_inj.1 ?_)
      have h2 := N2.2
      rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h2]
      show _ = ((n % 256).natAbs.toUInt8).toNat
      rw [show ((n % 256).natAbs.toUInt8).toNat = (n % 256).natAbs % 256 from rfl]; omega
  · have q : x.isNum = false := by simpa using q
    rw [q]; simp only [Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl]
    refine one _ _ ?_
    have go : ∀ y, Str s.h a b y → (if (a == b) = true then 0 else bget s.h a) = (y.headD 0).toUInt64 := by
      intro y s1
      cases y with
      | nil => rw [if_pos (by simpa using s1.nil.1)]; rfl
      | cons c y =>
        have h1 := s1.cons
        rw [if_neg (by have := h1.1; rw [lt64] at this; simp only [beq_iff_eq]; intro e; rw [e] at this; omega), h1.2.1]; rfl
    cases x with
    | none => cases q
    | num n => cases q
    | str y => exact go y V.2.1
    | field y => exact go y V.2.1
end
/-- one % with its value -/
theorem convR_eq {c : Ctx} {s : Mem} {st : Awk} (S : State c s st) {k a b t : UInt64} {x : Val} (V : IsV s k a b x) {l z w p : UInt64} {f : Spec'} (D : DirIs l z w p f)
    (w16 : f.width ≤ 65536) (p16 : f.prec.getD 0 ≤ 65536) (t0 : s.p ≤ t.toNat) (t2 : t.toNat ≤ (s.at 1).toNat) (c' : UInt8) : Puts s t (convR s c'.toUInt64 l z w p t k a b) (onePiece f c' x) := by
  have tp := S.laid.top
  have w1 : w.toNat = f.width := by rw [D.w]; omega
  have p1 : p.toNat ≤ f.prec.getD 0 + 1 := by rw [D.p]; cases f.prec with | none => simp | some k => simp only [Option.getD_some]; omega
  have e : ∀ d : UInt8, (c'.toUInt64 == d.toUInt64) = decide (c' = d) := by intro d; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq _ _
  have rm : w + p + 100 < bget s.v 1 - t ↔ w.toNat + p.toNat + 100 < (s.at 1).toNat - t.toNat := by
    rw [lt64, bget_at' s 1 1 rfl, sub_nat _ _ (by omega), add_nat _ _ (by rw [add_nat _ _ (by omega)]; simp only [UInt64.reduceToNat]; omega), add_nat _ _ (by omega)]; rfl
  rw [convR]
  by_cases r : w + p + 100 < bget s.v 1 - t
  rotate_left
  · rw [if_pos (by simpa using r)]; exact .inl rfl
  rw [if_neg (by simpa using r)]; dsimp only
  have t1 : t.toNat + f.width + p.toNat + 100 < (s.at 1).toNat := by have := rm.1 r; omega
  rw [show (100 : UInt64) = (100 : UInt8).toUInt64 from rfl, show (105 : UInt64) = (105 : UInt8).toUInt64 from rfl, show (115 : UInt64) = (115 : UInt8).toUInt64 from rfl, show (99 : UInt64) = (99 : UInt8).toUInt64 from rfl, e, e, e, e, onePiece]
  by_cases q1 : c' = 100 ∨ c' = 105
  · rw [if_pos (by simpa using q1), if_pos q1]; exact wholeF_eq S V D w16 p16 t0 t1
  rw [if_neg (by simpa using q1), if_neg q1]
  by_cases q2 : c' = 115
  · rw [if_pos (by simpa using q2), if_pos q2]
    have T := textF_eq S V D w16 p16 t0 t1
    cases hp : f.prec <;> rw [hp] at T <;> exact T
  rw [if_neg (by simpa using q2), if_neg q2]
  by_cases q3 : c' = 99
  · rw [if_pos (by simpa using q3), if_pos q3]; exact byteF_eq S V D w16 p16 t0 t1
  rw [if_neg (by simpa using q3), if_neg q3]; exact .inr rfl
/-! ### The whole format -/
theorem Puts.before {s : Mem} {t : UInt64} {r1 r : Ans} {w1 : Bytes} {m : Except Reason Bytes} (e : r1.s = Mem.mk s.v r1.s.h s.o) (k : Keep s.h r1.s.h t.toNat 2000000) (s1 : Str r1.s.h t r1.a w1)
    (p : Puts r1.s r1.a r m) : Puts s t r (do return w1 ++ (← m)) := by
  rcases p with p | p
  · exact .inl p
  · refine .inr ?_
    cases m with
    | error q => exact p
    | ok w =>
      obtain ⟨p1, p2, p3, p4, p5⟩ := p
      have a1 : r1.s.at 1 = s.at 1 := by rw [e]; rfl
      have tl := s1.le
      exact ⟨p1, by rw [p2, e], (k.trans p3).wide _ _ (by omega) (by omega), (p3.str s1 (.inl (Nat.le_refl _))).join p4, by rw [← a1]; exact p5⟩
theorem formatted_step (n : Nat) (l : Bytes) (vs : List Val) (h : ¬ l.head? = some 37) : formatted (n + 1) (37 :: l) vs =
    if maxWidth < (direct l).1.width ∨ maxWidth < (direct l).1.prec.getD 0 then .error .format else match (direct l).2, vs with
      | c :: l', x :: vs => (do let s ← onePiece (direct l).1 c x; return s ++ (← formatted n l' vs))
      | _, _ => .error .format := by
  rw [formatted.eq_def]; dsimp only
  rw [if_neg (by simp), if_neg h]; rfl
theorem formatted_nil (m : Nat) (xs : List Val) : formatted m [] xs = .ok [] := by cases m <;> rfl
/-- the values in the format l, from t on -/
theorem formAt_eq {c : Ctx} : ∀ (N : Nat) (l : Bytes) (m n : Nat) (s : Mem) (st : Awk) (i e j t : UInt64) (xs : List Val), l.length ≤ N → State c s st → Str s.h i e l → e.toNat ≤ s.p → Wait s xs j →
    s.p ≤ t.toNat → t.toNat ≤ (s.at 1).toNat → l.length < m → l.length < n → Puts s t (formAt n i e j t s) (formatted m l xs) := by
  intro N
  induction N with
  | zero =>
    intro l m n s st i e j t xs hN S s1 e0 W t0 t1 hm hn
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [formAt, if_pos (by simpa using s1.nil.2), formatted_nil]
    exact .inr ⟨rfl, rfl, Keep.refl _ _ _, Str.empty (by have := S.laid.hsize; have := S.laid.top; show t.toNat ≤ s.h.length; omega), t1⟩
  | succ N ih =>
    intro l m n s st i e j t xs hN S s1 e0 W t0 t1 hm hn
    have L := S.laid; have hs := L.hsize; have tp := L.top
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    cases l with
    | nil =>
      rw [formAt, if_pos (by simpa using s1.nil.2), formatted_nil]
      exact .inr ⟨rfl, rfl, Keep.refl _ _ _, Str.empty (by show t.toNat ≤ s.h.length; omega), t1⟩
    | cons c0 l =>
      simp only [List.length_cons] at hN hm hn
      obtain ⟨h1, h2, h3, h4⟩ := s1.cons
      rw [formAt, if_neg (by simpa using h1)]
      have rm : (1 < bget s.v 1 - t) ↔ 1 < (s.at 1).toNat - t.toNat := by rw [lt64, bget_at' s 1 1 rfl, sub_nat _ _ t1]; rfl
      by_cases r : 1 < bget s.v 1 - t
      rotate_left
      · rw [if_pos (by simpa using r)]; exact .inl rfl
      rw [if_neg (by simpa using r)]; rw [rm] at r; dsimp only
      have tt : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
      -- the state after more bytes from t on
      have go : ∀ (h' : Buf) (u : UInt64) (l' : Bytes) (i' j' : UInt64) (xs' : List Val), l'.length ≤ l.length → Keep s.h h' t.toNat 2000000 → Str s.h i' e l' → Wait s xs' j' → t.toNat ≤ u.toNat → u.toNat ≤ (s.at 1).toNat →
          Puts (Mem.mk s.v h' s.o) u (formAt n i' e j' u (Mem.mk s.v h' s.o)) (formatted m l' xs') := by
        intro h' u l' i' j' xs' len k s2 W' u0 u1
        obtain ⟨S', g⟩ := S.cache (v' := s.v) (h' := h') (k.wide _ _ t0 (Nat.le_refl _)) S.same
        exact ih l' m n _ st i' e j' u xs' (by omega) S' (k.str s2 (.inl (by omega))) e0 (W'.grow L g) (by show s.p ≤ _; omega) u1 (by omega) (by omega)
      have byte : ∀ (d : UInt8) (l' : Bytes) (i' : UInt64), l'.length ≤ l.length → Str s.h i' e l' → Puts s t (formAt n i' e j (t + 1) (Mem.mk s.v (bset s.h t d.toUInt64) s.o)) (do return d :: (← formatted m l' xs)) := by
        intro d l' i' len s2
        have k := (bset_keep s.h t d.toUInt64).wide t.toNat 2000000 (Nat.le_refl _) (by omega)
        have o : Str (bset s.h t d.toUInt64) t (t + 1) [d] := Str.one d (by rw [bset_len]; omega) (by rw [bset_len]; omega) (bset_get _ _ _ (by omega))
        exact Puts.before (r1 := ok3 (Mem.mk s.v (bset s.h t d.toUInt64) s.o) 0 (t + 1) 0) (s := s) rfl k o (go _ (t + 1) l' i' j xs len k s2 W (by omega) (by omega))
      rw [h2]
      have e37 : ∀ d : UInt8, (d.toUInt64 == 37) = decide (d = 37) := by intro d; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact u64_eq _ 37
      by_cases q : c0 = 37
      rotate_left
      · rw [if_pos (by rw [bne, e37]; simpa using q), formatted.eq_def]; dsimp only; rw [if_pos q]
        exact byte c0 l (i + 1) (Nat.le_refl _) h3
      subst q
      rw [if_neg (by decide)]
      by_cases q2 : l.head? = some 37
      · obtain ⟨l2, rfl⟩ : ∃ l2, l = 37 :: l2 := by cases l with | nil => simp at q2 | cons a b => simp at q2; exact ⟨b, by rw [q2]⟩
        obtain ⟨g1, g2, g3, g4⟩ := h3.cons
        rw [if_pos (by rw [g2]; simp [g1]), formatted.eq_def]; dsimp only; rw [if_neg (by simp), if_pos (show (37 :: l2 : Bytes).head? = some 37 from rfl)]
        have two : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
        rw [two]; exact byte 37 l2 (i + 1 + 1) (by simp) g3
      rw [if_neg (by
        cases l with
        | nil => simp [h3.nil.2]
        | cons a b => rw [h3.cons.2.1, e37]; simp at q2; simp [q2]), formatted_step _ _ _ q2]
      obtain ⟨D, s3, len⟩ := dirAt_eq h3 (by omega)
      generalize dirAt s.h (i + 1) e = d at *
      generalize direct l = y at *; obtain ⟨f, l1⟩ := y; dsimp only at D s3 len ⊢
      have dw := D.w; have dp := D.p
      have w1 : (65536 < d.w) ↔ maxWidth < f.width := by rw [lt64, dw, maxWidth]; simp only [UInt64.reduceToNat]; omega
      have p1 : (65537 < d.p) ↔ maxWidth < f.prec.getD 0 := by
        rw [lt64, dp, maxWidth]; cases f.prec with | none => simp | some k => simp only [UInt64.reduceToNat, Option.getD_some]; omega
      have wrong : Puts s t (bad s 9) (.error .format) := .inr rfl
      by_cases q3 : maxWidth < f.width ∨ maxWidth < f.prec.getD 0
      · rw [if_pos (by rw [← w1, ← p1] at q3; rcases q3 with q3 | q3 <;> simp [q3]), if_pos q3]; exact wrong
      rw [if_neg q3]
      have w2 : ¬ 65536 < d.w := fun h => q3 (.inl (w1.1 h))
      have p2 : ¬ 65537 < d.p := fun h => q3 (.inr (p1.1 h))
      have q4 : f.width ≤ 65536 ∧ f.prec.getD 0 ≤ 65536 := by unfold maxWidth at q3; omega
      cases l1 with
      | nil => rw [if_pos (by simp [s3.nil.2])]; exact wrong
      | cons c1 l1 =>
        obtain ⟨g1, g2, g3, g4⟩ := s3.cons
        simp only [List.length_cons] at len
        cases xs with
        | nil => rw [if_pos (by simp [show j = 0 from W])]; exact wrong
        | cons x xs =>
          obtain ⟨W0, W1, W2, W3⟩ := W
          have j0 : ¬ j = 0 := fun e => by rw [e] at W0; exact absurd W0 (Nat.not_lt_zero _)
          rw [if_neg (by simp [w2, p2, g1, j0]), g2]
          have C := convR_eq S W2 D q4.1 q4.2 t0 t1 c1
          generalize convR s c1.toUInt64 d.l d.z d.w d.p t (bget s.h j) (bget s.h (j + 1)) (bget s.h (j + 2)) = r1 at *
          rcases C with C | C
          · rw [if_pos (by rw [C]; decide)]; exact .inl C
          · cases ho : onePiece f c1 x with
            | error z =>
              rw [ho] at C; have C : Why r1 z := C
              have ne : r1.e ≠ 0 := by
                intro z0; cases z <;> rw [Why, z0] at C <;> first | exact absurd C (by decide) | exact absurd C.1 (by decide)
              rw [if_pos (by simpa using ne)]; dsimp only; rw [ho]; exact .inr C
            | ok o =>
              rw [ho] at C; obtain ⟨c2, c3, c4, c5, c6⟩ := C
              rw [if_neg (by rw [c2]; decide)]
              have pl := L.p_le
              have j3 : (j + 3).toNat = j.toNat + 3 := (add3 (t := j) (by omega)).2.2
              rw [c4.get (j + 3) (.inl (by omega))]
              have G := go r1.s.h r1.a l1 (d.to + 1) (bget s.h (j + 3)) xs (by omega) c4 g3 W3 (by have := c5.le; omega) c6
              rw [← c3] at G; dsimp only; rw [ho]
              exact Puts.before c3 c4 c5 G
/-- a format and its values -/
theorem formR_eq {c s st} (S : State c s st) (x : Val) (xs : List Val) (j : UInt64) (W : Wait s (x :: xs) j) : Sim c (formR s j) (lift (formatted (x.text.length + 1) x.text xs) st) (GivesT s) := by
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  obtain ⟨W0, W1, W2, W3⟩ := W
  have pl := S.laid.p_le
  have j3 : (j + 3).toNat = j.toNat + 3 := (add3 (t := j) (by omega)).2.2
  rw [formR, hn]; dsimp only
  have T := asText_eq S W2
  generalize asText s (bget s.h j) (bget s.h (j + 1)) (bget s.h (j + 2)) = r at *
  refine Sim.step (f := fun p => lift (formatted (p.1.length + 1) p.1 xs) p.2) T fun w st' hw r0 S' G => ?_
  obtain ⟨g, _, s1, l1⟩ := G
  injection hw with hw; injection hw with h1 h2; subst h1; subst h2
  have L := S'.laid; have hs := L.hsize; have le := s1.le; have hf := L.half
  dsimp only
  rw [bget_at' r.s 0 0 rfl, g.keep.get (j + 3) (.inl (by omega))]
  have F := formAt_eq x.text.length x.text (x.text.length + 1) n r.s st r.a r.b (bget s.h (j + 3)) (r.s.at 0) xs (Nat.le_refl _) S' s1 (l1.below L) (W3.grow S.laid g) (Nat.le_refl _) hf.2.1 (by omega) (by omega)
  generalize formAt n r.a r.b (bget s.h (j + 3)) (r.s.at 0) r.s = q at *
  rcases F with F | F
  · rw [if_pos (by rw [F]; decide)]; exact .inr (.inl F)
  · cases ho : formatted (x.text.length + 1) x.text xs with
    | error z =>
      rw [ho] at F; have F : Why q z := F
      have ne : q.e ≠ 0 := by
        intro z0; cases z <;> rw [Why, z0] at F <;> first | exact absurd F (by decide) | exact absurd F.1 (by decide)
      rw [if_pos (by simpa using ne)]; exact .inr (.inr F)
    | ok w =>
      rw [ho] at F; obtain ⟨f1, f2, f3, f4, f5⟩ := F
      rw [if_neg (by rw [f1]; decide)]
      have t0 := f4.le
      have v0 : q.s.v = r.s.v := by rw [f2]
      have o0 : q.s.o = r.s.o := by rw [f2]
      rw [v0, o0]
      have hu : r.s.p ≤ q.a.toNat := by show (r.s.at 0).toNat ≤ _; omega
      obtain ⟨S2, g2⟩ := S'.more (h' := q.s.h) (t := q.a) (f3.wide _ _ (Nat.le_refl _) (Nat.le_refl _)) hu f5
      refine Sim.ok rfl S2 ⟨g.trans g2, rfl, f4, .inr ⟨by rw [g2.lo]; exact hf.1, ?_⟩⟩
      show _ ≤ ((heapTo r.s.v q.s.h r.s.o q.a).at 0).toNat
      rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; have := L.vsize; omega)]; exact Nat.le_refl _
