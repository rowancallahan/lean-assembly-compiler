-- uses: Lit Int Text Print
/-- a piece of the format: a byte, %s, %c, %d, or a mistake -/
inductive Piece where | byte (b : UInt8) | str | chr | num | bad deriving DecidableEq
def octal? (b : UInt8) : Bool := 48 ≤ b && b ≤ 55
/-- what comes after a backslash, and what it means: \a \b \t \n \v \f \r \" \\ -/
def escapes : List (UInt8 × UInt8) := [(97, 7), (98, 8), (116, 9), (110, 10), (118, 11), (102, 12), (114, 13), (34, 34), (92, 92)]
/-- the first piece of the format `b :: l`, and what follows it (37 is `%`, 92 the backslash) -/
def first (b : UInt8) (l : List UInt8) : Piece × List UInt8 :=
  if b = 37 then
    (match l with
    | [] => (.bad, [])
    | c :: t => (if c = 115 then .str else if c = 99 then .chr else if c = 100 ∨ c = 105 then .num else if c = 37 then .byte 37 else .bad, t))
  else if b = 92 then
    (match (l.take 3).takeWhile octal? with
    | d :: ds => (.byte ((d :: ds).foldl (fun n c => n * 8 + (c - 48)) 0), l.drop (ds.length + 1))
    | [] => match l with
      | [] => (.byte 92, [])
      | c :: t => match escapes.lookup c with | some w => (.byte w, t) | none => (.byte 92, c :: t))
  else (.byte b, l)
/-- at most `n` pieces -/
def pieces : Nat → List UInt8 → List Piece
  | n + 1, b :: l => (first b l).1 :: pieces n (first b l).2
  | _, _ => []
def decimal (k : Int) : List UInt8 := (if k < 0 then [45] else []) ++ digits k.natAbs
/-- a missing argument is empty, and that is 0; zeros in front (48 is `0`) are refused, they mean octal -/
def numArg (a : List UInt8) : Option Int :=
  let d := if a.head? = some 45 ∨ a.head? = some 43 then a.drop 1 else a
  if a = [] then some 0 else if d.head? = some 48 ∧ d.length ≠ 1 then none else integer a
/-- the format used once: the output and the arguments that are left -/
def use : List Piece → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | [], as => some ([], as)
  | .byte b :: p, as => (use p as).map fun r => (b :: r.1, r.2)
  | .str :: p, as => (use p as.tail).map fun r => (as.headD [] ++ r.1, r.2)
  | .chr :: p, as => (use p as.tail).map fun r => ((as.headD []).headD 0 :: r.1, r.2)
  | .num :: p, as => (numArg (as.headD [])).bind fun k => (use p as.tail).map fun r => (decimal k ++ r.1, r.2)
  | .bad :: _, _ => none
/-- again until no argument is left, or none is used -/
def uses (p : List Piece) : Nat → List (List UInt8) → Option (List UInt8)
  | 0, _ => some []
  | n + 1, as => (use p as).bind fun r => if r.2 = [] ∨ r.2.length = as.length then some r.1 else (uses p n r.2).map (r.1 ++ ·)
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match (if args.head? = some (text "--") then args.tail else args) with
  | [] => (1, [])
  | f :: as => match uses (pieces f.length f) (as.length + 1) as with | some o => (0, o) | none => (1, [])
def code : Piece → UInt64 | .byte b => b.toUInt64 | .str => 256 | .chr => 257 | .num => 258 | .bad => 259
theorem Seg.skip {x i j l} (h : Seg x i j l) (k : UInt64) (hk : k.toNat ≤ l.length) : Seg x (i + k) j (l.drop k.toNat) := by
  have hle := h.le
  obtain ⟨p, p1, p2⟩ := (h.of_eq (List.take_append_drop k.toNat l).symm).append
  have : i + k = p := UInt64.toNat_inj.1 (by have := p1.le; simp only [List.length_take] at this; rw [UInt64.toNat_add]; omega)
  rw [this]; exact p2
theorem octal_val (b : UInt8) : octal? b = true → ∃ k : Fin 8, b = 48 + UInt8.ofNat k.val := allBytes (P := fun b => octal? b = true → ∃ k : Fin 8, b = 48 + UInt8.ofNat k.val) (by decide) b
theorem oct_eq (b : UInt8) : oct b.toUInt64 = if octal? b then 1 else 0 := allBytes (P := fun b => oct b.toUInt64 = if octal? b then 1 else 0) (by decide) b
theorem escape_eq (b : UInt8) : b ≠ 0 → escape b.toUInt64 = ((escapes.lookup b).getD 0).toUInt64 ∧ escapes.lookup b ≠ some 0 := allBytes (P := fun b => b ≠ 0 → escape b.toUInt64 = ((escapes.lookup b).getD 0).toUInt64 ∧ escapes.lookup b ≠ some 0) (by decide) b
theorem val1 : ∀ c : Fin 8, (48 + UInt8.ofNat c.val).toUInt64 - 48 = (0 * 8 + (48 + UInt8.ofNat c.val - 48) : UInt8).toUInt64 := by decide
theorem val2 : ∀ c d : Fin 8, ((48 + UInt8.ofNat c.val).toUInt64 - 48) * 8 + ((48 + UInt8.ofNat d.val).toUInt64 - 48) = ((0 * 8 + (48 + UInt8.ofNat c.val - 48)) * 8 + (48 + UInt8.ofNat d.val - 48) : UInt8).toUInt64 := by decide
theorem val3 : ∀ c d e : Fin 8, ((((48 + UInt8.ofNat c.val).toUInt64 - 48) * 8 + ((48 + UInt8.ofNat d.val).toUInt64 - 48)) * 8 + ((48 + UInt8.ofNat e.val).toUInt64 - 48)) &&& 255 =
    (((0 * 8 + (48 + UInt8.ofNat c.val - 48)) * 8 + (48 + UInt8.ofNat d.val - 48)) * 8 + (48 + UInt8.ofNat e.val - 48) : UInt8).toUInt64 := by decide
theorem first_eq {x i j b l} (h : Seg x i j (b :: l)) (h0 : rd x j = 0) (hz : 0 ∉ b :: l) :
    piece x i = code (first b l).1 ∧ ((first b l).1 ≠ .bad → Seg x (i + pieceLen x i) j (first b l).2) ∧ (first b l).2 <:+ l := by
  have r0 : rd x i = b.toUInt64 := h.cons.2.1
  have r : ∀ k : UInt64, k.toNat ≤ l.length + 1 → rd x (i + k) = ((b :: l).getD k.toNat 0).toUInt64 := fun k hk => arg_rd _ h h0 k (by simpa using hk)
  have s := fun k hk => h.skip k hk
  have a1 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have a2 : i + 1 + 2 = i + 3 := by rw [UInt64.add_assoc]; rfl
  have c37 : (rd x i = 37) = (b = 37) := by rw [r0, eqn _ _ (by decide)]; rfl
  have c92 : (rd x i = 92) = (b = 92) := by rw [r0, eqn _ _ (by decide)]; rfl
  simp only [List.mem_cons, not_or] at hz
  simp only [piece, pieceLen, octs, first, beq_iff_eq, bne_iff_ne, ne_eq, c37, c92, a1, a2]
  by_cases q1 : b = 37
  · simp only [if_pos q1]
    match l, r, s, hz with
    | [], r, _, _ => rw [r 1 (by decide)]; simp [code]
    | c :: t, r, s, _ =>
      rw [r 1 (by simp)]; refine ⟨?_, fun _ => s 2 (by simp), List.suffix_cons _ _⟩
      simp only [show (1 : UInt64).toNat = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero]
      exact allBytes (P := fun c => (if c.toUInt64 = 115 then 256 else if c.toUInt64 = 99 then 257 else if (c.toUInt64 == 100 || c.toUInt64 == 105) = true then 258 else if c.toUInt64 = 37 then 37 else 259 : UInt64) =
        code (if c = 115 then .str else if c = 99 then .chr else if c = 100 ∨ c = 105 then .num else if c = 37 then .byte 37 else .bad)) (by decide) c
  · simp only [if_neg q1]
    by_cases q2 : b = 92
    · simp only [q2, not_true_eq_false, if_false, if_true]
      match l, r, s, hz with
      | [], r, s, _ =>
        have e1 : rd x (i + 1) = 0 := r 1 (by decide)
        simp only [e1]
        exact ⟨rfl, fun _ => s 1 (by simp), List.suffix_refl _⟩
      | c :: t, r, s, hz =>
        have e1 : rd x (i + 1) = c.toUInt64 := r 1 (by simp)
        simp only [e1, oct_eq]
        by_cases o1 : octal? c
        · obtain ⟨kc, rfl⟩ := octal_val c o1
          match t, r, s with
          | [], r, s =>
            have e2 : rd x (i + 2) = 0 := r 2 (by simp)
            simp only [e2, o1, if_true, List.take, List.takeWhile, show oct 0 = 0 from rfl]
            exact ⟨val1 kc, fun _ => s 2 (by simp), List.drop_suffix _ _⟩
          | d :: t, r, s =>
            have e2 : rd x (i + 2) = d.toUInt64 := r 2 (by simp)
            by_cases o2 : octal? d
            · obtain ⟨kd, rfl⟩ := octal_val d o2
              match t, r, s with
              | [], r, s =>
                have e3 : rd x (i + 3) = 0 := r 3 (by simp)
                simp only [e2, e3, oct_eq, o1, o2, if_true, List.take, List.takeWhile, show oct 0 = 0 from rfl]
                exact ⟨val2 kc kd, fun _ => s 3 (by simp), List.drop_suffix _ _⟩
              | e :: t, r, s =>
                have e3 : rd x (i + 3) = e.toUInt64 := r 3 (by simp)
                by_cases o3 : octal? e
                · obtain ⟨ke, rfl⟩ := octal_val e o3
                  simp only [e2, e3, oct_eq, o1, o2, o3, if_true, List.take, List.takeWhile]
                  exact ⟨val3 kc kd ke, fun _ => s 4 (by simp), List.drop_suffix _ _⟩
                · simp only [e2, e3, oct_eq, o1, o2, o3, if_true, List.take, List.takeWhile]
                  exact ⟨val2 kc kd, fun _ => s 3 (by simp), List.drop_suffix _ _⟩
            · simp only [e2, oct_eq, o1, o2, if_true, List.take, List.takeWhile]
              exact ⟨val1 kc, fun _ => s 2 (by simp), List.drop_suffix _ _⟩
        · obtain ⟨x1, x2⟩ := escape_eq c (by simp only [List.mem_cons, not_or] at hz; exact Ne.symm hz.2.1)
          simp only [o1, List.take, List.takeWhile, x1]
          cases hl : escapes.lookup c with
          | none => exact ⟨rfl, fun _ => s 1 (by simp), List.suffix_refl _⟩
          | some w =>
            have : ¬ w.toUInt64 = 0 := fun q => by rw [zero8] at q; rw [q] at hl; exact x2 hl
            simp only [Option.getD_some, this, not_false_eq_true, if_true, not_true_eq_false, if_false, Bool.false_eq_true, show ((0 : UInt64) = 1) = False from by simp, show ((0 : UInt64) = 2) = False from by simp, show ((0 : UInt64) = 3) = False from by simp]
            exact ⟨rfl, fun _ => s 2 (by simp), List.suffix_cons _ _⟩
    · simp only [q2, not_false_eq_true, if_true, if_false]
      exact ⟨r0, fun _ => s 1 (by simp), List.suffix_refl _⟩
theorem value_eq {x a e as} (h : Seg x a e (words as)) (hz : ∀ a ∈ as, 0 ∉ a) :
    match numArg (as.headD []) with
    | some k => ((value x a e).toNat : Int) = 2199023255552 + k ∧ -1099511627776 < k ∧ k < 1099511627776
    | none => value x a e = 0 := by
  cases as with
  | nil => rw [value, if_pos (by simp [h.nil])]; simp [numArg]
  | cons w as =>
    obtain ⟨g1, g2, _, g4⟩ := arg_step h (hz w (by simp))
    have hi := int_eq (hz w (by simp)) g1 g2
    have hw := hz w (by simp)
    have r := arg_rd w g1 g2
    simp only [List.headD_cons]
    cases w with
    | nil => rw [value, if_pos (by simp [← g1.nil_eq] at g2; simp [g2])]; simp [numArg]
    | cons b l =>
      have r0 : rd x a = b.toUInt64 := g1.cons.2.1
      simp only [List.mem_cons, not_or] at hw
      have hb : (rd x a == 0) = false := by rw [r0]; simp [zero8, Ne.symm hw.1]
      have hs : (rd x a == 45 || rd x a == 43) = decide ((b :: l).head? = some 45 ∨ (b :: l).head? = some 43) := by rw [r0, Bool.eq_iff_iff]; simp [eqn]
      simp only [value, g4, decide_true, Bool.not_true, hb, Bool.or_self, Bool.false_eq_true, if_false, hs, decide_eq_true_eq, numArg]
      -- `k` bytes in front of the digits
      have key : ∀ (k : UInt64) (d : List UInt8), d = (b :: l).drop k.toNat → k.toNat ≤ (b :: l).length → (rd x (a + k) == 48 && rd x (a + k + 1) != 0) = decide (d.head? = some 48 ∧ d.length ≠ 1) := by
        intro k d hd hk
        have hd0 : 0 ∉ d := fun q => by rw [hd] at q; have := List.mem_of_mem_drop q; simp [hw.1, hw.2] at this
        have q := (g1.skip k hk).of_eq hd.symm
        cases d with
        | nil => rw [q.nil_eq, g2]; simp
        | cons c d =>
          obtain ⟨_, q2, q3, _⟩ := q.cons
          simp only [List.mem_cons, not_or] at hd0
          rw [q2]
          cases d with
          | nil => rw [q3.nil_eq, g2]; simp
          | cons c' d => simp only [List.mem_cons, not_or] at hd0; rw [q3.cons.2.1, Bool.eq_iff_iff]; simp [eqn, zero8, Ne.symm hd0.2.1]
      by_cases q : (b :: l).head? = some 45 ∨ (b :: l).head? = some 43
      · simp only [if_pos q, key 1 (List.drop 1 (b :: l)) rfl (by simp), decide_eq_true_eq, reduceCtorEq]
        by_cases c : (List.drop 1 (b :: l)).head? = some 48 ∧ (List.drop 1 (b :: l)).length ≠ 1
        · simp only [if_pos c]; split <;> simp_all
        · simp only [if_neg c]; exact hi
      · simp only [if_neg q]
        have := key 0 (b :: l) rfl (by simp); simp only [UInt64.add_zero] at this
        simp only [this, decide_eq_true_eq, reduceCtorEq, if_false]
        by_cases c : (b :: l).head? = some 48 ∧ (b :: l).length ≠ 1
        · simp only [if_pos c]
        · simp only [if_neg c]; exact hi
theorem signed_eq (x : List UInt8) (t : UInt64) (k : Int) (h : (t.toNat : Int) = 2199023255552 + k ∧ -1099511627776 < k ∧ k < 1099511627776) (o : List UInt8) : signed x t o = o ++ decimal k := by
  have : t.toNat < 2 ^ 64 := t.toNat_lt
  have e : (t < 2199023255552) = (k < 0) := by rw [lt64]; simp only [UInt64.reduceToNat]; exact propext ⟨fun q => by omega, fun q => by omega⟩
  simp only [signed, dec20, e, decimal]
  split
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega), show (2199023255552 : UInt64).toNat - t.toNat = k.natAbs by simp; omega]; simp [put]
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega), show t.toNat - (2199023255552 : UInt64).toNat = k.natAbs by simp; omega]; simp
theorem after_eq {x a e as} (h : Seg x a e (words as)) (hz : ∀ a ∈ as, 0 ∉ a) (hp : 0 < a.toNat) : Seg x (after x a e) e (words as.tail) ∧ 0 < (after x a e).toNat := by
  cases as with
  | nil => rw [after, if_neg h.nil]; exact ⟨h, hp⟩
  | cons w as =>
    obtain ⟨g1, _, g3, g4⟩ := arg_step h (hz w (by simp))
    rw [after, if_pos g4]; refine ⟨g3, ?_⟩
    have := g1.le; rw [num_succ _ (by omega)]; omega
/-- the text of the next argument -/
theorem str_eq {x a e as} (h : Seg x a e (words as)) (hz : ∀ a ∈ as, 0 ∉ a) (o : List UInt8) : copy (len' x) x a (if a < e then argEnd (len' x) x a else a) o = o ++ as.headD [] := by
  cases as with
  | nil => rw [if_neg h.nil, copy_all (Seg.none h.1 (by have := h.le; omega))]; rfl
  | cons w as => obtain ⟨g1, _, _, g4⟩ := arg_step h (hz w (by simp)); rw [if_pos g4, copy_all g1]; rfl
theorem chr_eq {x a e as} (h : Seg x a e (words as)) (hz : ∀ a ∈ as, 0 ∉ a) : (if a < e then rd x a else 0) = ((as.headD []).headD 0).toUInt64 := by
  cases as with
  | nil => rw [if_neg h.nil]; rfl
  | cons w as =>
    obtain ⟨g1, g2, _, g4⟩ := arg_step h (hz w (by simp)); rw [if_pos g4]
    cases w with
    | nil => rw [g1.nil_eq, g2]; rfl
    | cons b l => exact g1.cons.2.1
theorem use_eq {x j e} (h0 : rd x j = 0) (n : Nat) : ∀ (k : Nat) (i a : UInt64) (l : List UInt8) (as : List (List UInt8)), Seg x i j l → 0 ∉ l → l.length ≤ n → l.length ≤ k → Seg x a e (words as) → (∀ a ∈ as, 0 ∉ a) → 0 < a.toNat →
    match use (pieces k l) as with
    | none => next n x i a e = 0
    | some (o, bs) => Seg x (next n x i a e) e (words bs) ∧ 0 < (next n x i a e).toNat ∧ bs <:+ as ∧ ∀ out, once n x i a e out = out ++ o := by
  have done : ∀ (n k : Nat) (i a : UInt64) (as : List (List UInt8)), Seg x i j [] → Seg x a e (words as) → 0 < a.toNat → match use (pieces k []) as with
    | none => next n x i a e = 0
    | some (o, bs) => Seg x (next n x i a e) e (words bs) ∧ 0 < (next n x i a e).toNat ∧ bs <:+ as ∧ ∀ out, once n x i a e out = out ++ o := by
    intro n k i a as h h' hp
    have e1 : rd x i = 0 := by rw [h.nil_eq, h0]
    have e2 : pieces k [] = [] := by cases k <;> rfl
    rw [e2]; cases n <;> simp [use, next, once, e1, h', hp]
  induction n with
  | zero => intro k i a l as h _ hn _ h' _ hp; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; exact done 0 k i a as h h' hp
  | succ n ih =>
    intro k i a l as h hl hn hk h' hz hp
    cases l with
    | nil => exact done _ k i a as h h' hp
    | cons b l =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hk))
      obtain ⟨p1, p2, p3⟩ := first_eq h h0 hl
      have hi : (rd x i == 0) = false := by rw [h.cons.2.1]; simp only [List.mem_cons, not_or] at hl; simp [zero8, Ne.symm hl.1]
      have len := p3.length_le
      have hl' : 0 ∉ (first b l).2 := fun q => hl (List.mem_cons_of_mem _ (p3.subset q))
      simp only [List.length_cons] at hn hk
      rw [pieces]
      simp only [next, once, hi, Bool.false_eq_true, if_false, p1]
      obtain ⟨t1, t2⟩ := after_eq h' hz hp
      have tz : ∀ a ∈ as.tail, 0 ∉ a := fun w hw => hz w (List.mem_of_mem_tail hw)
      have tt : as.tail <:+ as := List.tail_suffix _
      cases hq : (first b l).1 with
      | byte c =>
        rw [hq] at p2
        have := ih k (i + pieceLen x i) a _ as (p2 (by simp)) hl' (by omega) (by omega) h' hz hp
        have hc : c.toUInt64 < 256 := by rw [lt64]; simpa using c.toNat_lt
        simp only [code, hc, if_true, use]
        cases hu : use (pieces k (first b l).2) as with
        | none => rw [hu] at this; exact this
        | some r => rw [hu] at this; exact ⟨this.1, this.2.1, this.2.2.1, fun out => by rw [this.2.2.2]; simp [put]⟩
      | bad => simp [code, use]
      | str =>
        rw [hq] at p2
        have := ih k (i + pieceLen x i) _ _ as.tail (p2 (by simp)) hl' (by omega) (by omega) t1 tz t2
        simp only [code, use, show ¬ (256 : UInt64) < 256 by decide, if_false, show ((256 : UInt64) == 259) = false from rfl, show ((256 : UInt64) == 258) = false from rfl, Bool.false_and, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, if_true, str_eq h' hz]
        cases hu : use (pieces k (first b l).2) as.tail with
        | none => rw [hu] at this; exact this
        | some r => rw [hu] at this; exact ⟨this.1, this.2.1, this.2.2.1.trans tt, fun out => by rw [this.2.2.2]; simp⟩
      | chr =>
        rw [hq] at p2
        have := ih k (i + pieceLen x i) _ _ as.tail (p2 (by simp)) hl' (by omega) (by omega) t1 tz t2
        simp only [code, use, show ¬ (257 : UInt64) < 256 by decide, if_false, show ((257 : UInt64) == 259) = false from rfl, show ((257 : UInt64) == 258) = false from rfl, show ((257 : UInt64) == 256) = false from rfl, Bool.false_and, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, if_true, chr_eq h' hz]
        cases hu : use (pieces k (first b l).2) as.tail with
        | none => rw [hu] at this; exact this
        | some r => rw [hu] at this; exact ⟨this.1, this.2.1, this.2.2.1.trans tt, fun out => by rw [this.2.2.2]; simp [put]⟩
      | num =>
        rw [hq] at p2
        have := ih k (i + pieceLen x i) _ _ as.tail (p2 (by simp)) hl' (by omega) (by omega) t1 tz t2
        have hv := value_eq h' hz
        simp only [code, use, show ¬ (258 : UInt64) < 256 by decide, if_false, show ((258 : UInt64) == 259) = false from rfl, show ((258 : UInt64) == 257) = false from rfl, show ((258 : UInt64) == 256) = false from rfl, Bool.true_and, Bool.false_or, Bool.false_eq_true, beq_self_eq_true]
        cases hn' : numArg (as.headD []) with
        | none => rw [hn'] at hv; simp only at hv; simp [hv]
        | some w =>
          rw [hn'] at hv; simp only at hv
          have nz : (value x a e == 0) = false := by simp; intro q; rw [q] at hv; simp at hv; omega
          simp only [nz, Bool.false_eq_true, if_false, Option.bind_some, signed_eq x _ w hv]
          cases hu : use (pieces k (first b l).2) as.tail with
          | none => rw [hu] at this; exact this
          | some r => rw [hu] at this; exact ⟨this.1, this.2.1, this.2.2.1.trans tt, fun out => by rw [this.2.2.2]; simp⟩
theorem go_eq {x f j e l} (h0 : rd x j = 0) (h : Seg x f j l) (hl : 0 ∉ l) (n : Nat) : ∀ (k : Nat) (a : UInt64) (as : List (List UInt8)) (o : List UInt8), Seg x a e (words as) → (∀ a ∈ as, 0 ∉ a) → 0 < a.toNat → as.length < n → as.length < k →
    go n x f a e o = (match uses (pieces l.length l) k as with | some r => o ++ r | none => [1]) := by
  induction n with
  | zero => intro k a as o _ _ _ hn; omega
  | succ n ih =>
    intro k a as o h' hz hp hn hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk))
    have := use_eq h0 (len' x) l.length f a l as h hl h.fuel (Nat.le_refl _) h' hz hp
    rw [go, uses]
    cases hu : use (pieces l.length l) as with
    | none => rw [hu] at this; simp only at this; simp [this, put]
    | some r =>
      obtain ⟨r, bs⟩ := r
      rw [hu] at this; obtain ⟨g1, g2, ⟨u, hu'⟩, g4⟩ := this
      have nz : (next (len' x) x f a e == 0) = false := by simp; intro q; rw [q] at g2; simp at g2
      have e1 : next (len' x) x f a e = e ↔ bs = [] := by
        refine ⟨fun q => ?_, fun q => ?_⟩
        · rw [q] at g1; cases bs with
          | nil => rfl
          | cons w bs => exact absurd g1 (fun g => by have := g.le; simp [words] at this)
        · subst q; exact g1.nil_eq
      have e2 : next (len' x) x f a e = a ↔ bs.length = as.length := by
        refine ⟨fun q => ?_, fun q => ?_⟩
        · rw [q] at g1; have := g1.unique h'; rw [← hu'] at this ⊢
          have ln := congrArg List.length this; simp only [words, List.flatMap_append, List.length_append] at ln
          cases u with
          | nil => rfl
          | cons w u => simp at ln
        · have : u = [] := by have := congrArg List.length hu'; simp only [List.length_append] at this; exact List.eq_nil_of_length_eq_zero (by omega)
          subst this; simp only [List.nil_append] at hu'; subst hu'
          have p := g1.le; have p' := h'.le; exact UInt64.toNat_inj.1 (by omega)
      simp only [nz, Bool.false_eq_true, if_false, g4, Bool.or_eq_true, beq_iff_eq, e1, e2, Option.bind_some]
      by_cases q : bs = [] ∨ bs.length = as.length
      · rw [if_pos q, if_pos (Or.symm q)]
      · rw [if_neg q, if_neg (fun r => q (Or.symm r))]
        have hlen : bs.length < as.length := by
          have := congrArg List.length hu'; simp only [List.length_append] at this
          have : ¬ bs.length = as.length := fun r => q (.inr r)
          omega
        rw [ih k _ bs _ g1 (fun w hw => hz w (by rw [← hu']; simp [hw])) g2 (by omega) (by omega)]
        cases uses (pieces l.length l) k bs <;> simp
theorem printf_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, _⟩ := block_at h
  have hz := h.zero
  generalize block args fs inp = x at *
  have main : ∀ (i : UInt64) (as : List (List UInt8)), Seg x i (argsEnd x) (words as) → (∀ a ∈ as, 0 ∉ a) → 0 < i.toNat →
      (if i < argsEnd x then go (len' x) x i (argEnd (len' x) x i + 1) (argsEnd x) (put [] 0) else put [] 1) =
      (match as with | [] => [1] | f :: as => match uses (pieces f.length f) (as.length + 1) as with | some o => 0 :: o | none => [1]) := by
    intro i as h hz hp
    cases as with
    | nil => rw [if_neg h.nil]; rfl
    | cons f as =>
      obtain ⟨g1, g2, g3, g4⟩ := arg_step h (hz f (by simp))
      have le := g1.le; have le3 := g3.le
      have nx : (argEnd (len' x) x i + 1).toNat = (argEnd (len' x) x i).toNat + 1 := num_succ _ (by omega)
      have wl : ∀ as : List (List UInt8), as.length ≤ (words as).length := fun as => by
        induction as with
        | nil => simp
        | cons a as ih => simp only [words, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
      rw [if_pos g4, go_eq g2 g1 (hz f (by simp)) (len' x) (as.length + 1) _ as _ g3 (fun a ha => hz a (by simp [ha])) (by omega) (by have := wl as; unfold len'; omega) (by omega)]
      cases hu : uses (pieces f.length f) (as.length + 1) as <;> simp only [hu] <;> rfl
  have fin : ∀ as : List (List UInt8), (match as with | [] => [1] | f :: as => match uses (pieces f.length f) (as.length + 1) as with | some o => 0 :: o | none => [1]) =
      (match as with | [] => (1, []) | f :: as => match uses (pieces f.length f) (as.length + 1) as with | some o => (0, o) | none => (1, []) : UInt8 × List UInt8).1 ::
      (match as with | [] => (1, []) | f :: as => match uses (pieces f.length f) (as.length + 1) as with | some o => (0, o) | none => (1, []) : UInt8 × List UInt8).2 := by
    intro as; cases as with
    | nil => rfl
    | cons f as => simp only; cases uses (pieces f.length f) (as.length + 1) as <;> rfl
  rw [m, spec]
  cases args with
  | nil =>
    have : ¬ (if isArg 8 x 1 0x2d2d == 1 then 4 else 1 : UInt64) < argsEnd x := by rw [← h1.nil_eq]; split <;> decide
    simp only [if_neg this]; rfl
  | cons a as =>
    obtain ⟨⟨a0, j, a1, a2⟩, _⟩ := atArg h1 (hz a (by simp))
    have w := (IsAt.word ⟨a0, j, a1, a2⟩ 0x2d2d (text "--") (by decide) : _)
    simp only [w, List.head?_cons, Option.some.injEq, decide_eq_true_eq, List.tail_cons]
    by_cases q : a = text "--"
    · obtain ⟨g1, g2, g3, _⟩ := arg_step h1 (hz a (by simp))
      have : argEnd (len' x) x 1 + 1 = 4 := by
        have := g1.le; rw [q] at this; simp [text] at this
        apply UInt64.toNat_inj.1; rw [num_succ _ (by omega)]; simp; omega
      rw [this] at g3
      simp only [if_pos q]; rw [main 4 as g3 (fun b hb => hz b (by simp [hb])) (by decide)]; exact fin as
    · simp only [if_neg q]; rw [main 1 (a :: as) h1 hz (by decide)]; exact fin (a :: as)
