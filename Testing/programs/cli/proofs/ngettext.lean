-- uses: Text Num Lit Opts Escape
/-- space, and 9 .. 13 -/
def isBlank (c : UInt8) : Bool := c == 32 || 9 ≤ c && c ≤ 13
/-- `n` as `strtoul` reads it, if the whole text is a number: blanks and one `+` (43) may stand in front -/
def count (n : List UInt8) : Option Nat :=
  let t := n.dropWhile isBlank
  number (if t.head? = some 43 then t.tail else t)
/-- XCU ngettext, without catalogues: `one` if n is 1, else `many`. 101 `e`: escapes; 69 `E`: taken, no effect; 100 `d` -/
def pick (l : List (UInt8 × List UInt8)) (a b n : List UInt8) : UInt8 × List UInt8 := (0, textAs (has 101 l) (if count n = some 1 then a else b))
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match options [101, 69] [100] [] args with
  | some (l, [a, b, n]) => pick l a b n
  | some (l, [_, a, b, n]) => pick l a b n
  | _ => (1, [])
theorem blank_byte : ∀ c : UInt8, (c.toUInt64 == 32 || 9 ≤ c.toUInt64 && c.toUInt64 ≤ 13) = isBlank c := allBytes (by decide)
theorem blanks_eq {x j} (t : List UInt8) : ∀ (n : Nat) (i : UInt64), 0 ∉ t → Seg x i j t → rd x j = 0 → t.length < n → Seg x (blanks n x i) j (t.dropWhile isBlank) := by
  induction t with
  | nil =>
    intro n i _ h h0 hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have z : rd x i = 0 := by rw [h.nil_eq, h0]
    have : ((0 : UInt64) == 32 || 9 ≤ (0 : UInt64) && (0 : UInt64) ≤ 13) = false := by decide
    rw [blanks, z, if_neg (by rw [this]; decide)]; exact h
  | cons c t ih =>
    intro n i hz h h0 hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨_, g2, g3, _⟩ := h.cons
    rw [blanks, g2, blank_byte, List.dropWhile]
    cases b : isBlank c
    · exact h
    · exact ih n (i + 1) (fun q => hz (List.mem_cons_of_mem _ q)) g3 h0 (by simpa using hn)
theorem chosen_eq {x e F l ops a b n} {pa pb pn : UInt64} {q : Opt} (ha : IsAt x pa a) (hb : IsAt x pb b) (hn : IsAt x pn n)
    (hq : Right x e F 101 0 q (some (l, ops))) : _root_.chosen x q.val pa pb pn = (pick l a b n).1 :: (pick l a b n).2 := by
  have f1 := flag_has hq
  obtain ⟨n0, j, h1, h2⟩ := hn
  have hl := h1.le
  have bs := blanks_eq n 1099511627776 pn n0 h1 h2 (by omega)
  have t0 : 0 ∉ n.dropWhile isBlank := fun w => n0 ((List.dropWhile_sublist _).mem w)
  have key : ∃ k, (if (rd x (blanks 1099511627776 x pn) == 43) = true then blanks 1099511627776 x pn + 1 else blanks 1099511627776 x pn) = k ∧ (num x k == 1) = decide (count n = some 1) := by
    refine ⟨_, rfl, ?_⟩
    rw [count]
    generalize blanks 1099511627776 x pn = i at bs ⊢
    generalize n.dropWhile isBlank = t at bs t0 ⊢
    have done : ∀ (k : UInt64) (u : List UInt8), 0 ∉ u → Seg x k j u → (num x k == 1) = decide (number u = some 1) := by
      intro k u u0 s
      have e := num_eq u0 s h2
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, e]
      cases number u <;> simp
    have e43 : ∀ c : UInt8, (c.toUInt64 == 43) = decide (c = 43) := fun c => by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eqn _ _ (by decide)]; rfl
    cases t with
    | nil =>
      have z : rd x i = 0 := by rw [bs.nil_eq, h2]
      simp only [z, show ((0 : UInt64) == 43) = false from rfl, Bool.false_eq_true, if_false, List.head?, reduceCtorEq]
      exact done i [] (by simp) bs
    | cons c t =>
      obtain ⟨_, g2, g3, _⟩ := bs.cons
      simp only [g2, e43, List.head?, Option.some.injEq, List.tail_cons, decide_eq_true_eq]
      by_cases q : c = 43
      · simp only [if_pos q]; exact done _ t (fun w => t0 (List.mem_cons_of_mem _ w)) g3
      · simp only [if_neg q]; exact done _ (c :: t) t0 bs
  obtain ⟨k, k1, k2⟩ := key
  rw [chosen, k1, k2, pick]
  by_cases q : count n = some 1
  · simp only [q, decide_true, if_true, said_eq ha, f1]; simp [put]
  · simp only [q, decide_false, Bool.false_eq_true, if_false, said_eq hb, f1]; simp [put]
theorem ngettext_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x4565) (w := 100) (F := [101, 69]) (W := [100]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  generalize block args fs inp = x at *
  rw [m, spec]
  have o0 := op 0
  have o1 := op 101
  simp only [show UInt8.toUInt64 0 = 0 from rfl, show UInt8.toUInt64 101 = 101 from rfl] at o0 o1
  cases r : options [101, 69] [100] [] args with
  | none =>
    rw [r] at o0
    have z : (optOf x 0x4565 100 0).ops = 0 := o0
    simp [z, put]
  | some v =>
    obtain ⟨l, ops⟩ := v
    rw [r] at o0 o1
    have f1 := flag_has o1
    obtain ⟨nz, seg, hz, _⟩ := o0
    have nz' : ((optOf x 0x4565 100 0).ops == 0) = false := by simpa using nz
    generalize (optOf x 0x4565 100 0).ops = p at nz' seg ⊢
    cases ops with
    | nil => simp [nz', Seg.nil seg, put]
    | cons a ops =>
      have ha := hz a (by simp)
      obtain ⟨a1, a2, a3, a4⟩ := arg_step seg ha
      have ia : IsAt x p a := ⟨ha, _, a1, a2⟩
      simp only [nz', a4, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false]
      cases ops with
      | nil => simp [Seg.nil a3, put]
      | cons b ops =>
        have hb := hz b (by simp)
        obtain ⟨b1, b2, b3, b4⟩ := arg_step a3 hb
        have ib : IsAt x (argEnd (len' x) x p + 1) b := ⟨hb, _, b1, b2⟩
        simp only [b4, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
        cases ops with
        | nil => simp [Seg.nil b3, put]
        | cons c ops =>
          have hc := hz c (by simp)
          obtain ⟨c1, c2, c3, c4⟩ := arg_step b3 hc
          have ic : IsAt x (argEnd (len' x) x (argEnd (len' x) x p + 1) + 1) c := ⟨hc, _, c1, c2⟩
          simp only [c4, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
          cases ops with
          | nil =>
            simp only [Seg.nil c3, decide_false, Bool.not_false, if_true]
            exact chosen_eq ia ib ic o1
          | cons d ops =>
            have hd := hz d (by simp)
            obtain ⟨d1, d2, d3, d4⟩ := arg_step c3 hd
            have id : IsAt x (argEnd (len' x) x (argEnd (len' x) x (argEnd (len' x) x p + 1) + 1) + 1) d := ⟨hd, _, d1, d2⟩
            simp only [d4, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
            cases ops with
            | nil => simp only [if_neg (Seg.nil d3)]; exact chosen_eq ib ic id o1
            | cons y ops =>
              have more := (arg_step d3 (hz y (by simp))).2.2.2
              simp only [if_pos more]; simp [put]
