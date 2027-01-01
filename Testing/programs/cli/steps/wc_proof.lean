
/-! ## `Claim` for wc -/
/-- are we in a word behind `l`? `w`: before it -/
def goes (w : Bool) : List UInt8 → Bool
  | [] => w
  | b :: t => if isBlank b then goes false t else goes true t
theorem wordsIn_append (a b : List UInt8) : ∀ w, wordsIn w (a ++ b) = wordsIn w a + wordsIn (goes w a) b := by
  induction a with
  | nil => intro w; simp [wordsIn, goes]
  | cons c a ih => intro w; rw [List.cons_append, wordsIn, wordsIn, goes]; split; · exact ih false
                   · rw [ih true]; omega
theorem goes_append (a b : List UInt8) : ∀ w, goes w (a ++ b) = goes (goes w a) b := by
  induction a with
  | nil => intro w; rfl
  | cons c a ih => intro w; rw [List.cons_append, goes, goes]; split; · exact ih false
                   · exact ih true
theorem inWord_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (w : Bool), Seg x i e l → l.length ≤ n → inWord n x i e (if w then 1 else 0) = if goes w l then 1 else 0 := by
  induction l with
  | nil => intro n x i e w h _; cases n <;> simp only [inWord, h.nil, goes, if_false] <;> rfl
  | cons b l ih =>
    intro n x i e w h hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hn
      rw [inWord, if_pos h1, h2, blank_eq, goes]
      by_cases hb : isBlank b
      · rw [if_pos hb, if_pos hb]; exact ih n x _ e false h3 (by omega)
      · rw [if_neg hb, if_neg hb]; exact ih n x _ e true h3 (by omega)
/-! ## The state -/
/-- a number in n bytes, low one first -/
def le : Nat → UInt64 → List UInt8
  | 0, _ => []
  | n + 1, z => (z &&& 255).toUInt8 :: le n (z >>> 8)
theorem le_length (n : Nat) : ∀ z, (le n z).length = n := by induction n with | zero => intro z; rfl | succ n ih => intro z; simp [le, ih]
theorem putWord_eq (n : Nat) (x : List UInt8) : ∀ (z : UInt64) (o : List UInt8), putWord n x z o = o ++ le n z := by
  induction n with
  | zero => intro z o; simp [putWord, le]
  | succ n ih => intro z o; rw [putWord, ih, le]; simp [put]
theorem word_eq (n : Nat) : ∀ {x : List UInt8} {i j : UInt64} {l : List UInt8} (z : UInt64), z.toNat < 256 ^ n → Seg x i j (le n z ++ l) → word n x i = z := by
  induction n with
  | zero => intro x i j l z hz _; have : z = 0 := UInt64.toNat_inj.1 (by simp at hz ⊢; omega); rw [this]; rfl
  | succ n ih =>
    intro x i j l z hz h
    obtain ⟨-, h1, h2, -⟩ := Seg.cons (show Seg x i j ((z &&& 255).toUInt8 :: (le n (z >>> 8) ++ l)) from h)
    have e8 : (z >>> 8).toNat = z.toNat / 256 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have e1 : ((z &&& 255).toUInt8.toUInt64).toNat = z.toNat % 256 := by
      have : (z &&& 255).toNat = z.toNat % 256 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 8
      rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, this]; omega
    rw [word, h1, ih (z >>> 8) (by rw [e8]; rw [Nat.pow_succ] at hz; omega) h2]
    apply UInt64.toNat_inj.1
    have := z.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_mul, e1, e8]; simp only [UInt64.reduceToNat]; omega
structure St where
  a : UInt64
  b : UInt64
  d : UInt64
  w : Bool
def St.bytes (s : St) : List UInt8 := le 8 s.a ++ (le 8 s.b ++ (le 8 s.d ++ [if s.w then 1 else 0]))
theorem St.bytes_length (s : St) : s.bytes.length = 25 := by simp [St.bytes, le_length]
def bytesOf : Option St → List UInt8 | none => [] | some s => s.bytes
def valOf : Option St → St | none => ⟨0, 0, 0, false⟩ | some s => s
theorem bytesOf_length (s : Option St) : (bytesOf s).length < 256 := by cases s with | none => decide | some s => rw [bytesOf, s.bytes_length]; decide
/-- the state in the block is the state -/
theorem state_at {x : List UInt8} {e p : UInt64} (s : Option St) (h : Seg x (e + 5) p (bytesOf s)) :
    let k : UInt64 := if p == e + 5 then 0 else 1
    (if k == 0 then 0 else word 8 x (e + 5)) = (valOf s).a ∧ (if k == 0 then 0 else word 8 x (e + 13)) = (valOf s).b ∧ (if k == 0 then 0 else word 8 x (e + 21)) = (valOf s).d ∧
      (if k == 0 then 0 else rd x (e + 29)) = if (valOf s).w then 1 else 0 := by
  cases s with
  | none => rw [← Seg.nil_eq h]; simp [valOf]
  | some s =>
    have hl := h.le; rw [bytesOf, s.bytes_length] at hl
    have hk : (p == e + 5) = false := by rw [beq_eq_false_iff_ne]; intro q; rw [q] at hl; omega
    have fit : ∀ z : UInt64, z.toNat < 256 ^ 8 := fun z => z.toNat_lt
    have s1 := h.skip 8 (by rw [bytesOf, s.bytes_length]; decide)
    have s2 := h.skip 16 (by rw [bytesOf, s.bytes_length]; decide)
    have s3 := h.skip 24 (by rw [bytesOf, s.bytes_length]; decide)
    have d1 : (bytesOf (some s)).drop (8 : UInt64).toNat = le 8 s.b ++ (le 8 s.d ++ [if s.w then 1 else 0]) := List.drop_left' (le_length 8 _)
    have d2 : (bytesOf (some s)).drop (16 : UInt64).toNat = le 8 s.d ++ [if s.w then 1 else 0] := by
      rw [show (16 : UInt64).toNat = (8 : UInt64).toNat + 8 from rfl, ← List.drop_drop, d1]; exact List.drop_left' (le_length 8 _)
    have d3 : (bytesOf (some s)).drop (24 : UInt64).toNat = [if s.w then 1 else 0] := by
      rw [show (24 : UInt64).toNat = (16 : UInt64).toNat + 8 from rfl, ← List.drop_drop, d2]; exact List.drop_left' (le_length 8 _)
    rw [d1, show e + 5 + 8 = e + 13 by rw [UInt64.add_assoc]; rfl] at s1; rw [d2, show e + 5 + 16 = e + 21 by rw [UInt64.add_assoc]; rfl] at s2; rw [d3, show e + 5 + 24 = e + 29 by rw [UInt64.add_assoc]; rfl] at s3
    simp only [hk, Bool.false_eq_true, if_false, show ((1 : UInt64) == 0) = false from rfl]
    refine ⟨word_eq 8 _ (fit _) h, word_eq 8 _ (fit _) s1, word_eq 8 _ (fit _) s2, ?_⟩
    rw [s3.cons.2.1]; cases q : s.w <;> simp [valOf, q]
/-! ## One step -/
/-- the answer for these options and numbers -/
def rowOf (l : List (UInt8 × List UInt8)) (a b d : Nat) : List UInt8 :=
  nums (if (asked l).length = 1 then 1 else max (digits d).length 7) ((asked l).map (pick a b d)) ++ [10]
/-- the options, if the arguments are right -/
def cfg (args : List (List UInt8)) : Option (List (UInt8 × List UInt8)) := match options [108, 119, 99, 109] [] [] args with
  | some (l, []) => some l
  | _ => none
theorem spec_cfg (args : List (List UInt8)) (inp : List UInt8) : spec args [] inp = match cfg args with | none => (1, []) | some l => (0, rowOf l (inp.count 10) (wordsIn false inp) inp.length) := by
  unfold spec cfg
  match options [108, 119, 99, 109] [] [] args with
  | none => rfl
  | some (_, _ :: _) => simp
  | some (l, []) =>
    have e : (asked l).map (countOf inp) = (asked l).map (pick (inp.count 10) (wordsIn false inp) inp.length) := rfl
    have z : width (asked l) [] [inp] = if (asked l).length = 1 then 1 else max (digits inp.length).length 7 := by
      simp [width]
    simp only [List.headD_nil, e, z, rowOf]
theorem step_out (args : List (List UInt8)) (ended : Bool) (s : Option St) (inp : List UInt8) (hf : Fine args [] (tailIn ended (bytesOf s) inp))
    (ha : (valOf s).a.toNat + inp.length < 2 ^ 32) (hb : (valOf s).b.toNat + inp.length < 2 ^ 32) (hd : (valOf s).d.toNat + inp.length < 2 ^ 32) :
    match cfg args with
    | none => stepOut (m (stepIn args ended (bytesOf s) inp)) = (1, [], [])
    | some l => if ended then stepOut (m (stepIn args ended (bytesOf s) inp)) = (0, [], rowOf l (valOf s).a.toNat (valOf s).b.toNat (valOf s).d.toNat) else
      ∃ t : St, stepOut (m (stepIn args ended (bytesOf s) inp)) = (0, t.bytes, []) ∧ t.a.toNat = (valOf s).a.toNat + inp.count 10 ∧ t.b.toNat = (valOf s).b.toNat + wordsIn (valOf s).w inp ∧ t.d.toNat = (valOf s).d.toNat + inp.length ∧ t.w = goes (valOf s).w inp := by
  have op := fun q => opt_eq (f := 0x6d63776c) (w := 0) (F := [108, 119, 99, 109]) (W := []) hf (packed _ _ (by decide)) (packed _ _ (by decide)) q
  obtain ⟨he, hst, hi⟩ := step_at hf (bytesOf_length s)
  have hb0 := (block_at hf).1
  rw [show stepIn args ended (bytesOf s) inp = block args [] (tailIn ended (bytesOf s) inp) from rfl]
  generalize block args [] (tailIn ended (bytesOf s) inp) = x at *
  have h1 := (op 0).bad hb0 (by decide)
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  obtain ⟨q1, q2, q3, q4⟩ := state_at s hst
  have hl := newlines_eq inp (len' x) x _ _ (valOf s).a hi hi.fuel ha
  have hw := wordCount_eq inp (len' x) x _ _ (valOf s).b (valOf s).w hi hi.fuel hb
  have hg := inWord_eq inp (len' x) x _ _ (valOf s).w hi hi.fuel
  have hc := hi.size
  have bad : (optOf x 0x6d63776c 0 0).ops ≠ argsEnd x → stepOut (m x) = (1, [], []) := by
    intro q; rw [m]; simp only [bne_iff_ne, ne_eq, q, not_false_eq_true, if_true]; exact stepOut_eq [] [] 1 (by decide) 0 rfl
  rw [cfg]
  match ho : options [108, 119, 99, 109] [] [] args with
  | none => rw [ho] at h1; exact bad fun q => by simpa using h1.1 q
  | some (l, o :: ops) => rw [ho] at h1; exact bad fun q => by simpa using h1.1 q
  | some (l, []) =>
    rw [ho] at h1 op
    have h1 := h1.2 ⟨l, rfl⟩
    rw [m]
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, if_false, q1, q2, q3, q4, he, hg]
    cases ended with
    | true =>
      simp only [if_true, beq_self_eq_true]
      have gl := (op 108).given; have gw := (op 119).given; have gc := (op 99).given; have gm := (op 109).given
      simp only [show UInt8.toUInt64 108 = 108 from rfl, show UInt8.toUInt64 119 = 119 from rfl, show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 109 = 109 from rfl] at gl gw gc gm
      have flag : ∀ (p : UInt64) (q : UInt8) (k : UInt64), (p = 0 ↔ valueOf q l = none) → (if p == 0 then 0 else k) = if (valueOf q l).isSome then k else 0 := by
        intro p q k g
        cases v : valueOf q l with
        | none => rw [if_pos (by simpa using g.2 v)]; rfl
        | some a => rw [if_neg (by simpa using fun z => by simpa [v] using g.1 z)]; rfl
      have this : answer x (valOf s).a (valOf s).b (valOf s).d = rowOf l (valOf s).a.toNat (valOf s).b.toNat (valOf s).d.toNat := by
        rw [answer, rowOf]
        rw [flag _ 108 1 gl, flag _ 119 2 gw, flag _ 109 4 gm, flag _ 99 8 gc]
        have hq := asked_eq l _ _ _ _ rfl rfl rfl rfl
        generalize (valueOf 108 l).isSome = a at *
        generalize (valueOf 119 l).isSome = b at *
        generalize (valueOf 109 l).isSome = d at *
        generalize (valueOf 99 l).isSome = e at *
        obtain ⟨ba, bb, bd, be, ne, hm, hcol⟩ : ∃ ba bb bd be : Bool, (ba || bb || bd || be) = true ∧
            (if ((if a then 1 else 0 : UInt64) + (if b then 2 else 0) + (if d then 4 else 0) + (if e then 8 else 0)) == 0 then 11
              else (if a then 1 else 0) + (if b then 2 else 0) + (if d then 4 else 0) + (if e then 8 else 0)) = mask ba bb bd be ∧ asked l = columns ba bb bd be := by
          rw [hq]
          cases a <;> cases b <;> cases d <;> cases e
          case false.false.false.false => exact ⟨true, true, false, true, rfl, by decide, rfl⟩
          all_goals exact ⟨_, _, _, _, rfl, by decide, rfl⟩
        have one : (mask ba bb bd be == 1 || mask ba bb bd be == 2 || mask ba bb bd be == 4 || mask ba bb bd be == 8) = decide ((columns ba bb bd be).length = 1) := by
          clear hm hcol
          cases ba <;> cases bb <;> cases bd <;> cases be <;> simp (decide := true) at ne ⊢
        have hdg := digitCount_eq 20 (valOf s).d (Nat.lt_trans (UInt64.toNat_lt _) (by decide)) (by decide) (by decide)
        have hlen := digits_len 19 (valOf s).d.toNat (by omega)
        have zz : (if (mask ba bb bd be == 1 || mask ba bb bd be == 2 || mask ba bb bd be == 4 || mask ba bb bd be == 8) = true then 1
              else if digitCount 20 (valOf s).d < 7 then 7 else digitCount 20 (valOf s).d : UInt64).toNat
            = if (columns ba bb bd be).length = 1 then 1 else max (digits (valOf s).d.toNat).length 7 := by
          rw [one]
          by_cases q : (columns ba bb bd be).length = 1
          · rw [if_pos (decide_eq_true q), if_pos q]; rfl
          · rw [if_neg (fun h => q (of_decide_eq_true h)), if_neg q]
            by_cases r : digitCount 20 (valOf s).d < 7
            · rw [if_pos r]; rw [lt64, hdg] at r; simp only [UInt64.reduceToNat] at r ⊢; omega
            · rw [if_neg r, hdg]; rw [lt64, hdg] at r; simp only [UInt64.reduceToNat] at r; omega
        simp only [hm, hcol]
        rw [row_eq x _ _ _ _ (by rw [zz]; split <;> omega) ba bb bd be ne, zz]
        simp [put]
      rw [this]
      have := stepOut_eq (rowOf l (valOf s).a.toNat (valOf s).b.toNat (valOf s).d.toNat) [] 0 (by decide) 0 rfl
      simpa [close, put] using this
    | false =>
      simp only [Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl]
      refine ⟨⟨_, _, (valOf s).d + (len x - pieceAt x (argsEnd x)), goes (valOf s).w inp⟩, ?_, hl, hw, ?_, rfl⟩
      · rw [putWord_eq, putWord_eq, putWord_eq]
        refine Eq.trans ?_ (stepOut_eq [] (St.bytes ⟨_, _, _, _⟩) 0 (by rw [St.bytes_length]; decide) 25 (by rw [St.bytes_length]; rfl))
        congr 1
        simp only [close, put, St.bytes, List.nil_append, List.append_assoc]
        cases goes (valOf s).w inp <;> rfl
      · rw [UInt64.toNat_add, hc]; omega
theorem claim : Claim := by
  intro args pieces h1 h2 h3 h4 h5
  rw [spec_cfg]
  have F := fun e (s : Option St) q hq => fine h1 h2 h3 e (bytesOf s) q (bytesOf_length s) hq
  cases hc : cfg args with
  | none =>
    have stay : ∀ ps : List (List UInt8), (machine args).from' (1, []) ps = [1] := by intro ps; induction ps with | nil => rfl | cons q ps ih => simpa [InPieces.from', machine] using ih
    have := step_out args false none [] (F _ none [] (by simp)) (by decide) (by decide) (by decide)
    simp only [hc, bytesOf] at this
    simp only [InPieces.from', machine, ne_eq, not_true_eq_false, if_false, this]; simpa [machine] using stay pieces
  | some l =>
    -- u: what has been read
    have go : ∀ (ps : List (List UInt8)) (u : List UInt8) (s : Option St), (∀ q ∈ ps, q.length ≤ 2 ^ 16) → (u ++ ps.flatten).length < 2 ^ 32 →
        (valOf s).a.toNat = u.count 10 → (valOf s).b.toNat = wordsIn false u → (valOf s).d.toNat = u.length → (valOf s).w = goes false u →
        (machine args).from' (0, bytesOf s) ps = rowOf l ((u ++ ps.flatten).count 10) (wordsIn false (u ++ ps.flatten)) (u ++ ps.flatten).length ++ [0] := by
      intro ps; induction ps with
      | nil =>
        intro u s _ hu e1 e2 e3 e4
        have b1 := List.count_le_length (a := (10 : UInt8)) (l := u); have b2 := wordsIn_le u false
        simp only [List.flatten_nil, List.append_nil] at hu ⊢
        have := step_out args true s [] (F _ s [] (by simp)) (by simp; omega) (by simp; omega) (by simp; omega)
        simp only [hc, if_true] at this
        simp only [InPieces.from', machine, ne_eq, not_true_eq_false, if_false, this, e1, e2, e3]
      | cons q ps ih =>
        intro u s h hu e1 e2 e3 e4
        have b1 := List.count_le_length (a := (10 : UInt8)) (l := u); have b2 := wordsIn_le u false
        rw [List.flatten_cons, ← List.append_assoc] at hu ⊢
        have hu' := hu; simp only [List.length_append] at hu'
        have := step_out args false s q (F _ s q (h q (by simp))) (by omega) (by omega) (by omega)
        simp only [hc, Bool.false_eq_true, if_false] at this
        obtain ⟨t, t0, t1, t2, t3, t4⟩ := this
        rw [← ih (u ++ q) (some t) (fun q hq => h q (by simp [hq])) hu (by rw [valOf, t1, e1, List.count_append]) (by rw [valOf, t2, e2, e4, wordsIn_append]) (by rw [valOf, t3, e3, List.length_append]) (by rw [valOf, t4, e4, goes_append])]
        have one : (machine args).step (0, bytesOf s) q = ((0, t.bytes), []) := by simp only [machine, ne_eq, not_true_eq_false, if_false, t0]
        rw [InPieces.from', one]; rfl
    exact go ([] :: pieces) [] none (by intro q hq; simp at hq; rcases hq with rfl | hq; · simp
                                        · exact h4 q hq) (by simpa using h5) rfl rfl rfl rfl
