-- uses: SedRun
/-! ### `#n` -/
/-- no line is longer than the text -/
theorem lines_short (l : List UInt8) : ∀ w ∈ lines l, w.length ≤ l.length := by
  have : ∀ (a l : List UInt8), ∀ w ∈ linesOf a l, w.length ≤ a.length + l.length := by
    intro a l
    induction l generalizing a with
    | nil => intro w hw; cases a <;> simp [linesOf] at hw <;> subst hw <;> simp
    | cons c l ih =>
      intro w hw
      rw [linesOf] at hw
      split at hw
      · rcases List.mem_cons.1 hw with rfl | hw
        · simp
        · have := ih [] w hw; simp at this ⊢; omega
      · have := ih _ w hw; simp at this ⊢; omega
  intro w hw; simpa using this [] l w hw
theorem hashN_eq {x p j a} (h : At x j p a) (ts : List (List UInt8)) : hashN x p = oneIf (quietLine (a :: ts)) := by
  have w : ∀ (a : List UInt8) (p : UInt64), At x j p a → (match a with
      | [] => rd x p = 0
      | c :: r => rd x p = c.toUInt64 ∧ At x j (p + 1) r ∧ c ≠ 0) := by
    intro a p h
    cases a with
    | nil => exact h.nil
    | cons c r => obtain ⟨h1, h2, h3, _⟩ := h.cons; exact ⟨h1, h2, h3⟩
  unfold hashN
  rcases a with _ | ⟨c, _ | ⟨d, r⟩⟩
  · rw [show rd x p = 0 from w [] p h]; rfl
  · obtain ⟨h1, h2, _⟩ := w _ p h
    have h3 : rd x (p + 1) = 0 := w [] (p + 1) h2
    rw [h1, h3]
    have : quietLine ([c] :: ts) = false := by unfold quietLine; split <;> simp_all
    rw [this]; simp [oneIf]
  · obtain ⟨h1, h2, _⟩ := w _ p h
    obtain ⟨h3, h4, _⟩ := w (d :: r) (p + 1) h2
    have h5 := w r (p + 1 + 1) h4
    have e : p + 2 = p + 1 + 1 := by rw [UInt64.add_assoc]; rfl
    rw [h1, h3, e]
    have third : (rd x (p + 1 + 1) == 0 || rd x (p + 1 + 1) == 10) = decide (r.head? = none ∨ r.head? = some 10) := by
      cases r with
      | nil => rw [show rd x (p + 1 + 1) = 0 from h5]; rfl
      | cons f r =>
        rw [h5.1]
        have z : (f.toUInt64 == 0) = false := ne0 h5.2.2
        simp [z, is8 10 10 rfl]
    rw [third, is8 35 35 rfl, is8 110 110 rfl]
    by_cases q : c = 35 ∧ d = 110
    · obtain ⟨rfl, rfl⟩ := q
      simp [quietLine, oneIf]
    · have : quietLine ((c :: d :: r) :: ts) = false := by
        unfold quietLine; split
        · next heq => simp at heq; exact absurd ⟨heq.1.1, heq.1.2.1⟩ q
        · rfl
      rw [this]
      have : (decide (c = 35) && decide (d = 110)) = false := by simpa using q
      simp [this, oneIf]
theorem firstE_eq {x F} (hF : 101 ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (j : UInt64) (s u : Buf), Listed x F l u → j.toNat = s.length → (s ++ u).length < 2 ^ 60 → l.length < n →
    ∀ c a r, l.filter (·.1 = 101) = (c, a) :: r → ∃ j', At x j' (firstE n (s ++ u) j) a := by
  induction l with
  | nil => intro n j s u _ _ _ _ c a r h; simp at h
  | cons o l ih =>
    intro n j s u h hj hl hn c a r hf
    obtain ⟨c0, a0⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, u', rfl, hv, h'⟩ := h
    have j2 : (j + 2).toNat = (s ++ [c0.toUInt64, p]).length := by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hj]
    have e1 : bget (s ++ c0.toUInt64 :: p :: u') j = c0.toUInt64 := bget_at s _ _ rfl hj
    have e2 : bget (s ++ c0.toUInt64 :: p :: u') (j + 1) = p := bget_at (s ++ [c0.toUInt64]) _ u' (by simp) (by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hj])
    have e3 : s ++ c0.toUInt64 :: p :: u' = (s ++ [c0.toUInt64, p]) ++ u' := by simp
    simp only [firstE, if_pos (show j < bsize (s ++ c0.toUInt64 :: p :: u') by rw [lt64, size_at _ hl, hj]; simp), e1, e2, is8 101 101 rfl, decide_eq_true_eq]
    by_cases q : c0 = 101
    · subst q
      rw [if_pos rfl]
      simp at hf
      obtain ⟨⟨_, rfl⟩, _⟩ := hf
      obtain ⟨p0, z, j', a1, a2⟩ := hv hF
      exact ⟨j', at_of p0 z a1 a2⟩
    · rw [if_neg q, e3]
      rw [List.filter_cons_of_neg (by simpa using q)] at hf
      exact ih n (j + 2) _ _ h' j2 (by rw [← e3]; exact hl) (Nat.lt_of_succ_lt_succ hn) c a r hf
/-! ### The whole program -/
theorem opt_flag {x l t} (h : Listed x [69, 110, 114, 115] l t) (ht : t.length < 2 ^ 60) (hl : l.length < len' x) (c : UInt8) : flag x c.toUInt64 t = oneIf (has c l) := flagIn_eq c l (len' x) 0 [] t h rfl ht hl
/-- **`sed` prints exactly what `spec` says, and its last byte is the exit status.** For all arguments without a 0 byte, at most 255, and all files -/
theorem sed_correct (args fs : List (List UInt8)) (h : Fine args fs []) : m (block args fs []) = (spec args fs []).2 ++ [(spec args fs []).1] := by
  have ha := all_eq (f := 0xc400000000020) (w := 0x2000000000) (F := [69, 110, 114, 115]) (W := [101]) h (masked _ _ (by decide)) (masked _ _ (by decide))
  obtain ⟨hw, hfiles, _⟩ := block_at h
  rw [List.append_nil] at hfiles
  have hx := h.size
  generalize block args fs [] = x at *
  have hwl := hw.le
  have w1 : 1 ≤ (argsEnd x).toNat := by have := hwl.1; rw [show (1 : UInt64).toNat = 1 from rfl] at this; omega
  simp only [m, spec, sedOptions]
  generalize getAll (len' x) x 1 (argsEnd x) 0xc400000000020 0x2000000000 0 bnew = g at ha ⊢
  match ho : options [69, 110, 114, 115] [101] [] args with
  | none => rw [ho] at ha; have ha : g.ops = 0 := ha; rw [if_pos (by simp [ha])]; rfl
  | some (l, ops) =>
    rw [ho] at ha
    obtain ⟨h1, h2, h3, t, h4, h5⟩ := ha
    rw [List.nil_append] at h4
    have hlen := options_count _ _ _ _ _ _ ho
    have hval := values_count _ _ 101 (by decide) _ _ _ _ ho
    have hcount := h.count
    simp only [if_true, List.length_nil, Nat.zero_add] at hval hlen
    have hlx : l.length < len' x := by simp at hwl; unfold len'; omega
    have ht : t.length < 2 ^ 60 := by rw [listed_len l t h5]; unfold len' at hlx; omega
    have o1 := fun c => opt_flag h5 ht hlx c
    have n0 : (g.ops == 0) = false := beq_eq_false_iff_ne.2 h1
    have qv : ∀ (s0 : UInt64) (Q : Bool), hashN x s0 = oneIf Q → (if (has 110 l || hashN x s0 == 1) = true then (1 : UInt64) else 0) = oneIf (has 110 l || Q) := by
      intro s0 Q e; rw [e, oneIf_iff]; cases has 110 l <;> cases Q <;> rfl
    simp only [h4, show flag x 101 t = _ from o1 101, show flag x 69 t = _ from o1 69, show flag x 114 t = _ from o1 114, show flag x 110 t = _ from o1 110, oneIf_iff, n0, Bool.false_or]
    have hk : (if (has 69 l || has 114 l) = true then (1 : UInt64) else 0) = (if (has 69 l || has 114 l) = true then Kind.extended else .basic).code := by split <;> rfl
    rw [hk]
    generalize (if (has 69 l || has 114 l) = true then Kind.extended else .basic) = k
    have hfs : fs.length < len' x := by
      have : ∀ gs : List (List UInt8), gs.length ≤ (enc gs).length := by intro gs; induction gs with | nil => exact Nat.le_refl _ | cons a gs ih => rw [enc_len]; simp; omega
      have a1 := this fs; have a2 := hfiles.le; have a3 : (enc fs).length = (fs.flatMap fun f => size4 f.length ++ f).length := rfl
      simp at hwl; unfold len'; omega
    -- when the script has been read
    have finish : ∀ (y : Table) (Q : Bool) (r : Option (List Cmd)), (match r with
        | none => y.i = 0
        | some cs => y.i = 0 ∧ 65536 < (cs.map Cmd.room).sum + 4 ∨ y.i ≠ 0 ∧ y.b.length ≤ 2 ^ 57 ∧ y.t.length ≤ 2 ^ 49 ∧ Known' x y.b y.t cs) →
        (if (y.i == 0 || decide (65536 < bsize y.b + 4) || labelsThere 1152921504606846976 x y.t 0 == 0) = true then put [] 1 else go 1125899906842624 x (oneIf Q) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) 1 0 0 (dup 65536 0 (bsize y.b) y.b) y.t bnew bnew bnew [] bnew 0 0 0 0 0 0 4294967296 0 4611686018427387904) =
          (match r with
            | none => ((1, []) : UInt8 × List UInt8)
            | some cs => if !labelsOk cs ∨ 65536 < (cs.map Cmd.room).sum + 4 then (1, []) else (match fs.flatMap lines with
              | [] => (0, [])
              | w :: ws => run Q (fs.flatten.getLast? = some 10) (2 ^ 32) 0 (cs.map (·, .before)) 1 w ws ⟨[], false, [], [], false, none⟩)).2 ++
          [(match r with
            | none => ((1, []) : UInt8 × List UInt8)
            | some cs => if !labelsOk cs ∨ 65536 < (cs.map Cmd.room).sum + 4 then (1, []) else (match fs.flatMap lines with
              | [] => (0, [])
              | w :: ws => run Q (fs.flatten.getLast? = some 10) (2 ^ 32) 0 (cs.map (·, .before)) 1 w ws ⟨[], false, [], [], false, none⟩)).1] := by
      intro y Q r hy
      cases r with
      | none => have hy : y.i = 0 := hy; rw [if_pos (by simp [hy])]; rfl
      | some cs =>
        rcases hy with ⟨y1, y2⟩ | ⟨y1, y2, y3, y4, ps, y5, y6⟩
        · rw [if_pos (by simp [y1])]; simp only [if_pos (show (!labelsOk cs) = true ∨ 65536 < (cs.map Cmd.room).sum + 4 from Or.inr y2)]; rfl
        · have b1 : (bsize y.b + 4).toNat = y.b.length + 4 := by rw [add_nat _ _ (by rw [size_at _ (by omega)]; simp; omega), size_at _ (by omega)]; rfl
          have lt : labelsThere 1152921504606846976 x y.t 0 = oneIf (labelsOk cs) := by
            have len := Rows.length _ y6
            have := labelsThere_eq (ps := ps) hx (cs.map (·, .before)) y.t y6 (by omega) (cs.map (·, .before)) [] 1152921504606846976 0 [] y.t rfl rfl y6 rfl rfl (by omega)
            rw [this, labelsOk_eq]
            simp only [List.map_nil, List.map_map]
            rw [show ((fun c => c.1) ∘ fun c => (c, Range.before)) = (id : Cmd → Cmd) from rfl, List.map_id]
          have z : (oneIf (labelsOk cs) == 0) = !labelsOk cs := by cases labelsOk cs <;> rfl
          simp only [beq_eq_false_iff_ne.2 y1, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, lt64, b1, ← y4, show (65536 : UInt64).toNat = 65536 from rfl, lt, z]
          by_cases big : 65536 < y.b.length + 4
          · rw [if_pos (Or.inl big), if_pos (Or.inr big)]; rfl
          cases ok : labelsOk cs with
          | false => rw [if_pos (Or.inr (by rfl)), if_pos (Or.inl (by rfl))]; rfl
          | true =>
            rw [if_neg (by simp [big]), if_neg (by simp [big])]
            obtain ⟨r1, r2, r3, r4⟩ := filled_rows fs
            have nf := nextFile_eq fs (len' x) (argsEnd x) hfiles hfs
            have nl := nf.le
            have a2 := hfiles.le; have a3 : (enc fs).length = (fs.flatMap fun f => size4 f.length ++ f).length := rfl
            have yb : (bsize y.b).toNat = y.b.length := size_at _ (by omega)
            obtain ⟨N, hN⟩ : ∃ N, N = 65536 := ⟨_, rfl⟩
            have two : dup 65536 0 (bsize y.b) y.b = y.b ++ y.b := by
              have := dup_eq y.b N [] [] 0 (bsize y.b) rfl (by simpa using yb) (by omega) (by simp; omega)
              rw [← hN]; simpa using this
            rw [two]
            have e0 : Text bnew 0 0 [] := text_of (r := []) rfl rfl (by simp [bnew])
            have small : ∀ w ∈ lines [] ++ (filled fs).flatMap lines, w.length < 2 ^ 38 := by
              rw [lines_nil, List.nil_append, r1]
              intro w hw
              obtain ⟨f, f1, f2⟩ := List.mem_flatMap.1 hw
              have := lines_short f w f2
              have len : ∀ gs : List (List UInt8), f ∈ gs → f.length ≤ (enc gs).length := by
                intro gs; induction gs with
                | nil => intro h; cases h
                | cons g gs ih =>
                  intro h; rw [enc_len]
                  rcases List.mem_cons.1 h with rfl | h
                  · omega
                  · have := ih h; omega
              have := len fs f1
              omega
            have := go_eq (ps := ps) hx Q (fs.flatten.getLast? = some 10) 1125899906842624 [] (filled fs) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) 1 1 _ (y.b ++ y.b) y.t bnew bnew ⟨[], false, [], [], false, none⟩ bnew 0 bnew 0 0 0 0 0 0 4294967296 [] 0 4611686018427387904 rfl (Seg.none hx (by omega)) nf r4
              (by simp only [List.length_nil, show (4294967296 : UInt64).toNat = 4294967296 from rfl, if_neg (show ¬ (0 : UInt64) = 2 by decide)]; omega)
              small (by rw [r2]; simp) rfl (by simp only [List.length_nil, show (4294967296 : UInt64).toNat = 4294967296 from rfl, if_neg (show ¬ (0 : UInt64) = 2 by decide)]; omega) y6 (by omega) (Dbl.of y5 (by omega)) (by rw [List.length_append]; omega) e0 e0 (by simp) e0 (by simp) rfl (Nat.zero_le _) (fun _ => e0) (fun h => absurd rfl h)
            rw [lines_nil, List.nil_append, r1] at this
            cases hl : fs.flatMap lines with
            | nil => simpa [oneIf] using this.1 rfl hl
            | cons a r =>
              have short : ¬ tooLong ≤ a.length := by
                have := small a (by rw [lines_nil, List.nil_append, r1, hl]; exact List.mem_cons_self)
                show ¬ 2 ^ 38 ≤ a.length; omega
              have := this.2 a r (.inl ⟨rfl, hl⟩) (fun h => absurd h (by decide))
              rw [Answer, if_neg short] at this
              simpa [oneIf] using this
    cases q : has 101 l
    · cases ops with
      | nil =>
        have pe : g.ops = argsEnd x := h2.nil_eq
        rw [if_pos (by simp [oneIf, pe])]; simp [scriptsOf, q, put]
      | cons a ops =>
        obtain ⟨g1, g2, g3, g4⟩ := arg_step h2 (h3 a (by simp))
        have h0 : 0 < g.ops.toNat := Nat.pos_of_ne_zero fun r => h1 (UInt64.toNat_inj.1 r)
        have ne : (g.ops == argsEnd x) = false := by rw [beq_eq_false_iff_ne]; intro r; rw [r, lt64] at g4; omega
        rw [if_neg (by simp [ne])]
        simp only [Bool.false_eq_true, if_false, scriptsOf, q, List.head?_cons, Option.map_some, Option.bind_some]
        have hA := at_of h0 (h3 a (by simp)) g1 g2
        have la := g1.le
        have al : a.length < 2 ^ 32 := by have := hA.fuel; unfold len' at this; omega
        have r1 := script_eq (M := 2 ^ 40) (by omega) k (len' x) (a.length + 1) 0 0 g.ops a bnew bnew [] rfl (by omega) (by have : (bnew : Buf).length = 0 := rfl; omega) hA hA.fuel (by omega) (by simp [bnew]; omega) rfl
        simp only [qv _ _ (hashN_eq hA [])]
        refine finish _ _ _ ?_
        rw [readScripts, readScripts]
        cases q1 : scriptAt k (a.length + 1) 0 a with
        | none => rw [q1] at r1; exact r1
        | some cs =>
          obtain ⟨cs, rr⟩ := cs
          rw [q1] at r1
          simp only [Option.map_some, List.append_nil]
          rcases r1 with ⟨r1, r2⟩ | ⟨r1, _, r7, r2, r3, qs, u, ut, r5, r6⟩
          · exact .inl ⟨r1, by simpa [bnew] using r2⟩
          · have z : (bnew : Buf).length = 0 := rfl
            have ul : u.length = 12 * cs.length := by rw [Rows.length _ r6, List.length_map]
            exact .inr ⟨r1, by omega, by rw [ut, List.length_append]; omega, by simpa [bnew] using r2, _, r5, by rw [ut, show (bnew : Buf) ++ u = u from List.nil_append u]; simpa using r6⟩
    · rw [if_neg (by simp [oneIf])]
      simp only [if_true, scriptsOf, q, Option.bind_some, Option.getD_some]
      have hf : ∃ c a r, l.filter (·.1 = 101) = (c, a) :: r := by
        have : (l.filter (·.1 = 101)) ≠ [] := by
          intro e
          have none_ : ∀ l : List (UInt8 × List UInt8), l.filter (·.1 = 101) = [] → valueOf 101 l = none := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons o l ih =>
              intro e
              obtain ⟨b, a⟩ := o
              by_cases k : b = 101
              · rw [List.filter_cons_of_pos (by simpa using k)] at e; cases e
              · rw [List.filter_cons_of_neg (by simpa using k)] at e
                simp [valueOf, ih e, k]
          rw [has, none_ l e] at q; cases q
        cases k : l.filter (·.1 = 101) with
        | nil => exact absurd k this
        | cons o r => exact ⟨o.1, o.2, r, rfl⟩
      obtain ⟨c0, a0, r0, hf⟩ := hf
      obtain ⟨j', s1⟩ := firstE_eq (x := x) (F := [69, 110, 114, 115]) (by decide) l (len' x) 0 [] t h5 rfl (by simpa using ht) hlx c0 a0 r0 hf
      rw [List.nil_append] at s1
      have hq := hashN_eq s1 (r0.map (·.2))
      rw [show a0 :: r0.map (·.2) = (l.filter (·.1 = 101)).map (·.2) by rw [hf]; rfl] at hq
      simp only [qv _ _ hq]
      refine finish _ _ _ ?_
      have r1 := scripts_eq (by decide) hx k l (len' x) 0 [] t bnew bnew [] (2 ^ 40) h5 (by simp [bnew]) rfl (by simpa using ht) hlx (Nat.le_refl _) (by omega) (by simp [bnew]) ⟨rfl, [], rfl, rfl⟩
      cases q1 : readScripts k ((l.filter (·.1 = 101)).map (·.2)) with
      | none => rw [q1] at r1; exact r1
      | some cs => rw [q1] at r1; simpa using r1

/-! ### Examples from XCU sed, on the spec alone. Bytes: `s/a/b/` is 115 47 97 47 98 47 -/
/-- "Substitute the replacement string for instances of the BRE": the first one on each line -/
example : spec [[115, 47, 97, 47, 98, 47]] [[97, 97, 10]] [] = (0, [98, 97, 10]) := by decide +kernel
/-- `s9a9b9`: the delimiter is "any character other than backslash or newline" -/
example : spec [[115, 57, 97, 57, 98, 57]] [[97, 10]] [] = (0, [98, 10]) := by decide +kernel
/-- `G`: "Append to the pattern space a newline followed by the contents of the hold space"; that is empty at first -/
example : spec [[71]] [[97, 10]] [] = (0, [97, 10, 10]) := by decide +kernel
/-- `-n $p`: "`$` addresses the last line of input" -/
example : spec [[45, 110], [36, 112]] [[97, 10, 98, 10]] [] = (0, [98, 10]) := by decide +kernel
/-- `N`: "If no next line of input is available, the N command verb shall branch to the end of the script and quit without starting a new cycle or copying the pattern space to standard output" -/
example : spec [[78]] [[97, 10]] [] = (0, []) := by decide +kernel
/-- `$!N;P;D`: `P` writes the first line of two, `D` deletes it and starts again "without reading any new input" -/
example : spec [[36, 33, 78, 59, 80, 59, 68]] [[97, 10, 98, 10]] [] = (0, [97, 10, 98, 10]) := by decide +kernel
/-- `y/ab/ba/`: "Replace all occurrences of characters in string1 with the corresponding characters in string2" -/
example : spec [[121, 47, 97, 98, 47, 98, 97, 47]] [[97, 98, 99, 10]] [] = (0, [98, 97, 99, 10]) := by decide +kernel
/-- `s/a/x/i`: "Match using case-insensitive" -/
example : spec [[115, 47, 97, 47, 120, 47, 105]] [[65, 10]] [] = (0, [120, 10]) := by decide +kernel
/-- `1d;1,3p`: the range is from the first pattern space that matches line 1's address, and line 1 was read although the command was not reached -/
example : spec [[49, 100, 59, 49, 44, 51, 112]] [[102, 105, 114, 115, 116, 10, 115, 101, 99, 111, 110, 100, 10, 116, 104, 105, 114, 100, 10]] [] = (0, [115, 101, 99, 111, 110, 100, 10, 115, 101, 99, 111, 110, 100, 10, 116, 104, 105, 114, 100, 10, 116, 104, 105, 114, 100, 10]) := by decide +kernel
/-- `1d;1,/hir/p`: the range is from the first pattern space that matches line 1's address, and line 1 was read although the command was not reached -/
example : spec [[49, 100, 59, 49, 44, 47, 104, 105, 114, 47, 112]] [[102, 105, 114, 115, 116, 10, 115, 101, 99, 111, 110, 100, 10, 116, 104, 105, 114, 100, 10, 104, 105, 114, 10]] [] = (0, [115, 101, 99, 111, 110, 100, 10, 115, 101, 99, 111, 110, 100, 10, 116, 104, 105, 114, 100, 10, 116, 104, 105, 114, 100, 10, 104, 105, 114, 10]) := by decide +kernel
/-- `1,5d;1,/hir/p` -/
example : spec [[49, 44, 53, 100, 59, 49, 44, 47, 104, 105, 114, 47, 112]] [[97, 10, 98, 10, 99, 10, 100, 10, 101, 10, 104, 105, 114, 10, 122, 10]] [] = (0, [104, 105, 114, 10, 104, 105, 114, 10, 122, 10, 122, 10]) := by decide +kernel
/-- `-e n -e 1,2s/b/c/`: `n` has passed line 1, the range to line 2 still holds line 2 (GNU the same) -/
example : spec [[45, 101], [110], [45, 101], [49, 44, 50, 115, 47, 98, 47, 99, 47]] [[97, 10, 98, 10]] [] = (0, [97, 10, 99, 10]) := by decide +kernel
/-- `/a/s//x/`: the empty expression is the last one used -/
example : spec [[47, 97, 47, 115, 47, 47, 120, 47]] [[97, 97, 10]] [] = (0, [120, 97, 10]) := by decide +kernel
/-- `/b/!s/a/x/;//s//y/`: "the last RE used in the last command applied", not the last one written -/
example : spec [[47, 98, 47, 33, 115, 47, 97, 47, 120, 47, 59, 115, 47, 47, 121, 47]] [[97, 10]] [] = (0, [120, 10]) := by decide +kernel
/-- `:a;s/x/y/;ta`: "Branch to the : command verb bearing the label if any substitutions have been made since the most recent reading of an input line or execution of a t" -/
example : spec [[58, 97, 59, 115, 47, 120, 47, 121, 47, 59, 116, 97]] [[120, 120, 10]] [] = (0, [121, 121, 10]) := by decide +kernel
/-- `b` without a label: "branch to the end of the script" -/
example : spec [[98, 59, 100]] [[97, 10]] [] = (0, [97, 10]) := by decide +kernel
/-- an error: a label that is nowhere -/
example : spec [[98, 32, 120]] [[97, 10]] [] = (1, []) := by decide +kernel
/-- an error: `k` is no command; status above 0 and nothing written -/
example : spec [[107]] [[97, 10]] [] = (1, []) := by decide +kernel
