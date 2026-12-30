-- uses: SedRun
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
    simp only [h4, show flag x 101 t = _ from o1 101, show flag x 69 t = _ from o1 69, show flag x 114 t = _ from o1 114, show flag x 110 t = _ from o1 110, oneIf_iff, n0, Bool.false_or]
    have hk : (if (has 69 l || has 114 l) = true then (1 : UInt64) else 0) = (if (has 69 l || has 114 l) = true then Kind.extended else .basic).code := by split <;> rfl
    rw [hk]
    generalize (if (has 69 l || has 114 l) = true then Kind.extended else .basic) = k
    have hfs : fs.length < len' x := by
      have : ∀ gs : List (List UInt8), gs.length ≤ (enc gs).length := by intro gs; induction gs with | nil => exact Nat.le_refl _ | cons a gs ih => rw [enc_len]; simp; omega
      have a1 := this fs; have a2 := hfiles.le; have a3 : (enc fs).length = (fs.flatMap fun f => size4 f.length ++ f).length := rfl
      simp at hwl; unfold len'; omega
    -- when the script has been read
    have finish : ∀ (y : Table) (r : Option (List Cmd)), (match r with
        | none => y.i = 0
        | some cs => y.i = 0 ∧ 65536 < (cs.map Cmd.room).sum + 4 ∨ y.i ≠ 0 ∧ y.b.length ≤ 2 ^ 57 ∧ y.t.length ≤ 2 ^ 49 ∧ Known' x y.b y.t cs) →
        (if (y.i == 0 || decide (65536 < bsize y.b + 4)) = true then put [] 1 else go (len' x) x (oneIf (has 110 l)) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) 1 0 (dup 65536 0 (bsize y.b) y.b) y.t bnew bnew []) =
          (match r with
            | none => ((1, []) : UInt8 × List UInt8)
            | some cs => if 65536 < (cs.map Cmd.room).sum + 4 then (1, []) else run (has 110 l) (fs.flatten.getLast? = some 10) (cs.map (·, .before)) 1 (fs.flatMap lines) ⟨[], false⟩).2 ++
          [(match r with
            | none => ((1, []) : UInt8 × List UInt8)
            | some cs => if 65536 < (cs.map Cmd.room).sum + 4 then (1, []) else run (has 110 l) (fs.flatten.getLast? = some 10) (cs.map (·, .before)) 1 (fs.flatMap lines) ⟨[], false⟩).1] := by
      intro y r hy
      cases r with
      | none => have hy : y.i = 0 := hy; rw [if_pos (by simp [hy])]; rfl
      | some cs =>
        rcases hy with ⟨y1, y2⟩ | ⟨y1, y2, y3, y4, ps, y5, y6⟩
        · rw [if_pos (by simp [y1])]; simp only [if_pos y2]; rfl
        · have b1 : (bsize y.b + 4).toNat = y.b.length + 4 := by rw [add_nat _ _ (by rw [size_at _ (by omega)]; simp; omega), size_at _ (by omega)]; rfl
          simp only [beq_eq_false_iff_ne.2 y1, Bool.false_or, decide_eq_true_eq, lt64, b1, ← y4, show (65536 : UInt64).toNat = 65536 from rfl]
          by_cases big : 65536 < y.b.length + 4
          · rw [if_pos big, if_pos big]; rfl
          · rw [if_neg big, if_neg big]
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
            have := go_eq (has 110 l) (fs.flatten.getLast? = some 10) (len' x) [] (filled fs) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) (nextFile (len' x) x (argsEnd x)) 1 1 _ (y.b ++ y.b) y.t bnew bnew ⟨[], false⟩ (Seg.none hx (by omega)) nf r4 (by unfold len'; simp; omega) (by rw [r2]; simp) rfl (by simp; omega) y6 (by omega) (Dbl.of y5 (by omega)) (by rw [List.length_append]; omega) e0 e0
            rw [r1] at this
            simpa [lines_nil, oneIf] using this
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
        have r1 := script_eq (M := 2 ^ 40) (by omega) k (len' x) (a.length + 1) g.ops a bnew bnew [] [] hA hA.fuel (by omega) (by simp [bnew]; omega) rfl rfl
        refine finish _ _ ?_
        rw [readScripts, readScripts]
        cases q1 : scriptAt k (a.length + 1) a with
        | none => rw [q1] at r1; exact r1
        | some cs =>
          rw [q1] at r1
          simp only [Option.map_some, List.append_nil]
          rcases r1 with ⟨r1, r2⟩ | ⟨r1, r2, r3, r4, qs, r5, r6⟩
          · exact .inl ⟨r1, by simpa [bnew] using r2⟩
          · exact .inr ⟨r1, by omega, by have : (bnew : Buf).length = 0 := rfl; omega, by simpa [bnew] using r2, _, r5, r6⟩
    · rw [if_neg (by simp [oneIf])]
      simp only [if_true, scriptsOf, q, Option.bind_some]
      refine finish _ _ ?_
      have r1 := scripts_eq (by decide) hx k l (len' x) 0 [] t bnew bnew [] (2 ^ 40) h5 (by simp [bnew]) rfl (by simpa using ht) hlx (Nat.le_refl _) (by omega) (by simp [bnew]) ⟨rfl, [], rfl, rfl⟩
      cases q1 : readScripts k ((l.filter (·.1 = 101)).map (·.2)) with
      | none => rw [q1] at r1; exact r1
      | some cs => rw [q1] at r1; simpa using r1
