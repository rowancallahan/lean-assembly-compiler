-- lib: Num Say
-- uses: PatchRun PatchCtx PatchUndo
/-! ## All together -/
/-- **`patch` does what `spec` says, and its last byte is the exit status.** For all arguments without a 0 byte, at most 255, every file and every patch -/
theorem patch_correct (args : List (List UInt8)) (f inp : List UInt8) (h : Fine args [f] inp) : m (block args [f] inp) = (spec args [f] inp).2 ++ [(spec args [f] inp).1] := by
  have op := fun q => opt_eq (f := 0x63526c75736e) (w := 0x6f) (F := [110, 115, 117, 108, 82, 99]) (W := [111]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).2.1
  obtain ⟨hf, hp, _⟩ := file_at (hb.of_eq (show [f].flatMap (fun f => size4 f.length ++ f) ++ inp = size4 f.length ++ f ++ inp by simp))
  have hx := h.size
  have hw := (block_at h).1.le
  generalize block args [f] inp = x at *
  have pos : (argsEnd x + 4).toNat = (argsEnd x).toNat + 4 := add_nat _ _ (by simp; omega)
  have opo := op 111; have opu := op 117; have opn := op 110; have opl := op 108; have opR := op 82; have opc := op 99
  simp only [show UInt8.toUInt64 111 = 111 from rfl, show UInt8.toUInt64 117 = 117 from rfl, show UInt8.toUInt64 110 = 110 from rfl, show UInt8.toUInt64 108 = 108 from rfl, show UInt8.toUInt64 82 = 82 from rfl, show UInt8.toUInt64 99 = 99 from rfl] at opo opu opn opl opR opc
  delta m
  extract_lets S y r u w cc rv lf d e h0 g k
  change Right x S _ _ _ y _ at opo
  change Right x S _ _ _ _ _ at opu
  change Right x S _ _ _ _ _ at opn
  change Right x S _ _ _ _ _ at opl
  change Right x S _ _ _ _ _ at opR
  change Right x S _ _ _ _ _ at opc
  change Seg x (S + 4) d f at hf
  change Seg x d e inp at hp
  have B : (2 : UInt8) :: [] = (broken).2 ++ [(broken).1] := rfl
  rw [spec]
  match ho : options [110, 115, 117, 108, 82, 99] [111] [] args with
  | none => rw [ho] at opo; have h0 : r = 0 := opo; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at opo; rw [if_pos (by have : r = S := (ops_end opo.2.1).2 rfl; simp [this])]; rfl
  | some (l, p :: q :: ws) =>
    rw [ho] at opo; obtain ⟨k0, k1, k2, _⟩ := opo
    change r ≠ 0 at k0; change Seg x r S _ at k1
    have n1 : ¬ r = S := by rw [ops_end k1]; simp
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    have : (argEnd (len' x) x r + 1 != S) = true := by simp; rw [ops_end g3]; simp
    rw [if_neg (by simp [k0, n1]), this, Bool.true_or, if_pos rfl]; rfl
  | some (l, [p]) =>
    rw [ho] at opo opu opn opl opR opc
    have vo := opo.given; have vu := opu.flag; have vn := opn.flag; have vl := opl.flag; have vR := opR.flag
    have val := fun a (hv : valueOf 111 l = some a) => opo.value hv (by decide)
    obtain ⟨k0, k1, k2, _⟩ := opo
    change r ≠ 0 at k0; change Seg x r S _ at k1
    have n1 : ¬ r = S := by rw [ops_end k1]; simp
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 p (by simp))
    have : (argEnd (len' x) x r + 1 != S) = false := by simp [g3.nil_eq]
    rw [if_neg (by simp [k0, n1]), this, Bool.false_or]
    simp only
    cases hv : valueOf 111 l with
    | none => rw [if_pos (by simp [vo.2 hv]), if_pos (by simp)]; rfl
    | some a =>
      obtain ⟨z1, z2, j, z3, z4⟩ := val a hv
      rw [if_neg (by simpa using z1)]
      have dash : (rd x y.val != 45 || rd x (y.val + 1) != 0) = decide (a ≠ [45]) := by
        cases a with
        | nil => cases z3.nil_eq; rw [z4]; simp
        | cons c a =>
          obtain ⟨c1, c2, c3, _⟩ := z3.cons
          rw [c2]
          by_cases q : c = 45
          · subst q
            cases a with
            | nil => rw [c3.nil_eq, z4]; simp
            | cons b a =>
              obtain ⟨b1, b2, _⟩ := c3.cons
              have : ¬ b.toUInt64 = 0 := fun r => z2 (by rw [(u64_eq b 0).1 r]; simp)
              rw [b2]; simp [this]
          · have : ¬ c.toUInt64 = 45 := fun r => q ((u64_eq c 45).1 r)
            simp [q, this]
      rw [dash]
      simp only [decide_eq_true_eq]
      by_cases q1 : a ≠ [45]
      · rw [if_pos q1, if_pos (.inl (by simpa using q1))]; rfl
      rw [if_neg q1]
      have hu : u = if has 117 l then 1 else 0 := vu
      have hn : w = if has 110 l then 1 else 0 := vn
      have hll : (lf == 1) = has 108 l := by
        have : lf = if has 108 l then 1 else 0 := vl
        rw [this]; cases has 108 l <;> rfl
      have hrv : rv = if has 82 l then 1 else 0 := vR
      have hr1 : (rv == 1) = has 82 l := by rw [hrv]; cases has 82 l <;> rfl
      have hr0 : (rv == 0) = !has 82 l := by rw [hrv]; cases has 82 l <;> rfl
      have vc := opc.flag
      have hcc : cc = if has 99 l then 1 else 0 := vc
      have uw : (decide (u + w + cc > 1)) = decide (has 117 l = true ∧ has 110 l = true ∨ has 117 l = true ∧ has 99 l = true ∨ has 110 l = true ∧ has 99 l = true) := by
        rw [hu, hn, hcc]; cases has 117 l <;> cases has 110 l <;> cases has 99 l <;> rfl
      have uwp : (u + w + cc > 1) ↔ (has 117 l = true ∧ has 110 l = true ∨ has 117 l = true ∧ has 99 l = true ∨ has 110 l = true ∧ has 99 l = true) := decide_eq_decide.1 uw
      simp only [uwp]
      have a1 : a = [45] := by simpa using q1
      subst a1
      by_cases q2 : has 117 l = true ∧ has 110 l = true ∨ has 117 l = true ∧ has 99 l = true ∨ has 110 l = true ∧ has 99 l = true
      · rw [if_pos q2, if_pos (.inr q2)]; rfl
      rw [if_neg q2, if_neg (show ¬ (some [45] ≠ some ([45] : List UInt8) ∨ has 117 l = true ∧ has 110 l = true ∨ has 117 l = true ∧ has 99 l = true ∨ has 110 l = true ∧ has 99 l = true) by
        rintro (r | r); exact r rfl; exact q2 r), anyForm, eq_end hp]
      simp only [decide_eq_true_eq, List.getD_cons_zero]
      by_cases q3 : inp = []
      · rw [if_pos q3, if_pos q3, copy_all hf]; rfl
      rw [if_neg q3, if_neg q3]
      obtain ⟨t, b, ht⟩ : ∃ t b, inp = t ++ [b] := ⟨_, _, (List.dropLast_concat_getLast q3).symm⟩
      have lst : (rd x (e - 1) != 10) = decide (inp.getLast? ≠ some 10) := by
        rw [(hp.of_eq ht).snoc.2.1, ht, List.getLast?_concat]
        by_cases q : b = 10
        · subst q; rfl
        · have : ¬ b.toUInt64 = 10 := fun r => q ((u64_eq b 10).1 r)
          simp [q, this]
      rw [lst]; simp only [decide_eq_true_eq]
      by_cases q4 : inp.getLast? ≠ some 10
      · rw [if_pos q4, if_pos q4]; rfl
      rw [if_neg q4, if_neg q4]
      have l1 := hf.le; have l2 := hp.le
      have pos0 : 0 < d.toNat := by
        have : (argsEnd x + 4).toNat = (argsEnd x).toNat + 4 := pos
        have := hf.le; show 0 < d.toNat; have : (S + 4).toNat = (argsEnd x).toNat + 4 := pos; omega
      have uwc : (u == 1 || w == 1) = decide (has 117 l = true ∨ has 110 l = true) := by rw [hu, hn]; cases has 117 l <;> cases has 110 l <;> rfl
      have cx := context_eq (x := x) (e := e) (has 82 l) hr1 hr0 (len' x) d inp hp pos0 (by unfold len'; omega)
      have no : (if has 117 l = true ∨ has 110 l = true then none else firstContext (has 82 l) (joined (cuts inp))) = none →
          (if (u == 1 || w == 1) = true then e else context (len' x) x d e rv) = e := by
        intro h
        rw [uwc]; simp only [decide_eq_true_eq]
        by_cases q : has 117 l = true ∨ has 110 l = true
        · rw [if_pos q]
        rw [if_neg q] at h ⊢
        rcases cx with ⟨_, c2⟩ | ⟨Q, c1, _⟩
        · exact c2
        · rw [c1] at h; cases h
      cases hc : (if has 117 l = true ∨ has 110 l = true then none else firstContext (has 82 l) (joined (cuts inp))) with
      | some t =>
        have q : ¬ (has 117 l = true ∨ has 110 l = true) := fun q => by rw [if_pos q] at hc; cases hc
        rw [if_neg q] at hc
        rcases cx with ⟨c1, _⟩ | ⟨Q, c1, c2, c3, c4, c5, c6⟩
        · rw [c1] at hc; cases hc
        rw [c1] at hc; cases hc
        have h0v : h0 = context (len' x) x d e rv := by
          show (if (u == 1 || w == 1) = true then e else context (len' x) x d e rv) = _
          rw [uwc]; simp only [decide_eq_true_eq, if_neg q]
        rw [h0v]
        generalize context (len' x) x d e rv = z at *
        rw [if_pos (by simpa using c2)]
        have w1 : (if has 82 l = true then 43 else 45 : UInt8) = 43 ∨ (if has 82 l = true then 43 else 45 : UInt8) = 45 := by cases has 82 l <;> decide
        have w2 : (if has 82 l = true then 45 else 43 : UInt8) = 43 ∨ (if has 82 l = true then 45 else 43 : UInt8) = 45 := by cases has 82 l <;> decide
        have same : (if z < z then z else z) = z := by split <;> rfl
        have cc0 := cuts_count f
        have := ctx_eq (x := x) (d := d) (e := e) (lf := lf) (rv := rv) (has 108 l) (has 82 l) hll hr1 (len' x) (S + 4) z z 0 0 0 z z [] f Q [] [] 1 (inp.length + 1)
          ⟨rfl, c6 _ w1⟩ ⟨rfl, c6 _ w2⟩ (by rw [same]; exact c3) hf (by rw [same]; exact c4) (by show 0 < (argsEnd x + 4).toNat; omega) (Nat.le_refl _) (Nat.le_refl _)
          (by simp [cSize]; unfold len'; omega) (by simp [cSize]; omega) (by simp; omega) (by decide) (by omega)
        rw [this]
        rfl
      | none =>
        rw [show h0 = e from no hc]
        simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
        have cc1 : (cc == 1) = has 99 l := by rw [hcc]; cases has 99 l <;> rfl
        rw [cc1]
        by_cases q5 : has 99 l = true
        · rw [if_pos q5, if_pos q5]; rfl
        rw [if_neg q5, if_neg q5, patched, if_neg q3, if_neg q4]
        have pos' : (S + 4).toNat = (argsEnd x).toNat + 4 := pos
        have hu' : ((1 - w) == 1) = !has 110 l := by rw [hn]; cases has 110 l <;> rfl
        have hn' : ((1 - u) == 1) = !has 117 l := by rw [hu]; cases has 117 l <;> rfl
        have st := start_eq (x := x) (e := e) _ _ (has 82 l) hr1 hr0 hu' hn' (len' x) d inp hp (by omega) (by unfold len'; omega)
        change (_ ∧ k = 0) ∨ ∃ b Q, _ ∧ k ≠ 0 ∧ (k == 1) = b ∧ Seg x g.p e Q ∧ 0 < g.p.toNat ∧ _ at st
        rcases st with ⟨s1, s2⟩ | ⟨b, Q, s1, s2, s3, s4, s5, s6⟩
        · rw [s1, s2]; rfl
        · rw [s1, if_neg (by simpa using s2)]
          have := cuts_count f
          exact run_eq b (has 108 l) (has 82 l) s3 hll hr1 hr0 (len' x) (S + 4) g.p 0 0 0 0 [] Q f false s4 hf s5 (by show 0 < (argsEnd x + 4).toNat; omega) (by unfold len'; omega) (by simp; omega) (by simp; omega) rfl
/-- **patch (a, diff a b) = b, for the programs** (diff without -b). `out` and `status` are what tools/diff.lean gives for `args`, `f` and `g` (this is `diff_correct`); then tools/patch.lean, with `-o -` and without `-n` and `-u`, gives `g` and status 0 -/
theorem patch_undoes_diff (args args' : List (List UInt8)) (f g out : List UInt8) (status : UInt8) (form : Form) (p q name : List UInt8) (l : List (UInt8 × List UInt8)) (h : Does args f g out status) (ha : asked args = some (form, false, p, q)) (hform : form = .normal ∨ ∃ c, form = .unified c) (hp : 10 ∉ p) (hq : 10 ∉ q)
    (hg : g.length ≤ 2 ^ 40) (h' : Fine args' [f] out) (ho : options [110, 115, 117, 108, 82, 99] [111] [] args' = some (l, [name])) (hv : valueOf 111 l = some [45]) (hu : has 117 l = false) (hn : has 110 l = false) (hll : has 108 l = false) (hR : has 82 l = false) (hc : has 99 l = false) : m (block args' [f] out) = g ++ [0] := by
  have hf : f.length ≤ 2 ^ 40 := by have := h'.size; simp [block] at this; omega
  rw [patch_correct args' f out h', spec, ho]
  simp only [hu, hn, hll, hR, hc, hv]
  rw [if_neg (by simp)]
  have := patch_of_diff args f g out status form p q h ha hform hp hq hf hg
  simp only [Bool.not_false, List.getD_cons_zero, this]
/-- there are such arguments: `diff -u a b` and `patch -o - a` -/
theorem diff_args : options [97, 100, 113, 117, 101, 102, 99, 98] [85, 67] [] [text "-u", text "a", text "b"] = some ([(117, [])], [text "a", text "b"]) := by
  rw [show text "-u" = [45, 117] by decide, show text "a" = [97] by decide, show text "b" = [98] by decide]; simp [options, add]
example : (asked [text "-u", text "a", text "b"]).map (·.2) = some (false, text "a", text "b") := by rw [asked, diff_args]; rfl
theorem patch_args : options [110, 115, 117, 108, 82, 99] [111] [] [text "-o", text "-", text "a"] = some ([(111, [45])], [text "a"]) := by
  rw [show text "-o" = [45, 111] by decide, show text "a" = [97] by decide, show text "-" = [45] by decide]; simp [options, add]
example : valueOf 111 [(111, [45])] = some [45] ∧ has 117 [(111, [45])] = false ∧ has 110 [(111, [45])] = false ∧ has 108 [(111, [45])] = false ∧ has 82 [(111, [45])] = false ∧ has 99 [(111, [45])] = false := by decide
/-- **what is required of a piece of a context patch** (part of `spec`, so of `patch_correct`): if both blocks are written, the same lines stay in both, and every `!` of one has its place in the other. Otherwise the patch is broken: status 2, nothing written -/
theorem patch_piece_agrees {back : Bool} {L rest : List Line} {p : CPiece} (h : readPiece back L = some (p, rest)) : Agree p.own p.other := piece_agrees h
