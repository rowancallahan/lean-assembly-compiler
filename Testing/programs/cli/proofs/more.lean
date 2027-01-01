-- uses: Text Files Opts
/-! XCU more, standard output not a terminal: "all input files shall be copied to standard output in their entirety, without
modification, except as specified for the -s option". -s: "consecutive empty lines shall be squeezed into one". -/
/-- `s`: 0 inside a line, 1 at its start, 2 behind an empty line. 10 is the newline -/
def squeeze : Nat → List UInt8 → List UInt8
  | _, [] => []
  | s, c :: l => if c = 10 then (if s = 2 then squeeze 2 l else c :: squeeze (s + 1) l) else c :: squeeze 0 l
/-- `-c -e -i -u`, `-n`, `-p`, `-t` are taken and change nothing; 115 is `s`. `files`: the operands, or stdin -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match only (options [99, 101, 105, 115, 117] [110, 112, 116] [] args) with
  | none => (1, [])
  | some l => (0, if has 115 l then squeeze 1 files.flatten else files.flatten)
def shown (q : Bool) (s : Nat) (l : List UInt8) : List UInt8 := if q then squeeze s l else l
def sized (fs : List (List UInt8)) : List UInt8 := fs.flatMap (fun f => size4 f.length ++ f)
theorem go_eq (q : UInt64) (x : List UInt8) (fs : List (List UInt8)) : ∀ (l : List UInt8) (n : Nat) (i j S : UInt64) (s : Nat) (o : List UInt8), Seg x i j l → Seg x j (len x) (sized fs) → S.toNat = s → s ≤ 2 →
    l.length + (sized fs).length < n → go n x i j S q o = o ++ shown (q != 0) s (l ++ fs.flatten) := by
  induction fs with
  | nil =>
    intro l
    induction l with
    | nil =>
      intro n i j S s o h h' _ _ hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
      rw [go, if_neg h.nil, if_neg (Seg.nil h')]; simp [shown, squeeze]
    | cons c l ih =>
      intro n i j S s o h h' hS hs hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      exact step q x [] c l n i j S s o g1 g2 (fun S' s' o' a b => ih n (i + 1) j S' s' o' g3 h' a b (by simpa using Nat.lt_of_succ_lt_succ (by simpa [Nat.add_right_comm] using hn))) hS hs
  | cons f fs ihf =>
    intro l
    induction l with
    | nil =>
      intro n i j S s o h h' hS hs hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
      obtain ⟨h1, h2, h3⟩ := file_at (f := f) (l := sized fs) (h'.of_eq (by simp [sized]))
      have len4 : (sized (f :: fs)).length = 4 + f.length + (sized fs).length := by simp [sized, size4]; omega
      rw [go, if_neg h.nil, if_pos h3, ihf f n _ _ S s o h1 h2 hS hs (by simp [len4] at hn; omega)]; simp
    | cons c l ih =>
      intro n i j S s o h h' hS hs hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      exact step q x (f :: fs) c l n i j S s o g1 g2 (fun S' s' o' a b => ih n (i + 1) j S' s' o' g3 h' a b (by simp only [List.length_cons] at hn; omega)) hS hs
where
  /-- one byte -/
  step (q : UInt64) (x : List UInt8) (fs : List (List UInt8)) (c : UInt8) (l : List UInt8) (n : Nat) (i j S : UInt64) (s : Nat) (o : List UInt8) (g1 : i < j) (g2 : rd x i = c.toUInt64)
      (next : ∀ (S' : UInt64) (s' : Nat) (o' : List UInt8), S'.toNat = s' → s' ≤ 2 → go n x (i + 1) j S' q o' = o' ++ shown (q != 0) s' (l ++ fs.flatten))
      (hS : S.toNat = s) (hs : s ≤ 2) : go (n + 1) x i j S q o = o ++ shown (q != 0) s (c :: l ++ fs.flatten) := by
    have e10 : (c.toUInt64 == 10) = decide (c = 10) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eqn _ _ (by decide)]; rfl
    have n10 : (c.toUInt64 != 10) = !decide (c = 10) := by rw [bne, e10]
    have e2 : (S == 2) = decide (s = 2) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hS]; rfl
    have e0 : (S == 0) = decide (s = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hS]; rfl
    have pc : put o c.toUInt64 = o ++ [c] := by simp [put]
    rw [go, if_pos g1]
    simp only [g2, e10, n10, e2, e0, pc, List.cons_append]
    by_cases h10 : c = 10
    · by_cases q0 : q = 0
      · have qf : (q != 0) = false := by simp [q0]
        simp only [qf, h10, decide_true, Bool.false_and, Bool.not_true, Bool.false_eq_true, if_false, decide_eq_true_eq]
        rw [next _ (if s = 0 then 1 else 2) _ (by split <;> rfl) (by split <;> omega), qf]
        simp [shown]
      · have qt : (q != 0) = true := by simpa using q0
        by_cases s2 : s = 2
        · simp only [qt, h10, s2, decide_true, Bool.and_self, if_true]
          rw [next 2 2 o rfl (by omega), qt]; simp [shown, squeeze]
        · simp only [qt, h10, s2, decide_true, decide_false, Bool.and_false, Bool.not_true, Bool.false_eq_true, if_false, decide_eq_true_eq]
          rw [next _ (s + 1) _ (by
            by_cases s0 : s = 0
            · rw [if_pos s0, s0]; rfl
            · rw [if_neg s0, show s = 1 by omega]; rfl) (by omega), qt]
          simp [shown, squeeze, s2]
    · simp only [h10, decide_false, Bool.and_false, Bool.false_and, Bool.not_false, Bool.false_eq_true, if_false, if_true]
      rw [next 0 0 _ rfl (by omega)]
      cases hq : (q != 0) <;> simp [shown, squeeze, h10]
/-- `files` are what the operands name, `-` and no operand being stdin (the launcher) -/
theorem more_correct (args fs : List (List UInt8)) (h : Fine args fs []) : m (block args fs []) = (spec args fs []).1 :: (spec args fs []).2 := by
  have op := fun q => opt_eq (f := 0x7573696563) (w := 0x74706e) (F := [99, 101, 105, 115, 117]) (W := [110, 112, 116]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  obtain ⟨h1, h2, _⟩ := block_at h
  generalize block args fs [] = x at *
  have h2 := h2.of_eq (List.append_nil _)
  rw [m, spec]
  rcases (op 0).start h1 (by decide) with ⟨l, ho, e⟩ | ⟨e, ho⟩
  · rw [ho] at op
    have e : (optOf x 0x7573696563 0x74706e 0).ops = argsEnd x := e
    have fl := (op 115).given
    simp only [show UInt8.toUInt64 115 = 115 from rfl] at fl
    simp only [e, bne_self_eq_false, Bool.false_eq_true, if_false, ho, show only (some (l, ([] : List (List UInt8)))) = some l from rfl]
    have hl : ∀ a : List (List UInt8), a.length ≤ (sized a).length := by
      intro a; induction a with
      | nil => simp [sized]
      | cons f a ih => simp [sized, size4] at ih ⊢; omega
    have bound : (sized fs).length < 1099511627776 := by have := h2.le; unfold sized; omega
    have q : ((optOf x 0x7573696563 0x74706e 115).val != 0) = has 115 l := by
      cases v : valueOf 115 l with
      | none => rw [fl.2 v]; simp [has, v]
      | some a => simp only [has, v, Option.isSome_some, bne_iff_ne, ne_eq]; exact fun z => by rw [fl.1 z] at v; cases v
    have z : Seg x (argsEnd x) (argsEnd x) [] := Seg.none (by have := h2.le; omega) (by have := h2.le; omega)
    rw [go_eq _ x fs [] 1099511627776 _ _ 1 1 _ z (h2.of_eq (by simp [sized])) rfl (by omega) (by simpa using bound), q]
    cases has 115 l <;> simp [shown, put]
  · have e : ((optOf x 0x7573696563 0x74706e 0).ops != argsEnd x) = true := e
    rw [if_pos e, ho]; rfl
