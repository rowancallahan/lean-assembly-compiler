-- uses: RunProof
/-! ### Lines and files -/
/-- a new text from the input; what waits is tidied up first -/
theorem loadR_eq {c s st x i j w} (S : State c s st) (h : Seg x i j w) : Sim c (loadR x i j s) (.ok (w, st)) (fun s' k p q w => k = 4 ∧ Str s'.h p q w ∧ Live s' p q) := by
  have e : (Except.ok (w, st) : Except Reason (Bytes × Awk)) = (Except.ok ((), st) : Except Reason (Unit × Awk)).bind fun (_, st) => .ok (w, st) := rfl
  rw [loadR, e]; dsimp only
  refine Sim.step (tidyUp_eq S) fun _ st1 _ _ S1 _ => ?_
  generalize tidyUp s = r at S1 ⊢
  have L := S1.laid; have sz := h.size; have l1 := h.le; have hs := L.hsize; have tp := L.top
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hn, hasRoom_eq L, sz]
  by_cases rm : r.s.p + w.length < (r.s.at 1).toNat
  rotate_left
  · rw [if_pos (by simpa using rm)]; exact Sim.full _
  rw [if_neg (by simpa using rm), bget_at' r.s 0 0 rfl]
  unfold Mem.p at rm
  have q1 : (r.s.at 0 + (j - i)).toNat = (r.s.at 0).toNat + w.length := by rw [add_nat _ _ (by omega), sz]
  obtain ⟨r1, r2⟩ := loadAt_eq w n i j (r.s.at 0) r.s.h h (by omega) L.short (by omega) _ q1
  rcases S1.text r2 r1 (by omega) with t | t | ⟨_, t2, _, _, t3⟩
  · cases t
  · cases t
  · exact .inr (.inr ⟨rfl, t2, rfl, t3⟩)
theorem count_names : ownVars[1]? = some (txt "NR") ∧ ownVars[2]? = some (txt "FNR") ∧ ownVars[7]? = some (txt "FILENAME") := by decide
/-- one more in a variable -/
theorem count1_eq {c s st k x} (S : State c s st) (h : c.names[k.toNat]? = some x) : Sim c (count1 s k) ((((getVar x st).bind fun (y, st) => lift (y.toNum false) st).bind fun (m, st) => lift (compute .add m 1) st).bind fun (n, st) => setVar x (.num n) st) (fun _ _ _ _ _ => True) := by
  rw [count1]; dsimp only
  have p := placeNum_eq (j := 0) (k := 1) (l := .var x) S ⟨rfl, h⟩
  have e : ((((getVar x st).bind fun (y, st) => lift (y.toNum false) st).bind fun (m, st) => lift (compute .add m 1) st).bind fun (n, st) => setVar x (.num n) st) =
      (((Left.var x).get st).bind fun (y, st) => lift (y.toNum false) st).bind fun (m, st) => (lift (compute .add m 1) st).bind fun (n, st) => setVar x (.num n) st := by
    show _ = ((getVar x st).bind _).bind _
    cases (getVar x st).bind fun (y, st) => lift (y.toNum false) st <;> rfl
  rw [e]
  refine Sim.step p fun m st1 _ _ S1 ⟨_, _, hm⟩ => ?_
  refine Sim.step (calcR_eq S1 .add hm (b := 1) (y := 1) ⟨by decide, by decide⟩ : Sim c (calcR _ 0 _ _) _ _) fun n st2 _ _ S2 ⟨_, _, hn⟩ => ?_
  exact (setV_eq S2 h (y := .num n) ⟨rfl, hn⟩).mono fun _ _ => trivial
def bump (x : Bytes) (st : Awk) : Except Reason (Unit × Awk) := (((getVar x st).bind fun (y, st) => lift (y.toNum false) st).bind fun (m, st) => lift (compute .add m 1) st).bind fun (n, st) => setVar x (.num n) st
/-- the next line -/
theorem nextR_eq {c s st x i j w} (S : State c s st) (h : Seg x i j w) : Sim c (nextR x i j s) ((setLine (.field w) st).bind fun (_, st) => (bump (txt "NR") st).bind fun (_, st) => bump (txt "FNR") st) (fun _ _ _ _ _ => True) := by
  have e : ((setLine (.field w) st).bind fun (_, st) => (bump (txt "NR") st).bind fun (_, st) => bump (txt "FNR") st) =
      (Except.ok (w, st) : Except Reason (Bytes × Awk)).bind fun (w, st) => (setLine (.field w) st).bind fun (_, st) => (bump (txt "NR") st).bind fun (_, st) => bump (txt "FNR") st := rfl
  rw [nextR, e]; dsimp only
  refine Sim.step (loadR_eq S h) fun w st1 _ _ S1 ⟨_, h1, h2⟩ => ?_
  refine Sim.step (lineR_eq (a := .field w) S1 ⟨rfl, rfl⟩ h1 h2) fun _ st2 _ _ S2 _ => ?_
  refine Sim.step (count1_eq S2 (x := txt "NR") (by rw [S2.laid.names12 (by decide)]; exact count_names.1)) fun _ st3 _ _ S3 _ => ?_
  exact count1_eq S3 (x := txt "FNR") (by rw [S3.laid.names12 (by decide)]; exact count_names.2.1)
theorem bump_then (x : Bytes) (f : Unit → M α) (st : Awk) : ((do setVar x (.num (← lift (compute .add (← lift ((← getVar x).toNum false)) 1))); f ()) : M α) st = (bump x st).bind fun (_, st) => f () st := by
  unfold bump
  show (getVar x st).bind _ = _
  cases getVar x st with
  | error => rfl
  | ok p =>
    obtain ⟨y, st⟩ := p; show (lift (y.toNum false) st).bind _ = Except.bind (Except.bind (Except.bind (lift (y.toNum false) st) _) _) _
    cases lift (y.toNum false) st with
    | error => rfl
    | ok p =>
      obtain ⟨m, st⟩ := p; show (lift (compute .add m 1) st).bind _ = Except.bind (Except.bind (lift (compute .add m 1) st) _) _
      cases lift (compute .add m 1) st with
      | error => rfl
      | ok p => rfl
theorem runLines_cons (n : Nat) (rs : List Rule) (w : Bytes) (ws : List Bytes) (st : Awk) : runLines n rs (w :: ws) st =
    ((setLine (.field w) st).bind fun (_, st) => (bump (txt "NR") st).bind fun (_, st) => bump (txt "FNR") st).bind fun (_, st) => (runLine' n 0 rs st).bind fun (f, st) => match f with | .exit => .ok (.exit, st) | f => runLines n rs ws st := by
  rw [runLines.eq_def]; dsimp only
  show (setLine (.field w) st).bind _ = Except.bind (Except.bind (setLine (.field w) st) _) _
  cases setLine (.field w) st with
  | error => rfl
  | ok p =>
    obtain ⟨_, st⟩ := p
    simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
    refine (bump_then (txt "NR") (fun _ => _) st).trans ?_
    show _ = Except.bind (Except.bind (bump (txt "NR") st) _) _
    cases bump (txt "NR") st with
    | error => rfl
    | ok p =>
      obtain ⟨_, st⟩ := p
      refine (bump_then (txt "FNR") (fun _ => _) st).trans ?_
      show _ = Except.bind (bump (txt "FNR") st) _
      cases bump (txt "FNR") st with
      | error => rfl
      | ok p =>
        obtain ⟨_, st⟩ := p; show (runLine' n 0 rs st).bind _ = (runLine' n 0 rs st).bind _
        cases runLine' n 0 rs st with
        | error => rfl
        | ok p => obtain ⟨f, st⟩ := p; cases f <;> rfl
section
variable {c : Ctx} {rs : List Rule} {l : Buf} (R : Rules' c rs l)
include R
theorem lineLoop_eq (x : List UInt8) (f : Bytes) : ∀ (n : Nat) (i e : UInt64) (s : Mem) (st : Awk), Seg x i e f → f.length < n → State c s st →
    Sim c (lineLoop n x i e c.t l s) (runLines maxSteps rs (lines f) st) (fun _ k _ _ f => k = f.code) := by
  have few := few_rules R
  induction f using byLines with
  | nil =>
    intro n i e s st h hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [lineLoop, if_pos (by simpa using h.nil)]; exact Sim.ok rfl S rfl
  | more f ne ih =>
    intro n i e s st h hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨a, b, h1, _, h3, h4, h5, _⟩ := line_step h ne
    rw [lineLoop, if_neg (by simpa using h.pos ne), h1, runLines_cons]; dsimp only
    refine Sim.step (nextR_eq S h4) fun _ st1 _ _ S1 _ => ?_
    refine (ruleLoop_eq R rs _ 0 0 _ _ rfl rfl (Nat.zero_le _) (by omega) S1).flow (fun _ _ _ => rfl) fun f st2 _ _ S2 => ?_
    exact ih b h3 n _ e _ _ h5 (by omega) S2
/-- a file begins -/
theorem fileR_eq {s st x i j w} (S : State c s st) (h : Seg x i j w) : Sim c (fileR x i j s) ((setVar (txt "FILENAME") (.field w) st).bind fun (_, st) => setVar (txt "FNR") (.num 0) st) (fun _ _ _ _ _ => True) := by
  have sv : ∀ {s st i} (S : State c s st) (x : Bytes) y, c.names[i]? = some x → i < 12 → x ≠ txt "NF" → setVar x y st = .ok ((), { st with vars := store st.vars x y }) := by
    intro s st i S x y hi i12 nx
    show (if x = txt "NF" then _ else (do if (look (← get).arrays x).isSome then stop .program else modify fun s => { s with vars := store s.vars x y }) : M Unit) st = _
    rw [if_neg nx]
    show (if (look st.arrays x).isSome then stop .program else modify fun s => { s with vars := store s.vars x y } : M Unit) st = _
    rw [S.plain hi i12]; rfl
  have e : ((setVar (txt "FILENAME") (.field w) st).bind fun (_, st) => setVar (txt "FNR") (.num 0) st) =
      (Except.ok (w, st) : Except Reason (Bytes × Awk)).bind fun (w, st) => (setVar (txt "FILENAME") (.field w) st).bind fun (_, st) => setVar (txt "FNR") (.num 0) st := rfl
  rw [fileR, e]; dsimp only
  refine Sim.step (loadR_eq S h) fun w st1 _ _ S1 ⟨_, h1, h2⟩ => ?_
  obtain ⟨S2, _⟩ := S1.setv (i := 7) (x := txt "FILENAME") (y := .field w) (by rw [S1.laid.names12 (by decide)]; exact count_names.2.2) (by decide) ⟨rfl, h1, h2⟩ (not5 S1 (x := txt "FILENAME") (by rw [S1.laid.names12 (by decide)]; exact count_names.2.2) (by decide) (by decide))
  obtain ⟨S3, _⟩ := S2.setv (i := 2) (x := txt "FNR") (y := .num 0) (k := 2) (a := 0) (b := 0) (by rw [S1.laid.names12 (by decide)]; exact count_names.2.1) (by decide) ⟨rfl, by decide, by decide⟩ (not5 S2 (x := txt "FNR") (by rw [S1.laid.names12 (by decide)]; exact count_names.2.1) (by decide) (by decide))
  dsimp only
  rw [sv (i := 7) S1 _ _ (by rw [S1.laid.names12 (by decide)]; exact count_names.2.2) (by decide) (by decide)]; dsimp only [Except.bind]; rw [sv (i := 2) S2 _ _ (by rw [S1.laid.names12 (by decide)]; exact count_names.2.1) (by decide) (by decide)]
  exact Sim.ok rfl S3 trivial
omit R in
theorem runFiles_cons (n : Nat) (name f : Bytes) (fs : List (Bytes × Bytes)) (st : Awk) : runFiles n rs ((name, f) :: fs) st =
    ((setVar (txt "FILENAME") (.field name) st).bind fun (_, st) => setVar (txt "FNR") (.num 0) st).bind fun (_, st) => (runLines n rs (lines f) st).bind fun (f, st) => match f with | .exit => .ok (.exit, st) | f => runFiles n rs fs st := by
  rw [runFiles]
  show (setVar (txt "FILENAME") (.field name) st).bind _ = _
  cases setVar (txt "FILENAME") (.field name) st with
  | error => rfl
  | ok p =>
    obtain ⟨_, st⟩ := p; show (setVar (txt "FNR") (.num 0) st).bind _ = (setVar (txt "FNR") (.num 0) st).bind _
    cases setVar (txt "FNR") (.num 0) st with
    | error => rfl
    | ok p =>
      obtain ⟨_, st⟩ := p; show (runLines n rs (lines f) st).bind _ = (runLines n rs (lines f) st).bind _
      cases runLines n rs (lines f) st with
      | error => rfl
      | ok p => obtain ⟨g, st⟩ := p; cases g <;> rfl
theorem fileLoop_eq (x : List UInt8) (fs : List Bytes) : ∀ (names : List Bytes) (n : Nat) (d i e f : UInt64) (s : Mem) (st : Awk), Seg x f (len x) (fs.flatMap fun f => size4 f.length ++ f) →
    ((d = 0 ∧ Seg x i e (words names) ∧ ∀ a ∈ names, 0 ∉ a) ∨ (d = 1 ∧ names = [[]] ∧ i = e ∧ i.toNat ≤ x.length)) → fs.length < n → State c s st →
    Sim c (fileLoop n x d i e f c.t l s) (runFiles maxSteps rs (names.zip fs) st) (fun _ k _ _ f => k = f.code) := by
  induction fs with
  | nil =>
    intro names n d i e f s st h _ hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [fileLoop, if_pos (by have := h.nil; simp [this]), List.zip_nil_right]; exact Sim.ok rfl S rfl
  | cons g fs ih =>
    intro names n d i e f s st h hnm hn S; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3⟩ := file_at (f := g) (l := fs.flatMap fun f => size4 f.length ++ f) (h.of_eq (by simp))
    -- the first name, and those behind it
    have first : (names = [] ∧ (!decide (f < len x) || !decide (i < e) && d == 0) = true) ∨ ∃ a more, names = a :: more ∧ (!decide (f < len x) || !decide (i < e) && d == 0) = false ∧ Seg x i (if d == 1 then i else argEnd (len' x) x i) a ∧
        (((0 : UInt64) = 0 ∧ Seg x ((if d == 1 then i else argEnd (len' x) x i) + 1) e (words more) ∧ ∀ a ∈ more, 0 ∉ a) ∨ more = []) ∧ (more = [] → ¬ (if d == 1 then i else argEnd (len' x) x i) + 1 < e) := by
      rcases hnm with ⟨rfl, a1, a2⟩ | ⟨rfl, a1, rfl, a3⟩
      · cases names with
        | nil => left; exact ⟨rfl, by simp [a1.nil]⟩
        | cons a more =>
          obtain ⟨g1, g2, g3, g4⟩ := arg_step a1 (a2 a (by simp))
          exact .inr ⟨a, more, rfl, by simp [h3, g4], g1, .inl ⟨rfl, g3, fun b hb => a2 b (by simp [hb])⟩, fun z => by subst z; exact g3.nil⟩
      · right; refine ⟨[], [], a1, by simp [h3], Seg.none h1.1 a3, .inr rfl, fun _ => ?_⟩
        have := h1.1; rw [if_pos (by decide), lt64, add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
    rcases first with ⟨rfl, stop'⟩ | ⟨a, more, rfl, on, sa, rest, last⟩
    · rw [fileLoop, if_pos stop']; exact Sim.ok rfl S rfl
    rw [fileLoop, on, if_neg (by decide), List.zip_cons_cons, runFiles_cons]; dsimp only
    generalize (if d == 1 then i else argEnd (len' x) x i) = j at sa rest last ⊢
    refine Sim.step (fileR_eq R S sa) fun _ st1 _ _ S1 _ => ?_
    refine (lineLoop_eq R x g _ _ _ _ _ h1 (by have := h1.le; omega) S1).flow (fun _ _ _ => rfl) fun _ st2 _ _ S2 => ?_
    rcases rest with ⟨_, r1, r2⟩ | rfl
    · exact ih more n 0 (j + 1) e _ _ _ h2 (.inl ⟨rfl, r1, r2⟩) (by simpa using hn) S2
    · -- there is no name any more
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
      rw [fileLoop, if_pos (by simp [last rfl])]; exact Sim.ok rfl S2 rfl
end
theorem reads1_eq {c : Ctx} {rs : List Rule} {l : Buf} (R : Rules' c rs l) (more : List Rule) : ∀ (n k : Nat) (j : UInt64), rs.drop k = more → j.toNat = 4 * k → k ≤ rs.length → more.length < n → (reads1 n j l == 0) = more.all (isBegin ·.when') := by
  have few := few_rules R
  induction more with
  | nil =>
    intro n k j hd hj hk hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have := List.drop_eq_nil_iff.1 hd
    rw [reads1, if_neg (by rw [lt64, R.size]; omega)]; rfl
  | cons r more ih =>
    intro n k j hd hj hk hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hr : rs[k]? = some r := by rw [← List.head?_drop, hd]; rfl
    have kl := (List.getElem?_eq_some_iff.1 hr).1
    have hd' : rs.drop (k + 1) = more := by rw [← List.tail_drop, hd]; rfl
    rw [reads1, if_pos (by rw [lt64, R.size]; omega), (kind_eq R hj hr).1, List.all_cons]
    cases isBegin r.when' with
    | true => rw [if_pos rfl]; exact ih n (k + 1) (j + 4) hd' (next4 hj (by omega)) (by omega) (by simpa using hn)
    | false => rfl
theorem files_len (fs : List Bytes) : fs.length ≤ (fs.flatMap fun f => size4 f.length ++ f).length := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    have : (size4 a.length ++ a).length = 4 + a.length := by simp [size4]; omega
    rw [List.length_cons, List.flatMap_cons, List.length_append, this]; omega
/-- BEGIN, the files, END -/
theorem wholeR_eq {c : Ctx} {rs : List Rule} {l : Buf} (R : Rules' c rs l) {x : List UInt8} {fs names : List Bytes} {d i e : UInt64} {s : Mem} {st : Awk} (h : Seg x e (len x) (fs.flatMap fun f => size4 f.length ++ f))
    (hn : (d = 0 ∧ Seg x i e (words names) ∧ ∀ a ∈ names, 0 ∉ a) ∨ (d = 1 ∧ names = [[]] ∧ i = e ∧ i.toNat ≤ x.length)) (S : State c s st) :
    Sim c (wholeR x d i e c.t l s) (runAll maxSteps rs (names.zip fs) st) (fun _ _ _ _ _ => True) := by
  have few := few_rules R
  have sp : runAll maxSteps rs (names.zip fs) st = (runBlocks maxSteps isBegin rs st).bind fun (f, st) => match f with
      | .exit => (runBlocks maxSteps isEnd rs st).bind fun (_, st) => .ok ((), st)
      | _ => if rs.all (isBegin ·.when') then .ok ((), st) else (runFiles maxSteps rs (names.zip fs) st).bind fun (_, st) => (runBlocks maxSteps isEnd rs st).bind fun (_, st) => .ok ((), st) := by
    generalize maxSteps = N
    rw [runAll]; show (runBlocks N isBegin rs st).bind _ = _
    cases runBlocks N isBegin rs st with
    | error => rfl
    | ok p =>
      obtain ⟨f, st⟩ := p
      have fin : ∀ st, (discard (runBlocks N isEnd rs)) st = (runBlocks N isEnd rs st).bind fun (_, st) => .ok ((), st) := fun st => discard_run _ _
      have mid : ∀ st, ((if rs.all (isBegin ·.when') then return () else do discard (runFiles N rs (names.zip fs)); discard (runBlocks N isEnd rs)) : M Unit) st =
          if rs.all (isBegin ·.when') then .ok ((), st) else (runFiles N rs (names.zip fs) st).bind fun (_, st) => (runBlocks N isEnd rs st).bind fun (_, st) => .ok ((), st) := by
        intro st; cases rs.all (isBegin ·.when') with
        | true => rfl
        | false => rw [if_neg (by decide), if_neg (by decide), discard_then]; congr 1
      cases f
      · exact mid st
      · exact mid st
      · exact mid st
      · exact mid st
      · exact fin st
  rw [sp, wholeR, steps40]; dsimp only
  have ends : ∀ {s st}, State c s st → Sim c (blockLoop maxSteps 2 0 c.t l s) ((runBlocks maxSteps isEnd rs st).bind fun (_, st) => .ok ((), st)) (fun _ _ _ _ _ => True) := by
    intro s st S
    have p := blockLoop_eq R isEnd 2 (fun k j r hj hr => (kind_eq R hj hr).2) rs maxSteps 0 0 s st rfl rfl (Nat.zero_le _) (by unfold maxSteps; omega) S
    rcases p with p | p | p
    · exact .inl p
    · exact .inr (.inl p)
    · cases hx : runBlocks maxSteps isEnd rs st with
      | error q => rw [hx] at p; exact .inr (.inr p)
      | ok y => rw [hx] at p; exact .inr (.inr ⟨p.1, p.2.1, trivial⟩)
  refine Sim.step (blockLoop_eq R isBegin 1 (fun k j r hj hr => (kind_eq R hj hr).1) rs maxSteps 0 0 s st rfl rfl (Nat.zero_le _) (by unfold maxSteps; omega) S) fun f st1 _ e0 S1 kf => ?_
  rw [kf, reads1_eq R rs maxSteps 0 0 rfl rfl (Nat.zero_le _) (by unfold maxSteps; omega)]
  generalize hu : blockLoop maxSteps 1 0 c.t l s = u at S1 e0 kf ⊢
  have go : f ≠ .exit → Sim c (if (f.code != 4 && rs.all (isBegin ·.when')) = true then u else if ((if (f.code == 4) = true then u else fileLoop maxSteps x d i e e c.t l u.s).e != 0) = true then (if (f.code == 4) = true then u else fileLoop maxSteps x d i e e c.t l u.s) else
        blockLoop maxSteps 2 0 c.t l (if (f.code == 4) = true then u else fileLoop maxSteps x d i e e c.t l u.s).s)
      (if rs.all (isBegin ·.when') then .ok ((), st1) else (runFiles maxSteps rs (names.zip fs) st1).bind fun (_, st) => (runBlocks maxSteps isEnd rs st).bind fun (_, st) => .ok ((), st)) (fun _ _ _ _ _ => True) := by
    intro ne
    have f4 : (f.code == 4) = false := by cases f <;> first | rfl | exact absurd rfl ne
    rw [bne, f4]; simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false]
    by_cases q : rs.all (isBegin ·.when') = true
    · rw [if_pos q, if_pos q]; exact .inr (.inr ⟨e0, S1, trivial⟩)
    · rw [if_neg q, if_neg q]
      have hl : fs.length < maxSteps := by
        refine Nat.lt_of_le_of_lt (Nat.le_trans (files_len fs) h.fuel) ?_
        have := h.1; unfold len' maxSteps; omega
      exact Sim.step (fileLoop_eq R x fs names maxSteps d i e e _ _ h hn hl S1) fun _ st2 _ _ S2 _ => ends S2
  cases f with
  | exit =>
    simp only [Flow.code, show ((4 : UInt64) != 4) = false from rfl, Bool.false_and, Bool.false_eq_true, if_false, show ((4 : UInt64) == 4) = true from rfl, if_true]
    rw [e0, if_neg (by decide)]; exact ends S1
  | _ => exact go (by intro h; cases h)
