-- uses: Read Text AllOpts Print Say Files
/-! 45 is `-`, 58 is `:`. The options: 69 `E`, 70 `F`, 71 `G`, 72 `H`, 99 `c`, 101 `e`, 102 `f` (the launcher turns a pattern file into -e; what is left is an empty file: no pattern), 104 `h`, 105 `i`, 108 `l`, 110 `n`, 113 `q`, 115 `s`, 118 `v`, 119 `w`, 120 `x` -/
/-- one of several patterns -/
def anyOf (k : Kind) (fold : Bool) (texts : List (List UInt8)) : Option Pat := texts.foldlM (fun p l => (patternOf k fold l).map (.alt p)) .nothing
/-- -x: the match is the whole line; -w: no part of a word stands on either side of it -/
def framed (whole word : Bool) (p : Pat) : Pat :=
  if whole then .seq .atStart (.seq p .atEnd) else
  if word then .seq (.place fun a _ => !inWord a) (.seq p (.place fun _ b => !inWord b)) else p
/-- the lines of a file that contain the pattern (`inv`: that don't), with their numbers -/
def found (p : Pat) (inv : Bool) (file : List UInt8) : List (List UInt8 × Nat) := ((lines file).zipIdx 1).filter fun q => decide (Contains p q.1) != inv
def shownName (name : List UInt8) : List UInt8 := if name = [45] then text "(standard input)" else name
/-- what is printed for one file with the lines `f` -/
def report (l : List (UInt8 × List UInt8)) (named : Bool) (name : List UInt8) (f : List (List UInt8 × Nat)) : List UInt8 :=
  let front := if named then shownName name ++ [58] else []
  if has 113 l then [] else
  if has 108 l then (if f = [] then [] else shownName name ++ [10]) else
  if has 99 l then front ++ digits f.length ++ [10] else
  f.flatMap fun q => front ++ (if has 110 l then digits q.2 ++ [58] else []) ++ q.1 ++ [10]
/-- the texts of the patterns and the names of the files; `-` if there is none -/
def asked (l : List (UInt8 × List UInt8)) (ops : List (List UInt8)) : Option (List (List UInt8) × List (List UInt8)) :=
  let names := fun (n : List (List UInt8)) => if n = [] then [[45]] else n
  if has 101 l || has 102 l then some ((l.filter (·.1 = 101)).map (·.2), names ops) else match ops with
    | p :: ops => some ([p], names ops)
    | [] => none
def grepOptions (args : List (List UInt8)) := options [69, 70, 71, 72, 99, 104, 105, 108, 110, 113, 115, 118, 119, 120] [101, 102] [] args
/-- Status 2: a wrong option or pattern, or none, or one that takes too much room; 0: a line was found; 1: none -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match grepOptions args with
  | none => (2, [])
  | some (l, ops) => if has 69 l && has 70 l then (2, []) else match asked l ops with
    | none => (2, [])
    | some (texts, names) => match anyOf (if has 70 l then .plain else if has 69 l then .extended else .basic) (has 105 l) texts with
      | none => (2, [])
      | some p =>
        let p := framed (has 120 l) (has 119 l) p
        if 65536 < room p then (2, []) else
        let f := files.map (found p (has 118 l))
        (if f.all (· = []) then 1 else 0, (List.zipWith (report l (!has 104 l && (has 72 l || 1 < names.length))) names f).flatten)
/-- how many files the launcher gives: one for each name; none if the options are wrong or there is no pattern -/
def filesFor (args : List (List UInt8)) : Nat := match grepOptions args with
  | none => 0
  | some (l, ops) => match asked l ops with | none => 0 | some (_, names) => names.length
example : filesFor [text "-n", text "a*", text "f1", text "f2"] = 2 := by
  have h : grepOptions [text "-n", text "a*", text "f1", text "f2"] = some ([(110, [])], [text "a*", text "f1", text "f2"]) := by simp [grepOptions, options, add, text]
  rw [filesFor, h]; decide

/-! ## The pattern -/
theorem opt_flag {x l t} (h : Listed x [69, 70, 71, 72, 99, 104, 105, 108, 110, 113, 115, 118, 119, 120] l t) (ht : t.length < 2 ^ 60) (hl : l.length < len' x) (c : UInt8) : flag x c.toUInt64 t = oneIf (has c l) :=
  flagIn_eq c l (len' x) 0 [] t h rfl ht hl
/-- the patterns so far: `P` stands behind `pre`; or the buffer is empty: one is wrong, or it takes too much room -/
def SoFar (pre : Buf) (M : Nat) (b : Buf) : Option Pat → Prop
  | none => b = []
  | some P => b = [] ∧ 65536 < pre.length + room P ∨ b.length ≤ M ∧ ∃ l, Num P l ∧ b = pre ++ l
theorem join1_eq {x p j a pre b P} (f : Bool) (k : Kind) (M : Nat) (hM : b.length + 32 * a.length + 11 ≤ M ∧ 2 ^ 39 ≤ M ∧ M ≤ 2 ^ 57) (hx : 0 < p.toNat) (h : Seg x p j a) (h0 : 0 ∉ a) (hj : rd x j = 0) (hb : ∃ l, Num P l ∧ b = pre ++ l) :
    SoFar pre (M + 16) (join1 x k.code (oneIf f) p b) ((patternOf k f a).map (.alt P)) := by
  obtain ⟨l, h1, h2⟩ := hb
  have hle := h.le
  have he : argEnd (len' x) x p = j := argEnd_eq a h0 (len' x) x p j h hj h.fuel
  have hs : (bsize b).toNat = b.length := size_at b (by omega)
  have w : Within x p j a [] := ⟨h, ⟨j, Seg.none h.1 (by omega), hj⟩, by simpa using h0, hx⟩
  have key := reads_eq (M := M) (z := 65536) (by show 65536 + _ ≤ _ ∧ _; omega) false f k (len' x) (a.length + 1) 0 2 p (bsize b + 1) (bsize b + 2) 0 _ _ _ a b [7] [6] [6] (bpush (bpush (bpush b 7) 6) 6) w (by unfold len'; omega) (by omega) rfl (by omega)
    num_nothing num_empty num_empty (by simp [bpush]) (by rw [add_nat _ _ (by simp; omega), hs]; rfl) (by rw [add_nat _ _ (by simp; omega), hs]; rfl) (by simp [bpush]; omega) (by show 65536 ≤ _; omega)
  simp only [join1, he, patternOf]
  rw [show (2 : UInt64).toNat = 2 from rfl, show (65536 : UInt64).toNat = 65536 from rfl, show oneIf false = 0 from rfl] at key
  cases q : readPat k false f (a.length + 1) 0 2 .nothing .empty .empty a with
  | none => rw [q] at key; have key : _ = _ := key; simp only [key, beq_self_eq_true, if_true]; exact rfl
  | some g =>
    obtain ⟨g, l'⟩ := g
    rw [q] at key
    have r1 := h1.2
    have hbl : b.length = pre.length + l.length := by rw [h2]; simp
    rcases key with ⟨k1, k2⟩ | ⟨k1, _, _, k2, lg, k3, k4⟩
    · simp only [k1, beq_self_eq_true, if_true]; exact .inl ⟨rfl, by simp only [room]; omega⟩
    · simp only [beq_eq_false_iff_ne.2 k1, Bool.false_eq_true, if_false]
      have k5 := congrArg List.length k4; simp at k5
      obtain ⟨la, a1, a2⟩ := h1.alt k3 (pre := pre) (i := bsize b) (b := (reads (len' x) x k.code 0 (oneIf f) 65536 0 2 (bsize b + 1) (bsize b + 2) p j (bpush (bpush (bpush b 7) 6) 6)).b) (by rw [k4, h2]) (by omega) (by omega)
      refine .inr ⟨?_, la, a1, a2⟩
      have := a1.2; have := k3.2; rw [a2]; simp only [room, List.length_append] at *; omega
theorem Num.pos {P l} (h : Num P l) : l ≠ [] := by
  have : ∀ P : Pat, 5 ≤ room P := by
    intro P; induction P with
    | rep p lo hi h => rw [room_rep]; have := rounds_room (room p) lo hi; omega
    | _ => simp only [room]; omega
  intro q; subst q; have := h.2; have := this ▸ this; have := ‹∀ P : Pat, 5 ≤ room P› P; simp at *; omega
/-- `anyOf`, when `P` has been read already -/
def onward (k : Kind) (f : Bool) (ts : List (List UInt8)) (P : Pat) : Option Pat := ts.foldlM (fun p l => (patternOf k f l).map (.alt p)) P
theorem onward_cons (k f a ts P) : onward k f (a :: ts) P = match patternOf k f a with | none => none | some g => onward k f ts (.alt P g) := by
  rw [onward, List.foldlM_cons]; cases patternOf k f a <;> rfl
/-- once too much, always too much -/
theorem fold_room (k : Kind) (f : Bool) (ts : List (List UInt8)) : ∀ P Q, onward k f ts P = some Q → room P ≤ room Q := by
  induction ts with
  | nil => intro P Q h; simp [onward] at h; rw [h]; exact Nat.le_refl _
  | cons a ts ih =>
    intro P Q h; rw [onward_cons] at h
    cases q : patternOf k f a with
    | none => rw [q] at h; simp at h
    | some g => rw [q] at h; have := ih _ _ h; simp only [room] at this; omega
theorem joined_eq {x F} (K : Nat) (hK : 2 ^ 38 ≤ K) (hF : 101 ∉ F) (f : Bool) (k : Kind) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (j : UInt64) (s t pre b : Buf) (P : Pat) (M : Nat), Listed x F l t → j.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    x.length < 2 ^ 32 → 2 ^ 39 ≤ M → M + (l.filter (·.1 = 101)).length * K ≤ 2 ^ 57 → b.length ≤ M → (∃ l, Num P l ∧ b = pre ++ l) →
    SoFar pre (M + (l.filter (·.1 = 101)).length * K) (joined n x k.code (oneIf f) j (s ++ t) b) (onward k f ((l.filter (·.1 = 101)).map (·.2)) P) := by
  induction l with
  | nil =>
    intro n j s t pre b P M h hj hl hn _ hM _ hb hP
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; rw [joined, if_neg (by rw [lt64, size_at _ hl, hj]; simp)]; exact .inr ⟨by simpa using hb, hP⟩
  | cons o l ih =>
    intro n j s t pre b P M h hj hl hn hx hM hM2 hb hP
    obtain ⟨c, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, hv, h'⟩ := h
    have j2 : (j + 2).toNat = (s ++ [c.toUInt64, p]).length := by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hj]
    have e1 : bget (s ++ c.toUInt64 :: p :: t') j = c.toUInt64 := bget_at s _ _ rfl hj
    have e2 : bget (s ++ c.toUInt64 :: p :: t') (j + 1) = p := bget_at (s ++ [c.toUInt64]) _ t' (by simp) (by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hj])
    have e3 : s ++ c.toUInt64 :: p :: t' = (s ++ [c.toUInt64, p]) ++ t' := by simp
    have hm : M + ((l.filter (·.1 = 101)).length + 1) * K = M + K + (l.filter (·.1 = 101)).length * K := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hl' : ((s ++ [c.toUInt64, p]) ++ t').length < 2 ^ 60 := by rw [← e3]; exact hl
    have hn' : l.length < n := Nat.lt_of_succ_lt_succ hn
    rw [joined, if_pos (by rw [lt64, size_at _ hl, hj]; simp), e1, e2]
    by_cases q : c = 101
    · subst q
      have hf : ((101, a) :: l).filter (·.1 = 101) = (101, a) :: l.filter (·.1 = 101) := by simp
      rw [hf, List.length_cons, hm] at hM2 ⊢
      rw [if_pos (by decide)]
      obtain ⟨p0, a0, j', a1, a2⟩ := hv hF
      have ha := a1.le
      have := join1_eq f k (M + K - 16) (by omega) p0 a1 a0 a2 hP
      rw [show M + K - 16 + 16 = M + K by omega] at this
      rw [List.map_cons, onward_cons]
      cases r : patternOf k f a with
      | none => rw [r] at this; have this : _ = _ := this; rw [this]; exact rfl
      | some g =>
        rw [r] at this; simp only
        rcases this with ⟨b1, b2⟩ | ⟨b1, l2, b2, b3⟩
        · rw [b1]
          show SoFar _ _ [] _
          cases r2 : onward k f ((l.filter (·.1 = 101)).map (·.2)) (.alt P g) with
          | none => exact rfl
          | some Q => have := fold_room k f _ _ _ r2; exact .inl ⟨rfl, by omega⟩
        · have b4 : (bsize (join1 x k.code (oneIf f) p b) == 0) = false := by
            have e := congrArg List.length b3; have := List.length_pos_iff.2 b2.pos; simp only [List.length_append] at e
            rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, size_at _ (by omega)]; show ¬ _ = 0; omega
          simp only [b4, Bool.false_eq_true, if_false]
          rw [e3]; exact ih n (j + 2) (s ++ [101, p]) t' pre _ (.alt P g) (M + K) h' j2 hl' hn' hx (by omega) hM2 b1 ⟨l2, b2, b3⟩
    · rw [if_neg (by rw [is8 101 101 rfl]; simpa using q), e3]
      rw [show ((c, a) :: l).filter (·.1 = 101) = l.filter (·.1 = 101) by simp [q]] at hM2 ⊢
      exact ih n (j + 2) (s ++ [c.toUInt64, p]) t' pre b P M h' j2 hl' hn' hx hM hM2 hb hP
/-! ## The lines -/
/-- the buffer holds a form of the pattern `P`, with any marks -/
def Ready (P : Pat) (z : UInt64) (b : Buf) : Prop := ∃ t, Held t [] [] z b ∧ ∀ w, t.on w = P.build.on w
theorem Ready.line {P z b x i e l} (h : Ready P z b) (hs : Seg x i e l) (hx : l.length < len' x) : Ready P z (search x z i e b).b ∧ (search x z i e b).ok = oneIf (decide (Contains P l)) := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨a1, a2⟩ := search_eq h1 hs hx
  refine ⟨⟨_, a1, fun w => by rw [search_on, h2]⟩, ?_⟩
  rw [a2]; congr 1; rw [Bool.eq_iff_iff, search_contains P t l (h2 l), decide_eq_true_eq]
/-- the name at p; behind the arguments: there is no name -/
def Named (x : List UInt8) (p : UInt64) (name : List UInt8) : Prop := p = argsEnd x ∧ name = [45] ∨ p ≠ argsEnd x ∧ IsAt x p name
theorem showName_eq {x p name} (h : Named x p name) (o : List UInt8) : showName x p o = o ++ shownName name := by
  have std : say 8 x 0x297475706e692064 (say 8 x 0x7261646e61747328 o) = o ++ text "(standard input)" := by rw [say_eq, say_eq, List.append_assoc]; congr 1
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · rw [showName, if_pos (by simp [h1]), std]; rfl
  · have w := h2.word 0x2d [45] (by decide)
    have p1 : (p == argsEnd x) = false := beq_eq_false_iff_ne.2 h1
    rw [showName, p1, w, Bool.false_or]
    by_cases q : name = [45]
    · rw [if_pos (by simpa using q), std, shownName, if_pos q]
    · rw [if_neg (by simpa using q), shownName, if_neg q]
      obtain ⟨h0, j, g1, g2⟩ := h2
      rw [argEnd_eq name h0 (len' x) x p j g1 g2 g1.fuel, copy_all g1]
def printed (named num : Bool) (name : List UInt8) (q : List UInt8 × Nat) : List UInt8 := (if named then shownName name ++ [58] else []) ++ (if num then digits q.2 ++ [58] else []) ++ q.1 ++ [10]
theorem ne_oneIf (a b : Bool) : (oneIf a != oneIf b) = (a != b) := by cases a <;> cases b <;> rfl
theorem text1_eq {P z x p name} (inv named num : Bool) (g : UInt64) (hg : g = 0 ∨ g = 1 ∨ g = 2) (hN : Named x p name) (l : List UInt8) : ∀ (n : Nat) (i e k a : UInt64) (b : Buf) (o : List UInt8), Ready P z b → Seg x i e l → 0 < i.toNat → l.length ≤ n → a.toNat + l.length < 2 ^ 40 → k.toNat + l.length < 2 ^ 40 →
    Ready P z (text1 n x z (oneIf !inv) g (oneIf named) p (oneIf num) i e k a b o).b ∧
      (text1 n x z (oneIf !inv) g (oneIf named) p (oneIf num) i e k a b o).o = o ++ (if g = 0 then (((lines l).zipIdx k.toNat).filter fun q => decide (Contains P q.1) != inv).flatMap (printed named num name) else []) ∧
      (text1 n x z (oneIf !inv) g (oneIf named) p (oneIf num) i e k a b o).n.toNat = a.toNat + (if g = 2 then min 1 else id) (((lines l).zipIdx k.toNat).filter fun q => decide (Contains P q.1) != inv).length := by
  induction l using byLines with
  | nil =>
    intro n i e k a b o hb h _ _ _ _
    have : text1 n x z (oneIf !inv) g (oneIf named) p (oneIf num) i e k a b o = { b := b, o := o, n := a } := by cases n <;> simp [text1, h.nil]
    rw [this, lines_nil]; refine ⟨hb, by simp, ?_⟩; split <;> simp
  | more l hl ih =>
    intro n i e k a b o hb h hi hn ha hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from fun q => hl (List.eq_nil_of_length_eq_zero (by omega)))
    obtain ⟨c, d, h1, _, h3, h4, h5, h6⟩ := line_step h hl
    have hle := h.le; have h4l := h4.le; have h5l := h5.le
    obtain ⟨r1, r2⟩ := hb.line h4 (by unfold len'; omega)
    have s1 := num_succ a (by omega)
    have s2 := num_succ k (by omega)
    have next := fun a o (ha : a.toNat + d.length < 2 ^ 40) => ih d h3 n (nextLine (lineEnd (len' x) x i e) e) e (k + 1) a _ o r1 h5 (by omega) (by omega) ha (by omega)
    rw [s2] at next
    rw [text1, if_pos (h.pos hl)]
    simp only [r2, ne_oneIf, h1, List.zipIdx_cons, List.filter_cons]
    have flip : ∀ a b : Bool, (a != !b) = !(a != b) := by decide
    rw [flip]
    cases hw : (decide (Contains P c) != inv)
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]; exact next a o (by omega)
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
      have nx := next (a + 1)
      rw [s1] at nx
      rcases hg with rfl | rfl | rfl
      · rw [if_neg (by decide), if_neg (by decide)]
        obtain ⟨n1, n2, n3⟩ := nx (put (copy (len' x) x i (lineEnd (len' x) x i e) (if oneIf num == 1 then put (dec 20 x k (if oneIf named == 1 then put (showName x p o) 58 else o)) 58 else (if oneIf named == 1 then put (showName x p o) 58 else o))) 10) (by omega)
        refine ⟨n1, ?_, ?_⟩
        · rw [n2, copy_all h4, showName_eq hN]
          simp only [if_true, List.flatMap_cons, printed, dec20, put_eq]
          cases named <;> cases num <;> simp [oneIf]
        · rw [n3]; simp only [if_neg (show ¬ (0 : UInt64) = 2 by decide), id, List.length_cons]; omega
      · rw [if_neg (by decide), if_pos (by decide)]
        obtain ⟨n1, n2, n3⟩ := nx o (by omega)
        refine ⟨n1, by rw [n2]; simp, ?_⟩
        rw [n3]; simp only [if_neg (show ¬ (1 : UInt64) = 2 by decide), id, List.length_cons]; omega
      · rw [if_pos (by decide)]
        refine ⟨r1, by simp, ?_⟩
        simp only [if_true, List.length_cons, s1]; omega
/-! ## The files -/
def Names (x : List UInt8) (p : UInt64) : List (List UInt8) → Prop
  | [] => True
  | a :: as => Named x p a ∧ Names x (argEnd (len' x) x p + 1) as
theorem names_of {x} (as : List (List UInt8)) : ∀ p, Seg x p (argsEnd x) (words as) → (∀ a ∈ as, 0 ∉ a) → Names x p as := by
  induction as with
  | nil => intro p _ _; trivial
  | cons a as ih =>
    intro p h hz
    obtain ⟨g1, g2, g3, g4⟩ := arg_step h (hz a (by simp))
    exact ⟨.inr ⟨fun q => by rw [q, lt64] at g4; omega, hz a (by simp), _, g1, g2⟩, ih _ g3 fun b hb => hz b (by simp [hb])⟩
/-- what `all` prints: 0 lines, 1 their number, 2 names, 3 nothing -/
def mode (m : UInt64) (named num : Bool) (name : List UInt8) (f : List (List UInt8 × Nat)) : List UInt8 :=
  if m = 3 then [] else if m = 2 then (if f = [] then [] else shownName name ++ [10]) else if m = 1 then (if named then shownName name ++ [58] else []) ++ digits f.length ++ [10] else f.flatMap (printed named num name)
theorem all_eq2 {P z x} (inv named num : Bool) (m : UInt64) (hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) (fs : List (List UInt8)) : ∀ (n : Nat) (p i : UInt64) (names : List (List UInt8)) (seen : Bool) (b : Buf) (o : List UInt8), Ready P z b → Names x p names → names.length = fs.length →
    Seg x i (len x) (fs.flatMap fun f => size4 f.length ++ f) → fs.length ≤ n →
    all n x z (oneIf !inv) m (oneIf named) p (oneIf num) i (oneIf seen) b o = o ++ (List.zipWith (mode m named num) names (fs.map (found P inv))).flatten ++ [if !seen && (fs.map (found P inv)).all (· = []) then 1 else 0] := by
  induction fs with
  | nil =>
    intro n p i names seen b o _ _ hn h _
    have : all n x z (oneIf !inv) m (oneIf named) p (oneIf num) i (oneIf seen) b o = put o (1 - oneIf seen) := by cases n <;> simp [all, Seg.nil h]
    rw [this, List.length_eq_zero_iff.1 hn]; cases seen <;> simp [put, oneIf]
  | cons f fs ih =>
    intro n p i names seen b o hb hN hn h hnn
    cases names with
    | nil => simp at hn
    | cons name names =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hnn; omega)
      obtain ⟨h1, h2, h3⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f)) (h.of_eq (by simp))
      obtain ⟨N1, N2⟩ := hN
      have hle := h1.le
      have hi4 : 0 < (i + 4).toNat := by
        have := h.le; simp [size4] at this; rw [add_nat _ _ (by simp; omega)]; exact Nat.lt_add_left _ (by decide)
      obtain ⟨g, gdef⟩ : ∃ g, g = (if 2 < m then 2 else m : UInt64) := ⟨_, rfl⟩
      have hg : g = 0 ∨ g = 1 ∨ g = 2 := by rcases hm with rfl | rfl | rfl | rfl <;> subst gdef <;> decide
      obtain ⟨t1, t2, t3⟩ := text1_eq (P := P) (z := z) inv named num g hg N1 f (len' x) (i + 4) (i + 4 + size x i) 1 0 b o hb h1 hi4 h1.fuel (by simp; omega) (by simp; omega)
      have hc : ∀ (T : Out), T.n.toNat = (0 : UInt64).toNat + (if g = 2 then min 1 else id) (found P inv f).length → (T.n == 0) = decide (found P inv f = []) := by
        intro T hT; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hT, ← List.length_eq_zero_iff]
        by_cases q : g = 2 <;> simp [q]
      have t4 := hc _ t3
      rw [all, if_pos h3]
      simp only [← gdef, t4]
      have sn : (if decide (found P inv f = []) = true then oneIf seen else 1) = oneIf (seen || !decide (found P inv f = [])) := by
        by_cases q : found P inv f = [] <;> simp [q, oneIf]
      rw [sn]
      have next := fun o => ih n _ _ names (seen || !decide (found P inv f = [])) _ o t1 N2 (by simpa using hn) h2 (by simpa using hnn)
      have last : (!(seen || !decide (found P inv f = [])) && (fs.map (found P inv)).all (· = [])) = (!seen && ((f :: fs).map (found P inv)).all (· = [])) := by
        simp only [List.map_cons, List.all_cons]; cases seen <;> cases decide (found P inv f = []) <;> simp
      simp only [next, last, List.map_cons, List.zipWith_cons_cons, List.flatten_cons]
      rcases hm with rfl | rfl | rfl | rfl
      · have : g = 0 := gdef
        subst this
        rw [if_neg (by decide), if_neg (by simp), t2]; simp only [mode]; simp [found]
      · have : g = 1 := gdef
        subst this
        rw [if_pos (by decide), dec20, t3, t2, showName_eq N1]; simp only [mode]
        cases named <;> simp [found, oneIf, put]
      · have : g = 2 := gdef
        subst this
        simp only [bne, t4]
        by_cases q : found P inv f = []
        · rw [if_neg (by decide), if_neg (by simp [q]), t2]; simp only [mode]; simp [q]
        · rw [if_neg (by decide), if_pos (by simp [q]), showName_eq N1, t2]; simp only [mode]; simp [q, put]
      · have : g = 2 := gdef
        subst this
        rw [if_neg (by decide), if_neg (by simp), t2]; simp only [mode]; simp
/-! ## The whole program -/
theorem start_eq (s : UInt64) : ∃ pre, start s bnew = pre ++ [7] ∧ pre = if s = 0 then [] else [0, 0, 0, s, 5] := by
  by_cases q : s = 0
  · subst q; exact ⟨[], rfl, rfl⟩
  · exact ⟨_, by rw [start, if_neg (by simpa using q)]; rfl, (if_neg q).symm⟩
/-- the two places around the pattern, or none -/
theorem close_eq {P : Pat} {l : Buf} (whole word : Bool) (h : Num P l) (hl : l.length ≤ 2 ^ 58) :
    let s : UInt64 := if oneIf whole == 1 then 1 else if oneIf word == 1 then 64 else 0
    let t : UInt64 := if oneIf whole == 1 then 2 else 128
    ∃ l', Num (framed whole word P) l' ∧ close1 s t ((if s = 0 then [] else [0, 0, 0, s, 5]) ++ l) = l' := by
  have two : ∀ (s t : UInt64) (H H') , s ≠ 0 → IsPlace H [0, 0, 0, s, 5] → IsPlace H' [0, 0, 0, t, 5] → ∃ l', Num (.seq (.place H) (.seq P (.place H'))) l' ∧ close1 s t ([0, 0, 0, s, 5] ++ l) = l' := by
    intro s t H H' hs h1 h2
    have n1 : Num (.place H) [0, 0, 0, s, 5] := ⟨h1, rfl⟩
    have n2 : Num (.place H') [0, 0, 0, t, 5] := ⟨h2, rfl⟩
    have e : (bsize ([0, 0, 0, s, 5] ++ l)).toNat = [0, 0, 0, s, 5].length + l.length := by rw [size_at _ (by simp; omega)]; simp; omega
    obtain ⟨l1, a1, a2⟩ := h.seq n2 (pre := [0, 0, 0, s, 5]) (i := bsize ([0, 0, 0, s, 5] ++ l)) (b := small t 5 ([0, 0, 0, s, 5] ++ l)) (by simp [small, bpush]) e (by simp [small, bpush]; omega)
    have a3 := a1.2; have a4 := h.2; simp only [room] at a3
    obtain ⟨l2, b1, b2⟩ := n1.seq a1 (pre := []) (i := 5) (b := [0, 0, 0, s, 5] ++ l1) rfl rfl (by simp; omega)
    exact ⟨l2, b1, by rw [close1, if_neg (by simpa using hs)]; simp only [a2, b2]; rfl⟩
  obtain ⟨_, _, _, _, p5, p6, p7, p8⟩ := fine_place
  cases whole
  · cases word
    · exact ⟨l, h, rfl⟩
    · exact two 64 128 _ _ (by decide) p7 p8
  · exact two 1 2 _ _ (by decide) p5 p6
theorem framed_room (whole word : Bool) (P : Pat) : room (framed whole word P) = (if whole || word then 18 else 0) + room P := by
  cases whole <;> cases word <;> simp [framed, room, Pat.atStart, Pat.atEnd] <;> omega
theorem report_eq (l) (named : Bool) (name f) : report l named name f = mode (if oneIf (has 113 l) == 1 then 3 else if oneIf (has 108 l) == 1 then 2 else oneIf (has 99 l)) named (has 110 l) name f := by
  cases h1 : has 113 l <;> cases h2 : has 108 l <;> cases h3 : has 99 l <;> simp [report, mode, h1, h2, h3, oneIf]
  exact congrArg (fun F => f.flatMap F) (funext fun q => by simp [printed])
/-- from the finished pattern on -/
theorem rest_eq {x e p z P l named} {b : Buf} (inv num : Bool) (m : UInt64) (hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) (fs names : List (List UInt8)) (hP : Num P l) (hb : b = l) (hz : z = bsize b) (hr : room P ≤ 65536) (hN : Names x p names) (hn : names.length = fs.length)
    (h : Seg x e (len x) (fs.flatMap fun f => size4 f.length ++ f)) :
    all (len' x) x z (oneIf !inv) m (oneIf named) p (oneIf num) e 0 b [] = (List.zipWith (mode m named num) names (fs.map (found P inv))).flatten ++ [if (fs.map (found P inv)).all (· = []) then 1 else 0] := by
  subst hb
  have h2 := hP.2
  have hfl : ∀ l : List (List UInt8), l.length ≤ (l.flatMap (fun f => size4 f.length ++ f)).length := by
    intro l; induction l with
    | nil => simp
    | cons f l ih => simp [size4] at ih ⊢; omega
  have := all_eq2 (P := P) (z := z) (x := x) inv named num m hm fs (len' x) p e names false b [] ⟨P.build, ⟨⟨b, hP.1, by simp, by rw [hz, size_at _ (by omega)]; simp, by omega⟩, by omega⟩, fun _ => rfl⟩ hN hn h (Nat.le_trans (hfl fs) h.fuel)
  simpa [oneIf] using this
/-- what the program does with the pattern in the buffer, and what the spec says; `ops`: the names, `p`: where they start -/
theorem finish {x p M} {pre b : Buf} (l : List (UInt8 × List UInt8)) (o : Option Pat) (fs ops : List (List UInt8))
    (hs : pre = if (if (oneIf (has 120 l) == 1) = true then 1 else if (oneIf (has 119 l) == 1) = true then 64 else 0 : UInt64) = 0 then [] else [0, 0, 0, (if (oneIf (has 120 l) == 1) = true then 1 else if (oneIf (has 119 l) == 1) = true then 64 else 0), 5])
    (hM : M ≤ 2 ^ 58) (hb : SoFar pre M b o) (hf : fs.length = (if ops = [] then [[45]] else ops).length) (hfiles : Seg x (argsEnd x) (len x) (fs.flatMap fun f => size4 f.length ++ f)) (h2 : Seg x p (argsEnd x) (words ops)) (h3 : ∀ a ∈ ops, 0 ∉ a) :
    (if (bsize b == 0) = true then put [] 2 else
      if 65536 < bsize (close1 (if (oneIf (has 120 l) == 1) = true then 1 else if (oneIf (has 119 l) == 1) = true then 64 else 0) (if (oneIf (has 120 l) == 1) = true then 2 else 128) b) + 4 then put [] 2 else
      all (len' x) x (bsize (close1 (if (oneIf (has 120 l) == 1) = true then 1 else if (oneIf (has 119 l) == 1) = true then 64 else 0) (if (oneIf (has 120 l) == 1) = true then 2 else 128) b)) (1 - oneIf (has 118 l))
        (if (oneIf (has 113 l) == 1) = true then 3 else if (oneIf (has 108 l) == 1) = true then 2 else oneIf (has 99 l))
        (if (oneIf (has 104 l) == 1) = true then 0 else if (oneIf (has 72 l) == 1) = true then 1 else if (p == argsEnd x || argEnd (len' x) x p + 1 == argsEnd x) = true then 0 else 1) p (oneIf (has 110 l)) (argsEnd x) 0
        (close1 (if (oneIf (has 120 l) == 1) = true then 1 else if (oneIf (has 119 l) == 1) = true then 64 else 0) (if (oneIf (has 120 l) == 1) = true then 2 else 128) b) []) =
    (match o with
      | none => ((2 : UInt8), ([] : List UInt8))
      | some p =>
        if 65536 < room (framed (has 120 l) (has 119 l) p) then (2, [])
        else (if (fs.map (found (framed (has 120 l) (has 119 l) p) (has 118 l))).all (· = []) then 1 else 0,
          (List.zipWith (report l (!has 104 l && (has 72 l || decide (1 < (if ops = [] then [[45]] else ops).length)))) (if ops = [] then [[45]] else ops) (fs.map (found (framed (has 120 l) (has 119 l) p) (has 118 l)))).flatten)).2 ++
      [(match o with
      | none => ((2 : UInt8), ([] : List UInt8))
      | some p =>
        if 65536 < room (framed (has 120 l) (has 119 l) p) then (2, [])
        else (if (fs.map (found (framed (has 120 l) (has 119 l) p) (has 118 l))).all (· = []) then 1 else 0,
          (List.zipWith (report l (!has 104 l && (has 72 l || decide (1 < (if ops = [] then [[45]] else ops).length)))) (if ops = [] then [[45]] else ops) (fs.map (found (framed (has 120 l) (has 119 l) p) (has 118 l)))).flatten)).1] := by
  have hpre : pre.length ≤ 5 := by rw [hs]; cases has 120 l <;> cases has 119 l <;> decide
  have pre0 : has 120 l = false → has 119 l = false → pre.length = 0 := by intro q1 q2; rw [hs, q1, q2]; rfl
  cases o with
  | none => have hb : b = [] := hb; subst hb; rfl
  | some P =>
    have fr := framed_room (has 120 l) (has 119 l) P
    rcases hb with ⟨h4, h5⟩ | ⟨h4, lp, h5, h6⟩
    · subst h4
      have big : 65536 < room (framed (has 120 l) (has 119 l) P) := by
        rw [fr]; cases q1 : has 120 l <;> cases q2 : has 119 l <;> simp <;> first | omega | (have := pre0 q1 q2; omega)
      rw [if_pos (by rfl)]
      show put [] 2 = (if 65536 < room (framed (has 120 l) (has 119 l) P) then ((2 : UInt8), ([] : List UInt8)) else _).2 ++ [(if 65536 < room (framed (has 120 l) (has 119 l) P) then ((2 : UInt8), ([] : List UInt8)) else _).1]
      rw [if_pos big]; rfl
    · have hl := congrArg List.length h6; rw [List.length_append] at hl
      have h7 := List.length_pos_iff.2 h5.pos
      rw [if_neg (by rw [beq_iff_eq, ← UInt64.toNat_inj, size_at _ (by omega)]; show ¬ _ = 0; omega)]
      obtain ⟨l', c1, c2⟩ := close_eq (has 120 l) (has 119 l) h5 (by omega)
      rw [← hs, ← h6] at c2
      rw [c2]
      have c3 := c1.2; have c4 := h5.2; rw [fr] at c3
      have c5 : (if (has 120 l || has 119 l) = true then 18 else 0) ≤ 18 := by split <;> omega
      have e : (bsize l' + 4).toNat = room (framed (has 120 l) (has 119 l) P) := by rw [add_nat _ _ (by rw [size_at _ (by omega)]; simp; omega), size_at _ (by omega), fr]; exact c3
      simp only
      by_cases big : 65536 < room (framed (has 120 l) (has 119 l) P)
      · rw [if_pos (by rw [lt64, e]; exact big), if_pos big]; rfl
      · rw [if_neg (by rw [lt64, e]; exact big), if_neg big]
        have hnames : Names x p (if ops = [] then [[45]] else ops) := by
          by_cases q : ops = []
          · rw [if_pos q]; exact ⟨.inl ⟨(ops_end h2).2 q, rfl⟩, trivial⟩
          · rw [if_neg q]; exact names_of ops p h2 h3
        have named : (if (oneIf (has 104 l) == 1) = true then 0 else if (oneIf (has 72 l) == 1) = true then 1 else if (p == argsEnd x || argEnd (len' x) x p + 1 == argsEnd x) = true then 0 else 1 : UInt64) =
            oneIf (!has 104 l && (has 72 l || decide (1 < (if ops = [] then [[45]] else ops).length))) := by
          have key : (p == argsEnd x || argEnd (len' x) x p + 1 == argsEnd x) = !decide (1 < (if ops = [] then [[45]] else ops).length) := by
            have e1 : (p == argsEnd x) = decide (ops = []) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ops_end h2]
            rw [e1]
            match ops, h2, h3 with
            | [], _, _ => rfl
            | [a], h2, h3 => rw [(ops_end (arg_step h2 (h3 a (by simp))).2.2.1).2 rfl]; simp
            | a :: b :: ops, h2, h3 =>
              have : (argEnd (len' x) x p + 1 == argsEnd x) = false := beq_eq_false_iff_ne.2 fun q => by have := (ops_end (arg_step h2 (h3 a (by simp))).2.2.1).1 q; simp at this
              rw [this]; simp
          rw [key]; cases has 104 l <;> cases has 72 l <;> cases decide (1 < (if ops = [] then [[45]] else ops).length) <;> rfl
        have inv : 1 - oneIf (has 118 l) = oneIf (!has 118 l) := by cases has 118 l <;> rfl
        rw [named, inv]
        have rep : report l (!has 104 l && (has 72 l || decide (1 < (if ops = [] then [[45]] else ops).length))) = mode (if oneIf (has 113 l) == 1 then 3 else if oneIf (has 108 l) == 1 then 2 else oneIf (has 99 l)) (!has 104 l && (has 72 l || decide (1 < (if ops = [] then [[45]] else ops).length))) (has 110 l) :=
          funext fun _ => funext fun _ => report_eq _ _ _ _
        rw [rep]
        exact rest_eq (has 118 l) (has 110 l) _ (by cases has 113 l <;> cases has 108 l <;> cases has 99 l <;> decide) fs _ c1 rfl rfl (by omega) hnames hf.symm hfiles
/-- **`grep` prints exactly what `spec` says, and its last byte is the exit status.** For all arguments (without a 0 byte, at most 255) and all files; there are as many files as the launcher gives -/
theorem grep_correct (args fs : List (List UInt8)) (hf : fs.length = filesFor args) (h : Fine args fs []) : m (block args fs []) = (spec args fs []).2 ++ [(spec args fs []).1] := by
  have ha := all_eq (f := 0x1ca5308000001e0) (w := 0x6000000000) (F := [69, 70, 71, 72, 99, 104, 105, 108, 110, 113, 115, 118, 119, 120]) (W := [101, 102]) h (masked _ _ (by decide)) (masked _ _ (by decide))
  obtain ⟨hw, hfiles, _⟩ := block_at h
  rw [List.append_nil] at hfiles
  have hx := h.size
  generalize block args fs [] = x at *
  have hwl := hw.le
  simp only [m, spec, filesFor, grepOptions] at hf ⊢
  generalize getAll (len' x) x 1 (argsEnd x) 0x1ca5308000001e0 0x6000000000 0 bnew = g at ha ⊢
  match ho : options [69, 70, 71, 72, 99, 104, 105, 108, 110, 113, 115, 118, 119, 120] [101, 102] [] args with
  | none => rw [ho] at ha; have ha : g.ops = 0 := ha; rw [if_pos (by simp [ha])]; rfl
  | some (l, ops) =>
    rw [ho] at ha hf
    obtain ⟨h1, h2, h3, t, h4, h5⟩ := ha
    rw [List.nil_append] at h4
    have hc := options_count _ _ _ _ _ _ ho
    have hlx : l.length < len' x := by simp at hc hwl; unfold len'; omega
    have htl := listed_len l t h5
    have ht : t.length < 2 ^ 60 := by unfold len' at hlx; omega
    have fl := opt_flag h5 ht hlx
    have f1 := fl 101; have f2 := fl 70; have f3 := fl 69; have f4 := fl 105; have f5 := fl 120; have f6 := fl 119; have f7 := fl 118; have f8 := fl 104; have f9 := fl 72; have f10 := fl 113; have f11 := fl 108; have f12 := fl 99; have f13 := fl 110; have f14 := fl 102
    simp only [show UInt8.toUInt64 101 = 101 from rfl, show UInt8.toUInt64 70 = 70 from rfl, show UInt8.toUInt64 69 = 69 from rfl, show UInt8.toUInt64 105 = 105 from rfl, show UInt8.toUInt64 120 = 120 from rfl, show UInt8.toUInt64 119 = 119 from rfl,
      show UInt8.toUInt64 118 = 118 from rfl, show UInt8.toUInt64 104 = 104 from rfl, show UInt8.toUInt64 72 = 72 from rfl, show UInt8.toUInt64 113 = 113 from rfl, show UInt8.toUInt64 108 = 108 from rfl, show UInt8.toUInt64 99 = 99 from rfl,
      show UInt8.toUInt64 110 = 110 from rfl, show UInt8.toUInt64 102 = 102 from rfl] at f1 f2 f14 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
    simp only [h4, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14] at *
    have em : (if (oneIf (has 101 l) == 1) = true then (1 : UInt64) else oneIf (has 102 l)) = oneIf (has 101 l || has 102 l) := by cases has 101 l <;> cases has 102 l <;> rfl
    simp only [em] at *
    have both : (oneIf (has 69 l) == 1 && oneIf (has 70 l) == 1) = (has 69 l && has 70 l) := by cases has 69 l <;> cases has 70 l <;> rfl
    by_cases ef : (has 69 l && has 70 l) = true
    · rw [if_pos (by rw [both, ef, Bool.or_true])]; simp [ef, put]
    have ef' : (has 69 l && has 70 l) = false := Bool.eq_false_iff.2 ef
    simp only [both, ef', Bool.or_false, Bool.false_eq_true, if_false] at *
    have kc : (if (oneIf (has 70 l) == 1) = true then 2 else oneIf (has 69 l)) = (if has 70 l = true then Kind.plain else if has 69 l = true then .extended else .basic).code := by cases has 70 l <;> cases has 69 l <;> rfl
    rw [kc]
    generalize (if has 70 l = true then Kind.plain else if has 69 l = true then .extended else .basic) = k
    obtain ⟨pre, s1, s2⟩ := start_eq (if (oneIf (has 120 l) == 1) = true then 1 else if (oneIf (has 119 l) == 1) = true then 64 else 0)
    have hpre : pre.length ≤ 5 := by rw [s2]; cases has 120 l <;> cases has 119 l <;> decide
    have n0 : ∃ l, Num .nothing l ∧ pre ++ [7] = pre ++ l := ⟨[7], num_nothing, rfl⟩
    have p0 : (g.ops == 0) = false := beq_eq_false_iff_ne.2 h1
    have pe : (g.ops == argsEnd x) = decide (ops = []) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ops_end h2]
    rw [s1]
    cases q : (has 101 l || has 102 l)
    · -- the first operand is the pattern
      cases ops with
      | nil => rw [if_pos (by rw [pe, p0]; rfl)]; simp [asked, q, put]
      | cons a ops =>
        obtain ⟨g1, g2, g3, g4⟩ := arg_step h2 (h3 a (by simp))
        have h0 : 0 < g.ops.toNat := Nat.pos_of_ne_zero fun r => h1 (UInt64.toNat_inj.1 r)
        have ha := g1.le
        have b1 := join1_eq k (f := has 105 l) (b := pre ++ [7]) (M := 2 ^ 40) (by simp; omega) h0 g1 (h3 a (by simp)) g2 n0
        rw [if_neg (by rw [p0, pe]; simp)]
        simp only [asked, q, Bool.false_eq_true, if_false] at hf ⊢
        simp only [show (oneIf false == 1) = false from rfl, Bool.false_eq_true, if_false]
        have a1 : anyOf k (has 105 l) [a] = (patternOf k (has 105 l) a).map (.alt .nothing) := by rw [anyOf, List.foldlM_cons]; cases patternOf k (has 105 l) a <;> rfl
        rw [a1]
        exact finish l _ _ _ s2 (by omega) b1 hf hfiles g3 fun b hb => h3 b (by simp [hb])
    · have hv := values_count _ _ 101 (by decide) _ _ _ _ ho
      have hcount := h.count
      simp only [if_true] at hv
      have b1 := joined_eq (2 ^ 38) (Nat.le_refl _) (by decide) (has 105 l) k l (len' x) 0 [] t pre (pre ++ [7]) .nothing (2 ^ 39) h5 rfl ht hlx hx (Nat.le_refl _) (by omega) (by simp; omega) n0
      rw [if_neg (by rw [p0]; simp [oneIf])]
      simp only [asked, q, if_true] at hf ⊢
      simp only [show (oneIf true == 1) = true from rfl, if_true]
      exact finish l _ _ _ s2 (by omega) b1 hf hfiles h2 h3

/-! ### Examples from XCU grep, on the spec alone -/
/-- `-n a`: "Precede each output line by its relative line number in the file", from 1 -/
example : spec [[45, 110], [97]] [[98, 10, 97, 10]] [] = (0, [50, 58, 97, 10]) := by decide +kernel
/-- "A null pattern shall match every line" -/
example : spec [[]] [[97, 10, 10]] [] = (0, [97, 10, 10]) := by decide +kernel
/-- no line selected: status 1 -/
example : spec [[97]] [[98, 10]] [] = (1, []) := by decide +kernel
/-- an error: `[` is no regular expression; status above 1 -/
example : spec [[91]] [[97, 10]] [] = (2, []) := by decide +kernel
