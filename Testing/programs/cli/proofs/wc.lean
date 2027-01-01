-- uses: Opts Files Print Text
/-- a blank ends a word -/
def isBlank (b : UInt8) : Bool := b == 32 || 9 ≤ b && b ≤ 13
/-- the number of words, the runs without a blank; `inside`: one was already counted here -/
def wordsIn (inside : Bool) : List UInt8 → Nat
  | [] => 0
  | b :: t => if isBlank b then wordsIn false t else (if inside then 0 else 1) + wordsIn true t
/-- the numbers with a space between them, each at least `z` wide -/
def nums (z : Nat) (l : List Nat) : List UInt8 := [32].intercalate (l.map (padded z))
/-- 108 is `l`, 119 `w`, 109 `m`, 99 `c` -/
def countOf (f : List UInt8) (c : UInt8) : Nat := if c = 108 then f.count 10 else if c = 119 then wordsIn false f else f.length
/-- what is counted; without options it is `-lwc` -/
def asked (l : List (UInt8 × List UInt8)) : List UInt8 :=
  let a := [108, 119, 109, 99].filter fun c => (valueOf c l).isSome
  if a = [] then [108, 119, 99] else a
/-- the width of the numbers, as the real one has it: 1 for one number of one file, else as wide as the number of all bytes,
and at least 7 if stdin is among the files -/
def width (cs : List UInt8) (ops files : List (List UInt8)) : Nat :=
  if cs.length = 1 ∧ ops.length ≤ 1 then 1 else max (digits (files.map List.length).sum).length (if ops = [] ∨ [45] ∈ ops then 7 else 1)
def named (z : Nat) (cs : List UInt8) : List (List UInt8) → List (List UInt8) → List UInt8
  | a :: ops, f :: fs => (if a = [] then [] else nums z (cs.map (countOf f)) ++ [32] ++ a ++ [10]) ++ named z cs ops fs
  | _, _ => []
/-- the numbers of all files together -/
def totals (cs : List UInt8) (files : List (List UInt8)) : List Nat := cs.map fun c => (files.map (countOf · c)).sum
def total : List UInt8 := [116, 111, 116, 97, 108]
/-- `files` are the operands' files; without operands the one file, or `inp` if there is none (a step, `steps/`).
An empty name stands for a file that could not be read (the launcher, not proved): it has no line, and the total is
still written. Without an operand the one file is stdin (the launcher puts it there) and no name is written -/
def spec (args files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [108, 119, 99, 109] [] [] args with
  | some (l, []) =>
    let f := files.headD inp
    (0, nums (width (asked l) [] [f]) ((asked l).map (countOf f)) ++ [10])
  | some (l, ops) =>
    if files.length < ops.length then (1, []) else
    let z := width (asked l) ops files
    (0, named z (asked l) ops files ++ if 1 < ops.length then nums z (totals (asked l) files) ++ [32] ++ total ++ [10] else [])
  | none => (1, [])
theorem blank_eq : ∀ b : UInt8, (b.toUInt64 == 32 || decide (9 ≤ b.toUInt64) && decide (b.toUInt64 ≤ 13)) = isBlank b := allBytes (by decide)
theorem newlines_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 32 → (newlines n x i e a).toNat = a.toNat + l.count 10 := by
  induction l with
  | nil => intro n x i e a h _ _; cases n <;> simp [newlines, h.nil]
  | cons b l ih =>
    intro n x i e a h hn ha
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at ha
      have e1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [newlines, if_pos h1, h2]
      by_cases hb : b = 10
      · subst hb; rw [if_pos (by rfl), ih n x _ e _ h3 (by simpa using hn) (by omega), e1, List.count_cons_self]; omega
      · rw [if_neg (by simp [eqn, hb]), ih n x _ e _ h3 (by simpa using hn) (by omega), List.count_cons_of_ne hb]
theorem wordCount_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64) (w : Bool), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 32 → (wordCount n x i e (if w then 1 else 0) a).toNat = a.toNat + wordsIn w l := by
  induction l with
  | nil => intro n x i e a w h _ _; cases n <;> simp [wordCount, h.nil, wordsIn]
  | cons b l ih =>
    intro n x i e a w h hn ha
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at ha hn
      have e1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [wordCount, if_pos h1, h2, blank_eq, wordsIn]
      by_cases hb : isBlank b
      · rw [if_pos hb, if_pos hb]; exact ih n x _ e a false h3 (by omega) (by omega)
      · rw [if_neg hb, if_neg hb]
        cases w
        · have := ih n x _ e (a + 1) true h3 (by omega) (by omega)
          simp only [Bool.false_eq_true, if_false, if_true, UInt64.sub_zero] at this ⊢; rw [this, e1]; omega
        · have := ih n x _ e a true h3 (by omega) (by omega)
          simp only [if_true, UInt64.add_sub_cancel] at this ⊢; rw [this]; omega
theorem col_eq (x : List UInt8) (want f w k : UInt64) (o : List UInt8) (hw : w.toNat ≤ 20) :
    col x want f w k o = if want = 0 then o else o ++ (if f = 1 then [] else [32]) ++ padded w.toNat k.toNat := by
  unfold col; by_cases h : want = 0
  · simp [h]
  · by_cases hf : f = 1 <;> simp [h, hf, decPad_eq x k w _ (show w.toNat ≤ 4096 by omega), put]
def mask (a b c d : Bool) : UInt64 := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0)
def columns (a b c d : Bool) : List UInt8 := (if a then [108] else []) ++ (if b then [119] else []) ++ (if c then [109] else []) ++ (if d then [99] else [])
def pick (l w c : Nat) (q : UInt8) : Nat := if q = 108 then l else if q = 119 then w else c
theorem row_eq (x : List UInt8) (z l w c : UInt64) (hz : z.toNat ≤ 20) (a b d e : Bool) (ne : (a || b || d || e) = true) (o : List UInt8) :
    row x (mask a b d e) z l w c o = o ++ nums z.toNat ((columns a b d e).map (pick l.toNat w.toNat c.toNat)) := by
  cases a <;> cases b <;> cases d <;> cases e <;> simp at ne <;>
    simp (decide := true) [row, mask, columns, nums, pick, List.intercalate, col_eq _ _ _ _ _ _ hz]
theorem wordsIn_le (l : List UInt8) : ∀ w, wordsIn w l ≤ l.length := by
  induction l with
  | nil => intro w; simp [wordsIn]
  | cons b l ih =>
    intro w; simp only [wordsIn, List.length_cons]
    have h1 := ih false; have h2 := ih true
    split
    · omega
    · split <;> omega
def bytes (fs : List (List UInt8)) : Nat := (fs.map List.length).sum
theorem sizes_eq {x s inp} (ops : List (List UInt8)) : ∀ (fs : List (List UInt8)) (n : Nat) (p q a : UInt64), ops.length = fs.length → (∀ a ∈ ops, 0 ∉ a) →
    Seg x p s (words ops) → Seg x q (len x) (fs.flatMap (fun f => size4 f.length ++ f) ++ inp) → ops.length ≤ n → a.toNat + bytes fs < 2 ^ 32 → (sizes n x p q s a).toNat = a.toNat + bytes fs := by
  induction ops with
  | nil =>
    intro fs n p q a hl _ h _ _ _
    cases fs with
    | nil => cases n <;> simp [sizes, h.nil, bytes]
    | cons f fs => simp at hl
  | cons b ops ih =>
    intro fs n p q a hl h0 h hq hn ha
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        obtain ⟨_, _, g3, g4⟩ := arg_step h (h0 b (by simp))
        obtain ⟨f1, f2, _⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f) ++ inp) (hq.of_eq (by simp))
        have hs : (size x q).toNat = f.length := by
          have := f1.size; rwa [UInt64.add_comm (q + 4), UInt64.add_sub_cancel] at this
        have eb : bytes (f :: fs) = f.length + bytes fs := by simp [bytes]
        have e1 : (a + size x q).toNat = a.toNat + f.length := by rw [UInt64.toNat_add, hs]; omega
        rw [sizes, if_pos g4, ih fs n _ _ _ (by simpa using hl) (fun b hb => h0 b (by simp [hb])) g3 f2 (by simpa using hn) (by omega), e1, eb]; omega
theorem dash_at {x p k a} (h : Seg x p k a) (h0 : rd x k = 0) (ha : 0 ∉ a) : (rd x p == 45 && rd x (p + 1) == 0) = true ↔ a = [45] := by
  have r := arg_rd a h h0
  have r0 := r 0 (by simp)
  rw [UInt64.add_zero] at r0
  cases a with
  | nil => simp [r0]
  | cons b t =>
    have r1 := r 1 (by simp)
    simp only [UInt64.reduceToNat, List.getD_cons_zero, List.getD_cons_succ] at r0 r1
    have eb : (b.toUInt64 = 45) = (b = 45) := u8c b 45
    simp only [r0, r1, Bool.and_eq_true, beq_iff_eq, eb, zero8, List.cons.injEq]
    cases t with
    | nil => simp
    | cons c t => simp at ha ⊢; intro _; exact Ne.symm ha.2.1
theorem empty_at {x p k a} (h : Seg x p k a) (h0 : rd x k = 0) (ha : 0 ∉ a) : (rd x p == 0) = true ↔ a = [] := by
  have r0 := arg_rd a h h0 0 (by simp)
  rw [UInt64.add_zero] at r0
  cases a with
  | nil => simp [r0]
  | cons b t =>
    simp only [UInt64.reduceToNat, List.getD_cons_zero] at r0
    have : b ≠ 0 := fun q => ha (by simp [q])
    simp [r0, zero8, this]
theorem dashed_eq {x s} (ops : List (List UInt8)) : ∀ (n : Nat) (p : UInt64), (∀ a ∈ ops, 0 ∉ a) → Seg x p s (words ops) → ops.length ≤ n →
    dashed n x p s = if [45] ∈ ops then 1 else 0 := by
  induction ops with
  | nil => intro n p _ h _; cases n <;> simp [dashed, h.nil]
  | cons a ops ih =>
    intro n p h0 h hn
    cases n with
    | zero => simp at hn
    | succ n =>
      obtain ⟨g1, g2, g3, g4⟩ := arg_step h (h0 a (by simp))
      have d := dash_at g1 g2 (h0 a (by simp))
      rw [dashed, if_pos g4, ih n _ (fun b hb => h0 b (by simp [hb])) g3 (by simpa using hn)]
      by_cases q : a = [45]
      · rw [if_pos (d.2 q), if_pos (by simp [q])]
      · rw [if_neg (fun r => q (d.1 r))]; simp [show ¬ [45] = a from Ne.symm q]
theorem each_eq {x s inp} (z : UInt64) (hz : z.toNat ≤ 20) (ba bb bd be : Bool) (ne : (ba || bb || bd || be) = true) (v : UInt64) (ops : List (List UInt8)) :
    ∀ (fs : List (List UInt8)) (n : Nat) (p q l w c : UInt64) (o : List UInt8), ops.length = fs.length → (∀ a ∈ ops, 0 ∉ a) →
    Seg x p s (words ops) → Seg x q (len x) (fs.flatMap (fun f => size4 f.length ++ f) ++ inp) → ops.length ≤ n →
    l.toNat + bytes fs < 2 ^ 32 → w.toNat + bytes fs < 2 ^ 32 → c.toNat + bytes fs < 2 ^ 32 →
    each n x p q s (mask ba bb bd be) z v l w c o = o ++ named z.toNat (columns ba bb bd be) ops fs ++
      if v = 0 then [] else nums z.toNat ((columns ba bb bd be).map (pick (l.toNat + (fs.map (·.count 10)).sum) (w.toNat + (fs.map (wordsIn false)).sum) (c.toNat + bytes fs))) ++ [32] ++ total ++ [10] := by
  induction ops with
  | nil =>
    intro fs n p q l w c o hl _ h _ _ _ _ _
    cases fs with
    | cons f fs => simp at hl
    | nil =>
      have : each n x p q s (mask ba bb bd be) z v l w c o = last x (mask ba bb bd be) z v l w c o := by
        cases n <;> simp [each, h.nil]
      rw [this, last]
      by_cases hv : v = 0
      · simp [hv, named]
      · rw [if_neg (by simpa using hv), if_neg hv]
        simp [row_eq x z l w c hz ba bb bd be ne, put, named, total, bytes]
  | cons a ops ih =>
    intro fs n p q l w c o hl h0 h hq hn bl bw bc
    cases fs with
    | nil => simp at hl
    | cons f fs =>
      cases n with
      | zero => simp at hn
      | succ n =>
        obtain ⟨g1, g2, g3, g4⟩ := arg_step h (h0 a (by simp))
        have em := empty_at g1 g2 (h0 a (by simp))
        obtain ⟨f1, f2, _⟩ := file_at (f := f) (l := fs.flatMap (fun f => size4 f.length ++ f) ++ inp) (hq.of_eq (by simp))
        have eb : bytes (f :: fs) = f.length + bytes fs := by simp [bytes]
        have cl : f.count 10 ≤ f.length := List.count_le_length
        have wl := wordsIn_le f false
        have hl' := newlines_eq f (len' x) x _ _ 0 f1 f1.fuel (by simp; omega)
        have hw' := wordCount_eq f (len' x) x _ _ 0 false f1 f1.fuel (by simp; omega)
        have hc' := f1.size
        simp only [UInt64.toNat_zero, Nat.zero_add, Bool.false_eq_true, if_false] at hl' hw'
        have add : ∀ (a b : UInt64) (k : Nat), b.toNat = k → a.toNat + k < 2 ^ 32 → (a + b).toNat = a.toNat + k := fun a b k e h => by rw [UInt64.toNat_add, e]; omega
        have al := add l _ _ hl' (by omega)
        have aw := add w _ _ hw' (by omega)
        have ac := add c _ _ hc' (by omega)
        rw [each, if_pos g4]
        simp only [row_eq x z _ _ _ hz ba bb bd be ne, copy_all g1]
        rw [ih fs n _ _ _ _ _ _ (by simpa using hl) (fun b hb => h0 b (by simp [hb])) g3 f2 (by simpa using hn) (by omega) (by omega) (by omega)]
        have m : (columns ba bb bd be).map (pick (f.count 10) (wordsIn false f) f.length) = (columns ba bb bd be).map (countOf f) := rfl
        rw [al, aw, ac, hl', hw', hc', m, eb]
        by_cases q : a = []
        · rw [if_pos (em.2 q)]; simp [named, q, Nat.add_assoc]
        · rw [if_neg (fun r => q (em.1 r))]; simp [named, q, put, Nat.add_assoc]
theorem asked_eq (l : List (UInt8 × List UInt8)) (a b d e : Bool) (ha : (valueOf 108 l).isSome = a) (hb : (valueOf 119 l).isSome = b) (hd : (valueOf 109 l).isSome = d) (he : (valueOf 99 l).isSome = e) :
    asked l = if (a || b || d || e) then columns a b d e else columns true true false true := by
  cases a <;> cases b <;> cases d <;> cases e <;> simp [asked, ha, hb, hd, he, columns]
theorem wc_correct : ∀ args fs inp, Fine args fs inp → (∀ l ops, options [108, 119, 99, 109] [] [] args = some (l, ops) → fs.length = max 1 ops.length) →
    m (block args fs inp) = (spec args fs inp).1 :: (spec args fs inp).2 := by
  intro args fs inp h hf
  have op := fun q => opt_eq (f := 0x6d63776c) (w := 0) (F := [108, 119, 99, 109]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  have hfs := (block_at h).2.1
  have hx := h.size
  generalize block args fs inp = x at *
  have op0 := op 0
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at op0
  match ho : options [108, 119, 99, 109] [] [] args with
  | none =>
    rw [ho] at op0
    have zz : (optOf x 0x6d63776c 0 0).ops = 0 := op0
    rw [if_pos (by simp [zz])]; rfl
  | some (l, ops) =>
    rw [ho] at op0 op
    obtain ⟨p0, pw, pz, _⟩ := op0
    have hn := hf l ops ho
    rw [if_neg (by simpa using p0)]
    have gl := (op 108).given; have gw := (op 119).given; have gm := (op 109).given; have gc := (op 99).given
    simp only [show UInt8.toUInt64 108 = 108 from rfl, show UInt8.toUInt64 119 = 119 from rfl, show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 109 = 109 from rfl] at gl gw gc gm
    have flag : ∀ (p : UInt64) (q : UInt8) (k : UInt64), (p = 0 ↔ valueOf q l = none) → (if p == 0 then 0 else k) = if (valueOf q l).isSome then k else 0 := by
      intro p q k g
      cases v : valueOf q l with
      | none => rw [if_pos (by simpa using g.2 v)]; rfl
      | some a => rw [if_neg (by simpa using fun z => by simpa [v] using g.1 z)]; rfl
    rw [flag _ 108 1 gl, flag _ 119 2 gw, flag _ 109 4 gm, flag _ 99 8 gc]
    have hq := asked_eq l _ _ _ _ rfl rfl rfl rfl
    generalize (valueOf 108 l).isSome = a at *
    generalize (valueOf 119 l).isSome = b at *
    generalize (valueOf 109 l).isSome = d at *
    generalize (valueOf 99 l).isSome = e at *
    -- the mask and the columns, also when nothing is asked for
    obtain ⟨ba, bb, bd, be, ne, hm, hc⟩ : ∃ ba bb bd be : Bool, (ba || bb || bd || be) = true ∧
        (if ((if a then 1 else 0 : UInt64) + (if b then 2 else 0) + (if d then 4 else 0) + (if e then 8 else 0)) == 0 then 11
          else (if a then 1 else 0) + (if b then 2 else 0) + (if d then 4 else 0) + (if e then 8 else 0)) = mask ba bb bd be ∧ asked l = columns ba bb bd be := by
      rw [hq]
      cases a <;> cases b <;> cases d <;> cases e
      case false.false.false.false => exact ⟨true, true, false, true, rfl, by decide, rfl⟩
      all_goals exact ⟨_, _, _, _, rfl, by decide, rfl⟩
    have one : (mask ba bb bd be == 1 || mask ba bb bd be == 2 || mask ba bb bd be == 4 || mask ba bb bd be == 8) = true ↔ (columns ba bb bd be).length = 1 := by
      clear hm hc
      cases ba <;> cases bb <;> cases bd <;> cases be <;> simp (decide := true) at ne ⊢
    simp only [hm, hc]
    have fit : ∀ l : List (List UInt8), bytes l ≤ (l.flatMap (fun f => size4 f.length ++ f)).length := by
      intro l; induction l with
      | nil => simp [bytes]
      | cons f l ih => simp [bytes, size4] at ih ⊢; omega
    have small : bytes fs < 2 ^ 32 := by
      have := hfs.le; have := fit fs; simp only [List.length_append] at *; omega
    have width_eq : ∀ (t b v : UInt64), t.toNat = bytes fs → b.toNat = (if ops = [] ∨ [45] ∈ ops then 7 else 1) → (v = 0 ↔ ops.length ≤ 1) →
        (if (mask ba bb bd be == 1 || mask ba bb bd be == 2 || mask ba bb bd be == 4 || mask ba bb bd be == 8) && v == 0 then 1
          else if digitCount 20 t < b then b else digitCount 20 t).toNat = width (columns ba bb bd be) ops fs ∧ width (columns ba bb bd be) ops fs ≤ 20 := by
      intro t b v ht hb' hv
      have hd := digitCount_eq 20 t (Nat.lt_trans (UInt64.toNat_lt t) (by decide)) (by decide) (by decide)
      have hl := digits_len 19 t.toNat (by omega)
      have b7 : b.toNat ≤ 7 := by rw [hb']; split <;> omega
      rw [width]
      by_cases q : (columns ba bb bd be).length = 1 ∧ ops.length ≤ 1
      · rw [if_pos q, if_pos (by rw [Bool.and_eq_true]; exact ⟨one.2 q.1, by simpa using hv.2 q.2⟩)]; exact ⟨rfl, by omega⟩
      · rw [if_neg q, if_neg (fun r => by rw [Bool.and_eq_true] at r; exact q ⟨one.1 r.1, hv.1 (by simpa using r.2)⟩), ← hb', show (fs.map List.length).sum = t.toNat from ht.symm]
        by_cases r : digitCount 20 t < b
        · rw [if_pos r]; rw [UInt64.lt_iff_toNat_lt] at r; exact ⟨by omega, by omega⟩
        · rw [if_neg r]; rw [UInt64.lt_iff_toNat_lt] at r; exact ⟨by omega, by omega⟩
    cases ops with
    | nil =>
      have q : (optOf x 0x6d63776c 0 0).ops = argsEnd x := pw.nil_eq
      obtain ⟨f, rfl⟩ : ∃ f, fs = [f] := by
        match fs, hn with | [f], _ => exact ⟨f, rfl⟩
      obtain ⟨f1, _, _⟩ := file_at (f := f) (l := inp) (hfs.of_eq (by simp))
      have hc' := f1.size
      have hsz : (size x (argsEnd x)).toNat = f.length := by rwa [UInt64.add_comm (argsEnd x + 4), UInt64.add_sub_cancel] at hc'
      have eb : bytes [f] = f.length := by simp [bytes]
      have w := width_eq (size x (argsEnd x)) 7 0 (by rw [hsz, eb]) (by simp) (by simp)
      have hl' := newlines_eq f (len' x) x _ _ 0 f1 f1.fuel (by simp; omega)
      have hw' := wordCount_eq f (len' x) x _ _ 0 false f1 f1.fuel (by simp; have := small; omega)
      simp only [UInt64.toNat_zero, Nat.zero_add, Bool.false_eq_true, if_false] at hl' hw'
      have e1 : (if argsEnd x < argsEnd x then (if argEnd (len' x) x (argsEnd x) + 1 < argsEnd x then (1 : UInt64) else 0) else 0) = 0 :=
        if_neg (by rw [UInt64.lt_iff_toNat_lt]; omega)
      have e2 : (argsEnd x == argsEnd x) = true := beq_self_eq_true _
      simp only [q, e1, e2, if_true]
      rw [row_eq x _ _ _ _ (by rw [w.1]; exact w.2) ba bb bd be ne, w.1, hl', hw', hc']
      simp only [put, List.headD_cons]
      have e3 : (columns ba bb bd be).map (pick (f.count 10) (wordsIn false f) f.length) = (columns ba bb bd be).map (countOf f) := rfl
      rw [e3, hc]; simp
    | cons k rest =>
      have lt : (optOf x 0x6d63776c 0 0).ops < argsEnd x := (arg_step pw (pz k (by simp))).2.2.2
      have q : ¬ (optOf x 0x6d63776c 0 0).ops = argsEnd x := fun q => by simpa using (ops_end pw).1 q
      have fuel : (k :: rest).length ≤ len' x := by
        have w : ∀ l : List (List UInt8), l.length ≤ (words l).length := by
          intro l; induction l with
          | nil => simp
          | cons b l ih => simp [words] at ih ⊢; omega
        exact Nat.le_trans (w _) pw.fuel
      have len : (k :: rest).length = fs.length := by rw [hn]; simp
      have ht := sizes_eq (k :: rest) fs (len' x) _ _ 0 len pz pw hfs fuel (by simpa using small)
      simp only [UInt64.toNat_zero, Nat.zero_add] at ht
      have hd := dashed_eq (k :: rest) (len' x) _ pz pw fuel
      have hv : (if argEnd (len' x) x (optOf x 0x6d63776c 0 0).ops + 1 < argsEnd x then (1 : UInt64) else 0) = 0 ↔ (k :: rest).length ≤ 1 := by
        obtain ⟨_, _, g3, _⟩ := arg_step pw (pz k (by simp))
        cases rest with
        | nil => rw [if_neg (by rw [g3.nil_eq, UInt64.lt_iff_toNat_lt]; omega)]; simp
        | cons k2 rest =>
          rw [if_pos (arg_step g3 (pz k2 (by simp))).2.2.2]; simp
      have hb' : (if dashed (len' x) x (optOf x 0x6d63776c 0 0).ops (argsEnd x) == 1 then (7 : UInt64) else 1).toNat = (if (k :: rest) = [] ∨ [45] ∈ (k :: rest) then 7 else 1) := by
        rw [hd]
        by_cases r : [45] ∈ (k :: rest)
        · rw [if_pos r, if_pos (Or.inr r)]; rfl
        · rw [if_neg r, if_neg (show ¬ ((k :: rest) = [] ∨ [45] ∈ (k :: rest)) from fun t => t.elim (List.cons_ne_nil _ _) r)]; rfl
      have w := width_eq _ _ _ ht hb' hv
      have e2 : ((optOf x 0x6d63776c 0 0).ops == argsEnd x) = false := by simpa using q
      simp only [if_pos lt, e2, Bool.false_eq_true, if_false]
      rw [if_neg (show ¬ fs.length < (k :: rest).length by omega)]
      rw [each_eq _ (by rw [w.1]; exact w.2) ba bb bd be ne _ (k :: rest) fs _ _ _ _ _ _ _ len pz pw hfs fuel (by simpa using small) (by simpa using small) (by simpa using small), w.1]
      have e3 : (columns ba bb bd be).map (pick (fs.map (·.count 10)).sum (fs.map (wordsIn false)).sum (bytes fs)) = totals (columns ba bb bd be) fs := by
        unfold totals; refine List.map_congr_left fun c _ => ?_
        unfold pick countOf bytes
        split
        · rfl
        · split <;> rfl
      simp only [put, List.nil_append, UInt64.toNat_zero, Nat.zero_add, e3, hc]
      by_cases r : 1 < (k :: rest).length
      · rw [if_neg (fun s => by have := hv.1 s; omega), if_pos r]; simp
      · rw [if_pos (hv.2 (by omega)), if_neg r]; rfl

/-! examples as theorems on `spec` itself: an ordinary case (-l alone), an edge (default counters, one named operand), and an error, checked by the kernel -/
example : spec [[45, 108]] [] ("a b\nc\n".toUTF8.toList) = (0, "2\n".toUTF8.toList) := by decide +kernel
example : spec [[109, 121, 102, 105, 108, 101]] [[97, 10]] ("".toUTF8.toList) = (0, "1 1 2 myfile\n".toUTF8.toList) := by decide +kernel
example : spec [[97], [98]] [] ("".toUTF8.toList) = (1, []) := by decide +kernel
