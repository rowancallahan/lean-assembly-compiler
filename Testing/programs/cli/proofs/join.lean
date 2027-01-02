-- uses: Text Opts Files Same
/-- does the byte end a field? `none`: blanks (32 space, 9 tab), else one separator -/
def sep? (c : Option UInt8) (b : UInt8) : Bool := match c with | some c => b == c | none => b == 32 || b == 9
/-- the first field: blanks in front of it do not count -/
def noBlanks (c : Option UInt8) (l : List UInt8) : List UInt8 := if c = none then l.dropWhile (sep? c) else l
def key (c : Option UInt8) (l : List UInt8) : List UInt8 := (noBlanks c l).takeWhile fun b => !sep? c b
/-- the other fields, each with its separator; blanks one after the other become one space -/
def squeeze (c : Option UInt8) : Bool → List UInt8 → List UInt8
  | _, [] => []
  | after, b :: l => if c = none ∧ sep? c b then (if after then [] else [32]) ++ squeeze c true l else b :: squeeze c false l
def others (c : Option UInt8) (l : List UInt8) : List UInt8 := squeeze c false ((noBlanks c l).dropWhile fun b => !sep? c b)
/-- each line of the first text with each line of the second that has the same key; then, if `alone`, the line itself if there is none -/
def joined (c : Option UInt8) (both alone : Bool) (s t : List (List UInt8)) : List UInt8 :=
  s.flatMap fun a =>
    let same := t.filter fun b => key c a = key c b
    (if both then same.flatMap fun b => key c a ++ others c a ++ others c b ++ [10] else []) ++ (if alone ∧ same = [] then key c a ++ others c a ++ [10] else [])
/-- the one character of a value -/
def one? (a : List UInt8) : Option UInt8 := match a with | [c] => some c | _ => none
/-- 116 is `t`, 97 `a`, 118 `v`, 49 and 50 are `1` and `2` -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  let s := lines (files.getD 0 []); let t := lines (files.getD 1 [])
  match only (options [] [97, 116, 118] [] args) with
  | none => (1, [])
  | some l =>
    if has 116 l ∧ (valueOf 116 l).bind one? = none then (1, []) else
    let c := (valueOf 116 l).bind one?
    match valueOf 97 l, valueOf 118 l with
    | none, none => (0, joined c true false s t)
    | some [49], none => (0, joined c true true s t)
    | none, some [49] => (0, joined c false true s t)
    | none, some [50] => (0, joined c false true t s)
    | _, _ => (1, [])
/-- the separator as the program has it -/
def sepNum : Option UInt8 → UInt64 | some c => c.toUInt64 | none => 256
theorem lt256 (c : UInt8) : ¬ c.toUInt64 = 256 := fun q => by have := congrArg UInt64.toNat q; have := c.toNat_lt; simp at *; omega
theorem isSep_eq (c : Option UInt8) (b : UInt8) : isSep (sepNum c) b.toUInt64 = if sep? c b then 1 else 0 := by
  cases c with
  | none => simp [isSep, sepNum, sep?, lt256, eqn]
  | some c => simp [isSep, sepNum, sep?, lt256, u8c]
theorem num_none (c : Option UInt8) : (sepNum c == 256) = decide (c = none) := by cases c <;> simp [sepNum, lt256]
theorem fieldStart_eq (c : Option UInt8) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64), Seg x i j l → l.length ≤ n → Seg x (fieldStart n x (sepNum c) i j) j (noBlanks c l) := by
  induction l with
  | nil => intro n x i j h _; have : noBlanks c [] = [] := by simp [noBlanks]
           rw [this]; cases n <;> simp [fieldStart, h.nil, h]
  | cons b l ih =>
    intro n x i j h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [fieldStart, num_none, g1, g2, isSep_eq, bit, decide_true, Bool.and_true]
    by_cases q : c = none
    · subst q; have q := rfl (a := (none : Option UInt8))
      by_cases r : sep? none b
      · rw [if_pos (by simp [r])]; have := ih n x _ j g3 (by simpa using hn)
        rw [noBlanks, if_pos q] at this ⊢; rw [List.dropWhile_cons, if_pos r]; exact this
      · rw [if_neg (by simp [r]), noBlanks, if_pos q, List.dropWhile_cons, if_neg r]; exact h
    · rw [if_neg (by simp [q]), noBlanks, if_neg q]; exact h
theorem fieldEnd_eq (c : Option UInt8) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64), Seg x i j l → l.length ≤ n →
    Seg x i (fieldEnd n x (sepNum c) i j) (l.takeWhile fun b => !sep? c b) ∧ Seg x (fieldEnd n x (sepNum c) i j) j (l.dropWhile fun b => !sep? c b) := by
  induction l with
  | nil => intro n x i j h _; have : fieldEnd n x (sepNum c) i j = i := by cases n <;> simp [fieldEnd, h.nil]
           rw [this]; exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
  | cons b l ih =>
    intro n x i j h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    have z : ((if sep? c b then 1 else 0 : UInt64) == 0) = !sep? c b := by cases sep? c b <;> rfl
    simp only [fieldEnd, g1, g2, isSep_eq, z, decide_true, Bool.true_and]
    by_cases r : sep? c b
    · rw [if_neg (by simp [r]), List.takeWhile_cons, List.dropWhile_cons, if_neg (by simp [r]), if_neg (by simp [r])]
      exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
    · rw [if_pos (by simp [r]), List.takeWhile_cons, List.dropWhile_cons, if_pos (by simp [r]), if_pos (by simp [r])]
      obtain ⟨k1, k2⟩ := ih n x _ j g3 (by simpa using hn)
      exact ⟨Seg.join (a := [b]) ⟨h.1, h.2.1.trans (by rw [g3.2.1]; simp), h.cons.2.2.2.symm, by have := g3.le; omega⟩ k1, k2⟩
theorem rest_eq (c : Option UInt8) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (s : Bool) (i j : UInt64) (o : List UInt8), Seg x i j l → l.length ≤ n → rest n x (sepNum c) (if s then 1 else 0) i j o = o ++ squeeze c s l := by
  induction l with
  | nil => intro n x s i j o h _; cases n <;> simp [rest, h.nil, squeeze]
  | cons b l ih =>
    intro n x s i j o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    rw [rest, if_neg (by simp [g1])]
    simp only [num_none, g2, isSep_eq, bit, squeeze]
    have h1 := fun o => ih n x true (i + 1) j o g3 (by simpa using hn)
    have h0 := fun o => ih n x false (i + 1) j o g3 (by simpa using hn)
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h0
    by_cases q : c = none ∧ sep? c b
    · rw [if_pos (by simp [q.1]; rw [← q.1]; exact q.2), if_pos q, h1]; cases s <;> simp [put]
    · rw [if_neg (by simpa using q), if_neg q, h0]; simp [put]
/-- the fields of a line in the block -/
theorem line_fields {x i j l} (c : Option UInt8) (h : Seg x i j l) :
    Seg x (fieldStart (len' x) x (sepNum c) i j) (fieldEnd (len' x) x (sepNum c) (fieldStart (len' x) x (sepNum c) i j) j) (key c l) ∧
    ∀ o, rest (len' x) x (sepNum c) 0 (fieldEnd (len' x) x (sepNum c) (fieldStart (len' x) x (sepNum c) i j) j) j o = o ++ others c l := by
  have h1 := fieldStart_eq c l _ x i j h h.fuel
  obtain ⟨h2, h3⟩ := fieldEnd_eq c _ _ x _ j h1 h1.fuel
  exact ⟨h2, fun o => rest_eq c _ _ x false _ j o h3 h3.fuel⟩
theorem pairs_eq (c : Option UInt8) {x p q j a} (hk : Seg x p q (key c a)) (hr : ∀ o, rest (len' x) x (sepNum c) 0 q j o = o ++ others c a) (f : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (k : UInt64) (o : List UInt8), Seg x k f l → l.length ≤ n →
      pairs n x (sepNum c) p q j k f o = o ++ ((lines l).filter fun b => key c a = key c b).flatMap (fun b => key c a ++ others c a ++ others c b ++ [10]) ∧
      found n x (sepNum c) p q k f = if (lines l).filter (fun b => key c a = key c b) = [] then 0 else 1 := by
  induction l using byLines with
  | nil => intro n k o h _; cases n <;> simp [pairs, found, h.nil, lines_nil]
  | more l hl ih =>
    intro n k o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) hn))
    obtain ⟨b, l', g1, _, g3, g4, g5, _⟩ := line_step h hl
    obtain ⟨k1, k2⟩ := line_fields c g4
    have ih := fun o => ih l' g3 n _ o g5 (by omega)
    simp only [pairs, found, h.pos hl, decide_true, Bool.not_true, Bool.false_eq_true, if_false, same_seg hk k1, copy_all hk, hr, k2, g1]
    by_cases r : key c a = key c b
    · have fc : (b :: lines l').filter (fun b => key c a = key c b) = b :: (lines l').filter (fun b => key c a = key c b) := by rw [List.filter_cons, if_pos (by simpa using r)]
      rw [fc]
      simp only [if_pos r, beq_self_eq_true, if_true, (ih _).1]
      exact ⟨by simp [put], by simp⟩
    · have fc : (b :: lines l').filter (fun b => key c a = key c b) = (lines l').filter (fun b => key c a = key c b) := by rw [List.filter_cons, if_neg (by simpa using r)]
      rw [fc]
      simp only [if_neg r, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false]; exact ih o
theorem go_eq (c : Option UInt8) (both alone : Bool) {x k f t} (ht : Seg x k f t) (e : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (i : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → go n x (sepNum c) (if both then 1 else 0) (if alone then 1 else 0) i e k f o = o ++ joined c both alone (lines l) (lines t) := by
  induction l using byLines with
  | nil => intro n i o h _; cases n <;> simp [go, h.nil, lines_nil, joined]
  | more l hl ih =>
    intro n i o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) hn))
    obtain ⟨b, l', g1, _, g3, g4, g5, _⟩ := line_step h hl
    obtain ⟨k1, k2⟩ := line_fields c g4
    have pr := fun o => pairs_eq c k1 k2 f t (len' x) k o ht ht.fuel
    rw [go, if_neg (by simp [h.pos hl])]
    simp only [bit, (pr o).1, (pr o).2, copy_all k1, k2]
    rw [ih l' g3 n _ _ g5 (by omega), g1]
    simp only [joined, List.flatMap_cons]
    rw [← List.append_assoc]; congr 1
    by_cases r : (lines t).filter (fun d => key c b = key c d) = []
    · cases both <;> cases alone <;> simp [r, put]
    · cases both <;> cases alone <;> simp [r]
theorem single_eq {x p j a} (h : Seg x p j a) (h0 : rd x j = 0) (hz : 0 ∉ a) : single x p = match one? a with | some c => c.toUInt64 | none => 0 := by
  match a, h, hz with
  | [], h, _ => rw [single, h.nil_eq, h0]; rfl
  | [c], h, hz =>
    simp only [List.mem_singleton] at hz
    obtain ⟨_, g2, g3, _⟩ := h.cons
    rw [single, g2, g3.nil_eq, h0]; simp [one?, zero8, Ne.symm hz]
  | c :: d :: t, h, hz =>
    simp only [List.mem_cons, not_or] at hz
    obtain ⟨_, g2, g3, _⟩ := h.cons
    rw [single, g3.cons.2.1]; simp [one?, zero8, Ne.symm hz.2.1]
theorem join_correct : Correct m spec 2 := by
  intro args fs inp hf h
  obtain ⟨f, g, rfl⟩ : ∃ f g, fs = [f, g] := by
    match fs, hf with | [f, g], _ => exact ⟨f, g, rfl⟩
  have op := fun q => opt_eq (f := 0) (w := 0x766174) (F := []) (W := [97, 116, 118]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  generalize block args [f, g] inp = x at *
  rw [m, spec]
  rcases (op 0).start hb (by decide) with ⟨l, ho, h1⟩ | ⟨h1, ho⟩
  · rw [ho] at op ⊢
    have h1 : (optOf x 0 0x766174 0).ops = argsEnd x := h1
    have fl : ∀ q : UInt8, optVal x q.toUInt64 = 0 ↔ valueOf q l = none := fun q => (op q).given
    have vl : ∀ (q : UInt8) (a), valueOf q l = some a → optVal x q.toUInt64 ≠ 0 ∧ 0 ∉ a ∧ single x (optVal x q.toUInt64) = match one? a with | some c => c.toUInt64 | none => 0 := fun q a hv => by
      obtain ⟨n0, a0, j, a1, a2⟩ := (op q).value hv (by simp)
      exact ⟨n0, a0, single_eq a1 a2 a0⟩
    have ft := fl 116; have fa := fl 97; have fv := fl 118; have vt := vl 116; have va := vl 97; have vv := vl 118
    simp only [show UInt8.toUInt64 116 = 116 from rfl, show UInt8.toUInt64 97 = 97 from rfl, show UInt8.toUInt64 118 = 118 from rfl] at ft fa fv vt va vv
    -- the separator
    have sepr : (if has 116 l ∧ (valueOf 116 l).bind one? = none then (if optVal x 116 == 0 then 256 else single x (optVal x 116) : UInt64) = 0
        else (if optVal x 116 == 0 then 256 else single x (optVal x 116) : UInt64) = sepNum ((valueOf 116 l).bind one?) ∧ sepNum ((valueOf 116 l).bind one?) ≠ 0) := by
      cases hv : valueOf 116 l with
      | none => simp [has, hv, ft.2 hv, sepNum]
      | some a =>
        obtain ⟨n0, a0, v1⟩ := vt a hv
        have h1 : has 116 l = true := by simp [has, hv]
        simp only [h1, true_and, Option.bind_some, if_neg (show ¬ (optVal x 116 == 0) = true by simpa using n0), v1]
        cases ho : one? a with
        | none => simp
        | some c =>
          have : c ≠ 0 := by
            intro q; subst q; match a, ho, a0 with | [_], ho, a0 => simp [one?] at ho; subst ho; simp at a0
          simp [sepNum, zero8, this]
    simp only [h1, bne_self_eq_false, Bool.false_eq_true, if_false, show only (some (l, ([] : List (List UInt8)))) = some l from rfl]
    by_cases c1 : has 116 l ∧ (valueOf 116 l).bind one? = none
    · rw [if_pos c1] at sepr ⊢; rw [if_pos (by simp only [sepr]; rfl)]; rfl
    · rw [if_neg c1] at sepr ⊢; obtain ⟨s1, s2⟩ := sepr
      simp only [s1]
      generalize (valueOf 116 l).bind one? = c at *
      have r1 := fun both alone => go_eq c both alone p2 _ f (len' x) _ [0] p1 p1.fuel
      have r2 := fun both alone => go_eq c both alone p1 _ g (len' x) _ [0] p2 p2.fuel
      have a1 := r1 true false; have a2 := r1 true true; have a3 := r1 false true; have a4 := r2 false true
      simp only [Bool.false_eq_true, if_false, if_true] at a1 a2 a3 a4
      -- values that are not `1` or `2`
      have num : ∀ a : List UInt8, 0 ∉ a → ((match one? a with | some c => c.toUInt64 | none => 0 : UInt64) = 49 ↔ a = [49]) ∧ ((match one? a with | some c => c.toUInt64 | none => 0 : UInt64) = 50 ↔ a = [50]) ∧ ((match one? a with | some c => c.toUInt64 | none => 0 : UInt64) ≠ 1000) := by
        intro a _; match a with
        | [] => simp [one?]
        | [c] => have : ¬ c.toUInt64 = 1000 := fun q => by have := congrArg UInt64.toNat q; have := c.toNat_lt; simp at *; omega
                 simp [one?, eqn, this]
        | c :: d :: t => simp [one?]
      cases ha : valueOf 97 l with
      | none =>
        cases hv : valueOf 118 l with
        | none => simp [fa.2 ha, fv.2 hv, s2, put, a1]
        | some b =>
          obtain ⟨n0, b0, v1⟩ := vv b hv
          obtain ⟨m1, m2, m3⟩ := num b b0
          rw [← v1] at m1 m2 m3
          by_cases b1 : b = [49]
          · subst b1; simp [fa.2 ha, n0, m1.2 rfl, s2, put, a3]
          · by_cases b2 : b = [50]
            · subst b2; simp [fa.2 ha, n0, m2.2 rfl, s2, put, a4]
            · rw [if_pos (by simp [fa.2 ha, n0, m3, mt m1.1 b1, mt m2.1 b2])]
              split <;> simp_all [put]
      | some a =>
        obtain ⟨n0, b0, v1⟩ := va a ha
        obtain ⟨m1, _, _⟩ := num a b0
        rw [← v1] at m1
        cases hv : valueOf 118 l with
        | some b => rw [if_pos (by simp [(vv b hv).1, n0])]; split <;> simp_all [put]
        | none =>
          by_cases b1 : a = [49]
          · subst b1; simp [fv.2 hv, n0, m1.2 rfl, s2, put, a2]
          · rw [if_pos (by simp [n0, mt m1.1 b1])]; split <;> simp_all [put]
  · have h1 : ((optOf x 0 0x766174 0).ops != argsEnd x) = true := h1
    rw [if_pos h1, ho]; rfl
