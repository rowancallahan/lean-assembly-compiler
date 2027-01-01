-- uses: Text Opts Lit Class Slice
/-- the character behind a backslash: 97 `a`, 98 `b`, 102 `f`, 110 `n`, 114 `r`, 116 `t`, 118 `v`; every other is itself -/
def escaped (c : UInt8) : UInt8 := if c = 110 then 10 else if c = 116 then 9 else if c = 97 then 7 else if c = 98 then 8 else if c = 102 then 12 else if c = 114 then 13 else if c = 118 then 11 else c
def octal? (c : UInt8) : Bool := 48 ≤ c && c ≤ 55
/-- the first character of a SET and the rest: 92 is a backslash; after it up to three octal digits, below 256 -/
def oneOf : List UInt8 → UInt8 × List UInt8
  | [] => (0, [])
  | c :: [] => (c, [])
  | c :: a :: l =>
    if c ≠ 92 then (c, a :: l) else if !octal? a then (escaped a, l) else match l with
    | [] => (a - 48, [])
    | b :: l => if !octal? b then (a - 48, b :: l) else match l with
      | [] => ((a - 48) * 8 + (b - 48), [])
      | d :: l => if !octal? d || 51 < a then ((a - 48) * 8 + (b - 48), d :: l) else (((a - 48) * 8 + (b - 48)) * 8 + (d - 48), l)
/-- the characters from `c` on, `n` of them; all 256 -/
def upFrom : Nat → UInt8 → List UInt8
  | 0, _ => []
  | n + 1, c => c :: upFrom n (c + 1)
def allChars : List UInt8 := upFrom 256 0
/-- what stands behind a `-` (45), if that is not the end -/
def behindMinus : List UInt8 → Option (List UInt8)
  | b :: d :: r => if b = 45 then some (d :: r) else none
  | _ => none
/-- the digits to base `b` in front, as a number that stays at 100000, and the rest -/
def countOf (b : UInt8) : Nat → List UInt8 → Nat × List UInt8
  | w, [] => (w, [])
  | w, c :: l => if 48 ≤ c ∧ c < 48 + b then countOf b (min (w * b.toNat + (c.toNat - 48)) 100000) l else (w, c :: l)
/-- the count and the `]` (93) behind `[c*` -/
def closed (c : UInt8) : Nat × List UInt8 → Option (UInt8 × Nat × List UInt8)
  | (n, 93 :: rest) => some (c, n, rest)
  | _ => none
/-- the `*` (42) and what follows it; the count is octal behind a 0 (48) -/
def starred (c : UInt8) : List UInt8 → Option (UInt8 × Nat × List UInt8)
  | 42 :: r => closed c (countOf (if r.head? = some 48 then 8 else 10) 0 r)
  | _ => none
/-- `[c*n]` in front (91 is `[`): c, n and the rest -/
def repeatOf : List UInt8 → Option (UInt8 × Nat × List UInt8)
  | 91 :: t => if t = [] then none else starred (oneOf t).1 (oneOf t).2
  | _ => none
/-- the `=]` (61, 93) behind `[=c` -/
def equalled (c : UInt8) : List UInt8 → Option (UInt8 × List UInt8)
  | 61 :: 93 :: rest => some (c, rest)
  | _ => none
/-- `[=c=]` in front: c and the rest -/
def equalOf : List UInt8 → Option (UInt8 × List UInt8)
  | 91 :: 61 :: t => if t = [] then none else equalled (oneOf t).1 (oneOf t).2
  | _ => none
/-- the characters of a SET: those before a `[c*]`, and with one, c and those behind it -/
abbrev Chars := List UInt8 × Option (UInt8 × List UInt8)
def front (P : List UInt8) (s : Chars) : Chars := (P ++ s.1, s.2)
/-- `[:`, small letters and `:]` in front: the name of a class -/
def namedClass : List UInt8 → Bool
  | 91 :: 58 :: t => [58, 93].isPrefixOf (t.dropWhile fun c => 97 ≤ c && c ≤ 122)
  | _ => false
/-- `none`: a class that there is not, a range like c-a, or a `[c*n]` that is not allowed. r: 0 no `[c*n]`, 1 all, 2 no `[c*]`.
`n` is at least the length of the text -/
def chars : Nat → Nat → List UInt8 → Option Chars
  | _, _, [] => some ([], none)
  | _, 0, _ => some ([], none)
  | r, n + 1, l =>
    match classes.find? fun k => k.1.isPrefixOf l with
    | some k => (chars r n (l.drop k.1.length)).map (front (allChars.filter k.2))
    | none => if namedClass l then none else match equalOf l with
      | some (c, t) => (chars r n t).map (front [c])
      | none => match repeatOf l with
        | some (c, k, t) =>
          if r = 0 ∨ 65536 < k ∨ (k = 0 ∧ r ≠ 1) then none
          else if k = 0 then (chars 2 n t).map fun s => ([], some (c, s.1))
          else (chars r n t).map (front (List.replicate k c))
        | none =>
          let (c, t) := oneOf l
          match behindMinus t with
          | some t => let (e, t) := oneOf t; if e < c then none else (chars r n t).map (front (upFrom (e.toNat + 1 - c.toNat) c))
          | none => (chars r n t).map (front [c])
/-- the entries of a SET: one for each character and one for a `[c*]` -/
def size (s : Chars) : Nat := s.1.length + (s.2.map fun p => p.2.length + 1).getD 0
/-- a `[c*]` filled up, so that there are `n` characters, if `n` is more than the others -/
def filled (n : Nat) (s : Chars) : List UInt8 :=
  match s.2 with
  | none => s.1
  | some (c, z) => s.1 ++ List.replicate (n - (s.1.length + z.length)) c ++ z
/-- what `b` becomes: the character of `B` at the last place where `b` is in `A`; the last one of `B`, if `B` is too short -/
def changed (A B : List UInt8) (b : UInt8) : UInt8 := A.zipIdx.foldl (fun r p => if p.1 = b then B.getD p.2 (B.getLastD 0) else r) b
/-- the text without the characters `gone`, changed by `to`; equal ones of `twin` in a row become one (`p` is the one before) -/
def run (gone : UInt8 → Bool) (to : UInt8 → UInt8) (twin : UInt8 → Bool) (p : Option UInt8) : List UInt8 → List UInt8
  | [] => []
  | b :: l => if gone b then run gone to twin p l else if some (to b) = p ∧ twin (to b) then run gone to twin p l else to b :: run gone to twin (some (to b)) l
/-- 99 is `c`, 67 `C`, 100 `d`, 115 `s`. One SET with -d or -s, two without -d or with both -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [99, 67, 100, 115] [] [] args with
  | some (l, v :: ws) =>
    let d := has 100 l
    let s := has 115 l
    if 1 < ws.length ∨ (ws = [] ∧ d = s) ∨ (ws ≠ [] ∧ d ∧ !s) then (1, []) else
    match chars 0 v.length v, chars (if d then 2 else 1) (ws.headD []).length (ws.headD []) with
    | some A, some B =>
      if 65536 < A.1.length ∨ 65536 < size B then (1, []) else
      let A := if has 99 l || has 67 l then allChars.filter (· ∉ A.1) else A.1
      let B := filled A.length B
      if ws ≠ [] ∧ !d ∧ B = [] then (1, []) else
      (0, run (fun b => d && b ∈ A) (if ws ≠ [] ∧ !d then changed A B else id) (fun b => s && b ∈ (if ws = [] then A else B)) none inp)
    | _, _ => (1, [])
  | _ => (1, [])
/-! ## The SETs -/
theorem octal_eq : ∀ a : UInt8, (octal a.toUInt64 == 0) = !octal? a := allBytes (by decide)
theorem named_eq : ∀ a : UInt8, named a.toUInt64 = (escaped a).toUInt64 := allBytes (by decide)
theorem step3 (i : UInt64) : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
theorem step4 (i : UInt64) : i + 3 + 1 = i + 4 := by rw [UInt64.add_assoc]; rfl
theorem oct2 (a b : UInt8) (ha : octal? a) (hb : octal? b) : (a.toUInt64 - 48) * 8 + (b.toUInt64 - 48) = ((a - 48) * 8 + (b - 48)).toUInt64 := by
  simp [octal?, UInt8.le_iff_toNat_le] at ha hb
  apply UInt64.toNat_inj.1
  have h1 : (a.toUInt64 - 48).toNat = a.toNat - 48 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
  have h2 : (b.toUInt64 - 48).toNat = b.toNat - 48 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
  have h3 : (a - 48).toNat = a.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  have h4 : (b - 48).toNat = b.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  rw [UInt64.toNat_add, UInt64.toNat_mul, h1, h2, UInt8.toNat_toUInt64, UInt8.toNat_add, UInt8.toNat_mul, h3, h4]; simp; omega
theorem oct1 (a : UInt8) (ha : octal? a) : a.toUInt64 - 48 = (a - 48).toUInt64 := by
  simp [octal?, UInt8.le_iff_toNat_le] at ha
  have h3 : (a - 48).toNat = a.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, h3]; simp
theorem oct3 (e d : UInt8) (he : e.toNat < 32) (hd : octal? d) : e.toUInt64 * 8 + (d.toUInt64 - 48) = (e * 8 + (d - 48)).toUInt64 := by
  rw [oct1 d hd]; simp [octal?, UInt8.le_iff_toNat_le] at hd
  have h3 : (d - 48).toNat = d.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_add, UInt8.toNat_mul, h3]; simp; omega
theorem one_eq {x i j l} (hl : l ≠ []) (h0 : 0 ∉ l) (h : Seg x i j l) (hj : rd x j = 0) : (one x i).c = (oneOf l).1.toUInt64 ∧ Seg x (one x i).to j (oneOf l).2 ∧ 0 ∉ (oneOf l).2 ∧ (oneOf l).2.length < l.length := by
  match l, hl with
  | [c], _ =>
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    have : rd x (i + 1) = 0 := by rw [g3.nil_eq]; exact hj
    simp only [one, this, beq_self_eq_true, Bool.or_true, if_true, oneOf]; exact ⟨g2, g3, by simp, by simp⟩
  | c :: a :: l, _ =>
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    obtain ⟨k1, k2, k3, _⟩ := g3.cons
    simp only [List.mem_cons, not_or] at h0
    rw [step2] at k3
    have ha : (a.toUInt64 == 0) = false := by simp [zero8, Ne.symm h0.2.1]
    simp only [one, g2, k2, ha, Bool.or_false]
    by_cases hc : c = 92
    · subst hc
      rw [if_neg (by decide), octal_eq]
      cases o1 : octal? a
      · simp only [oneOf, o1, ne_eq, not_true_eq_false, if_false, Bool.not_false, if_true, named_eq]; exact ⟨trivial, k3, h0.2.2, by simp; omega⟩
      · cases l with
        | nil =>
          have : rd x (i + 2) = 0 := by rw [k3.nil_eq]; exact hj
          simp only [oneOf, o1, this, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, show (octal 0 == 0) = true from rfl, if_true, oct1 a o1]
          exact ⟨trivial, k3, by simp, by simp⟩
        | cons b l =>
          obtain ⟨m1, m2, m3, _⟩ := k3.cons
          simp only [List.mem_cons, not_or] at h0
          rw [step3] at m3
          rw [m2, octal_eq]
          cases o2 : octal? b
          · simp only [oneOf, o1, o2, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, oct1 a o1]
            exact ⟨trivial, k3, by simp only [List.mem_cons, not_or]; exact h0.2.2, by simp⟩
          · cases l with
            | nil =>
              have : rd x (i + 3) = 0 := by rw [m3.nil_eq]; exact hj
              simp only [oneOf, o1, o2, this, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, show (octal 0 == 0) = true from rfl, Bool.true_or, if_true, oct2 a b o1 o2]
              exact ⟨trivial, m3, by simp, by simp⟩
            | cons d l =>
              obtain ⟨n1, n2, n3, _⟩ := m3.cons
              simp only [List.mem_cons, not_or] at h0
              rw [step4] at n3
              rw [n2, octal_eq]
              have hd : decide ((51 : UInt64) < a.toUInt64) = decide (51 < a) := by simp [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt]
              rw [hd]
              by_cases q : (!octal? d || decide (51 < a)) = true
              · simp only [oneOf, o1, o2, q, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, if_true, oct2 a b o1 o2]
                exact ⟨trivial, m3, by simp only [List.mem_cons, not_or]; exact h0.2.2.2, by simp⟩
              · have q' := q; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at q'
                have small : ((a - 48) * 8 + (b - 48)).toNat < 32 := by
                  have h := oct2 a b o1 o2
                  have hv := congrArg UInt64.toNat h
                  have e1 := oct1 a o1; have e2 := oct1 b o2
                  simp [octal?, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at o1 o2 q'
                  rw [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega)), UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
                simp only [oneOf, o1, o2, q, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, oct2 a b o1 o2, oct3 _ d small q'.1]
                exact ⟨trivial, n3, h0.2.2.2.2, by simp; omega⟩
    · rw [if_pos (by simp [eqn, hc])]
      simp only [oneOf, ne_eq, hc, not_false_eq_true, if_true]; exact ⟨trivial, g3, by simp only [List.mem_cons, not_or]; exact h0.2, by simp⟩
/-- characters as numbers in a buffer -/
def nums (l : List UInt8) : Buf := l.map UInt8.toUInt64
theorem next_char (c : UInt8) (h : c ≠ 255) : c.toUInt64 + 1 = (c + 1).toUInt64 := by revert h; revert c; exact allBytes (by decide)
theorem classAll_eq {k : UInt64} {p : UInt8 → Bool} (hp : ∀ c : UInt8, (inClass k c.toUInt64 == 1) = p c) (n : Nat) : ∀ (c : UInt8) (b : Buf), c.toNat + n ≤ 256 → classAll n k c.toUInt64 b = b ++ nums ((upFrom n c).filter p) := by
  induction n with
  | zero => intro c b _; simp [classAll, upFrom, nums]
  | succ n ih =>
    intro c b hc
    have next : ∀ b, classAll n k (c.toUInt64 + 1) b = b ++ nums ((upFrom n (c + 1)).filter p) := by
      intro b; cases n with
      | zero => simp [classAll, upFrom, nums]
      | succ n =>
        have : c ≠ 255 := fun q => by subst q; have : UInt8.toNat 255 = 255 := rfl; omega
        rw [next_char c this]; refine ih (c + 1) b ?_
        rw [UInt8.toNat_add]; simp; omega
    rw [classAll, upFrom, hp, next, next, List.filter_cons]; cases p c <;> simp [nums, bpush]
theorem range_eq (d : UInt8) (n : Nat) : ∀ (c : UInt8) (b : Buf), d.toNat + 1 - c.toNat ≤ n → range n c.toUInt64 d.toUInt64 b = b ++ nums (upFrom (d.toNat + 1 - c.toNat) c) := by
  induction n with
  | zero => intro c b h; rw [show d.toNat + 1 - c.toNat = 0 by omega]; simp [range, upFrom, nums]
  | succ n ih =>
    intro c b hc
    rw [range]
    by_cases h : c ≤ d
    · rw [if_pos (by rw [le8]; exact h)]; rw [UInt8.le_iff_toNat_le] at h
      rw [show d.toNat + 1 - c.toNat = (d.toNat - c.toNat) + 1 by omega, upFrom]
      by_cases q : c = 255
      · subst q
        have hd := d.toNat_lt
        have : ∀ b, range n (UInt8.toUInt64 255 + 1) d.toUInt64 b = b := by
          intro b; cases n with
          | zero => rfl
          | succ n => rw [range, if_neg (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
        rw [this, show d.toNat - UInt8.toNat 255 = 0 by simp at h ⊢; omega]; simp [upFrom, nums, bpush]
      · have e1 : (c + 1).toNat = c.toNat + 1 := by
          have : c.toNat ≠ 255 := fun r => q (UInt8.toNat_inj.1 r)
          have := c.toNat_lt; rw [UInt8.toNat_add]; simp; omega
        rw [next_char c q, ih (c + 1) _ (by omega), show d.toNat + 1 - (c + 1).toNat = d.toNat - c.toNat by omega]; simp [nums, bpush]
    · rw [if_neg (by rw [le8]; exact h)]; rw [UInt8.le_iff_toNat_le] at h; rw [show d.toNat + 1 - c.toNat = 0 by omega]; simp [upFrom, nums]
theorem upFrom_length (n : Nat) : ∀ c, (upFrom n c).length = n := by induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; simp [upFrom, ih]
/-! ## `[=c=]` and `[c*n]` -/
def enc (s : Chars) : Buf := nums s.1 ++ match s.2 with | none => [] | some (c, z) => (1000 + c.toUInt64) :: nums z
theorem enc_len (s : Chars) : (enc s).length = size s := by
  obtain ⟨a, b⟩ := s; cases b <;> simp [enc, size, nums]
theorem enc_front (P : List UInt8) (s : Chars) : enc (front P s) = nums P ++ enc s := by
  obtain ⟨a, b⟩ := s; cases b <;> simp [enc, front, nums]
theorem copies_eq (x : List UInt8) (c : UInt64) (n : Nat) : ∀ (k : UInt64) (b : Buf), k.toNat ≤ n → copies n x c k b = b ++ List.replicate k.toNat c := by
  induction n with
  | zero => intro k b h; simp [copies, show k.toNat = 0 by omega]
  | succ n ih =>
    intro k b h
    rw [copies]
    by_cases q : k = 0
    · subst q; simp
    · have p : 0 < k.toNat := Nat.pos_of_ne_zero fun z => q (UInt64.toNat_inj.1 z)
      have e : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
      rw [if_neg (by simpa using q), ih _ _ (by omega), e]
      have : List.replicate k.toNat c = c :: List.replicate (k.toNat - 1) c := by rw [← List.replicate_succ]; congr 1; omega
      rw [this]; simp [bpush]
theorem count_eq (b : UInt8) (hb : b = 8 ∨ b = 10) : ∀ (l : List UInt8) (n : Nat) (x : List UInt8) (i j w : UInt64) (W : Nat), 0 ∉ l → Seg x i j l → rd x j = 0 → l.length ≤ n → w.toNat = W → W ≤ 100000 →
    (count n x b.toUInt64 i w).c.toNat = (countOf b W l).1 ∧ Seg x (count n x b.toUInt64 i w).to j (countOf b W l).2 ∧ 0 ∉ (countOf b W l).2 ∧ (countOf b W l).2.length ≤ l.length := by
  have digit : ∀ c : UInt8, (decide ((48 : UInt64) ≤ c.toUInt64) && decide (c.toUInt64 < 48 + b.toUInt64)) = decide (48 ≤ c ∧ c < 48 + b) := by
    rcases hb with rfl | rfl <;> exact allBytes (by decide)
  intro l
  induction l with
  | nil =>
    intro n x i j w W _ h hj _ hw _
    cases n with
    | zero => exact ⟨hw, h, by simp [countOf], Nat.le_refl _⟩
    | succ n =>
      have e : rd x i = 0 := by rw [h.nil_eq, hj]
      have : ¬ (decide ((48 : UInt64) ≤ rd x i) && decide (rd x i < 48 + b.toUInt64)) = true := by rw [e]; simp [UInt64.le_iff_toNat_le]
      rw [count, if_neg this]; exact ⟨hw, h, by simp [countOf], Nat.le_refl _⟩
  | cons c l ih =>
    intro n x i j w W h0 h hj hn hw hW
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.mem_cons, not_or] at h0
      rw [count, countOf, g2, digit]
      by_cases q : 48 ≤ c ∧ c < 48 + b
      · rw [if_pos (by simpa using q), if_pos q]; simp only []
        have cv : 48 ≤ c.toNat ∧ c.toNat < 48 + b.toNat := by
          have q' := q; rw [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_add] at q'
          rcases hb with rfl | rfl <;> simpa using q'
        have bb : b.toNat ≤ 10 := by rcases hb with rfl | rfl <;> decide
        have dv : (c.toUInt64 - 48).toNat = c.toNat - 48 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        have wb : W * b.toNat ≤ 100000 * 10 := Nat.mul_le_mul hW bb
        have uv : (w * b.toUInt64 + (c.toUInt64 - 48)).toNat = W * b.toNat + (c.toNat - 48) := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, dv, UInt8.toNat_toUInt64, hw]; omega
        have nv : (if 100000 < w * b.toUInt64 + (c.toUInt64 - 48) then 100000 else w * b.toUInt64 + (c.toUInt64 - 48) : UInt64).toNat = min (W * b.toNat + (c.toNat - 48)) 100000 := by
          split <;> rename_i z <;> rw [lt64, uv] at z
          · simp at z ⊢; omega
          · rw [uv]; simp at z; omega
        obtain ⟨r1, r2, r3, r4⟩ := ih n x (i + 1) j _ _ h0.2 g3 hj (by simpa using hn) nv (Nat.min_le_right _ _)
        exact ⟨r1, r2, r3, Nat.le_succ_of_le r4⟩
      · rw [if_neg (by simpa using q), if_neg q]
        exact ⟨hw, h, by simp only [List.mem_cons, not_or]; exact h0, Nat.le_refl _⟩
theorem repeated_eq {x i j c t} (h0 : 0 ∉ c :: t) (h : Seg x i j (c :: t)) (hj : rd x j = 0) :
    match repeatOf (c :: t) with
    | some (d, n, r) => (repeated x i).k = 2 ∧ (repeated x i).c = d.toUInt64 ∧ (repeated x i).n.toNat = n ∧ Seg x (repeated x i).to j r ∧ 0 ∉ r ∧ r.length < (c :: t).length
    | none => (repeated x i).k = 0 := by
  have no : ∀ {p : Bool}, p = true → ∀ (y : Br), (if p = true then ({ k := 0, c := 0, n := 0, to := 0 } : Br) else y).k = 0 := by
    intro p h y; rw [if_pos h]
  obtain ⟨_, g2, g3, _⟩ := h.cons
  simp only [List.mem_cons, not_or] at h0
  by_cases hc : c = 91
  case neg =>
    have e : repeatOf (c :: t) = none := by unfold repeatOf; split <;> simp_all
    rw [e]; unfold repeated; simp only []; exact no (by rw [g2]; simp [eqn, hc]) _
  subst hc
  have p1 : (rd x i != 91) = false := by rw [g2]; rfl
  cases t with
  | nil =>
    have e : rd x (i + 1) = 0 := by rw [g3.nil_eq, hj]
    have : repeatOf [91] = none := rfl
    rw [this]; unfold repeated; simp only []; exact no (by simp [e]) _
  | cons a t =>
    have p2 : (rd x (i + 1) == 0) = false := by
      rw [g3.cons.2.1]; simp only [List.mem_cons, not_or] at h0; simp [zero8, Ne.symm h0.2.1]
    obtain ⟨o1, o2, o3, o4⟩ := one_eq (l := a :: t) (by simp) h0.2 g3 hj
    rw [repeatOf, if_neg (by simp)]
    unfold repeated; simp only []; simp only [p1, p2, Bool.false_or]
    generalize oneOf (a :: t) = o at o1 o2 o3 o4
    obtain ⟨d, r⟩ := o
    simp only at o1 o2 o3 o4 ⊢
    cases r with
    | nil => exact no (by rw [o2.nil_eq, hj]; rfl) _
    | cons s r =>
      obtain ⟨_, s2, s3, _⟩ := o2.cons
      by_cases hs : s = 42
      case neg =>
        have e : starred d (s :: r) = none := by unfold starred; split <;> simp_all
        rw [e]; exact no (by rw [s2]; simp [eqn, hs]) _
      subst hs
      rw [if_neg (by rw [s2]; simp), starred]
      simp only [List.mem_cons, not_or] at o3
      have base : (if rd x ((one x (i + 1)).to + 1) == 48 then 8 else 10 : UInt64) = (if r.head? = some 48 then 8 else 10 : UInt8).toUInt64 := by
        have : (rd x ((one x (i + 1)).to + 1) == 48) = decide (r.head? = some 48) := by
          cases r with
          | nil => rw [s3.nil_eq, hj]; rfl
          | cons y r => rw [s3.cons.2.1]; simp only [List.head?_cons, Option.some.injEq]; exact (allBytes (P := fun y => (y.toUInt64 == 48) = decide (y = 48)) (by decide)) y
        rw [this]; by_cases z : r.head? = some 48 <;> simp [z]
      rw [base]
      obtain ⟨d1, d2, d3, d4⟩ := count_eq (if r.head? = some 48 then 8 else 10) (by split <;> simp) r (len' x) x ((one x (i + 1)).to + 1) j 0 0 o3.2 s3 hj s3.fuel rfl (by omega)
      generalize count (len' x) x (if r.head? = some 48 then 8 else 10 : UInt8).toUInt64 ((one x (i + 1)).to + 1) 0 = dd at d1 d2 ⊢
      generalize countOf (if r.head? = some 48 then 8 else 10) 0 r = cc at d1 d2 d3 d4 ⊢
      obtain ⟨n, rr⟩ := cc
      simp only at d1 d2 d3 d4 ⊢
      cases rr with
      | nil => exact no (by rw [d2.nil_eq, hj]; rfl) _
      | cons y rest =>
        obtain ⟨_, y2, y3, _⟩ := d2.cons
        by_cases hy : y = 93
        case neg =>
          have e : closed d (n, y :: rest) = none := by unfold closed; split <;> simp_all
          rw [e]; exact no (by rw [y2]; simp [eqn, hy]) _
        subst hy
        rw [if_neg (by rw [y2]; simp), closed]
        simp only [List.mem_cons, not_or] at d3
        refine ⟨rfl, o1, d1, y3, d3.2, ?_⟩
        simp only [List.length_cons] at o4 d4 ⊢; omega
theorem lowers_eq {x j} (hj : rd x j = 0) : ∀ (l : List UInt8) (n : Nat) (i : UInt64), Seg x i j l → l.length < n → Seg x (lowers n x i) j (l.dropWhile fun c => 97 ≤ c && c ≤ 122) := by
  intro l; induction l with
  | nil =>
    intro n i h hn
    cases n with
    | zero => simp at hn
    | succ n => rw [lowers, if_neg (by rw [h.nil_eq, hj]; decide)]; exact h
  | cons c l ih =>
    intro n i h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨_, h2, h3, _⟩ := h.cons
    have e : (decide ((97 : UInt64) ≤ rd x i) && decide (rd x i ≤ 122)) = (decide (97 ≤ c) && decide (c ≤ 122)) := by
      rw [h2]; congr 1 <;> rw [decide_eq_decide, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64] <;> rfl
    rw [lowers, e, List.dropWhile_cons]
    split
    · exact ih n (i + 1) h3 (by simpa using hn)
    · exact h
theorem strange_eq {x i j l} (h0 : 0 ∉ l) (h : Seg x i j l) (hj : rd x j = 0) : strange x i = if namedClass l then 1 else 0 := by
  have two : ∀ (l : List UInt8) (i : UInt64) (a b : UInt8), a ≠ 0 → b ≠ 0 → 0 ∉ l → Seg x i j l → (rd x i == a.toUInt64 && rd x (i + 1) == b.toUInt64) = [a, b].isPrefixOf l := by
    intro l i a b ha hb h0 h
    cases l with
    | nil => rw [h.nil_eq, hj, show ((0 : UInt64) == a.toUInt64) = false by rw [beq_eq_false_iff_ne]; intro q; exact ha (UInt8.toUInt64_inj.1 q.symm)]; rfl
    | cons c t =>
      obtain ⟨_, h2, h3, _⟩ := h.cons
      have e : ∀ (c a : UInt8), (c.toUInt64 == a.toUInt64) = (a == c) := fun c a => by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt8.toUInt64_inj]; exact eq_comm
      cases t with
      | nil => rw [h2, h3.nil_eq, hj, show ((0 : UInt64) == b.toUInt64) = false by rw [beq_eq_false_iff_ne]; intro q; exact hb (UInt8.toUInt64_inj.1 q.symm)]; simp [List.isPrefixOf]
      | cons d t =>
        obtain ⟨_, k2, _⟩ := h3.cons
        rw [h2, k2, e, e]; simp [List.isPrefixOf]
  have p := two l i 91 58 (by decide) (by decide) h0 h
  have np : (rd x i != 91 || rd x (i + 1) != 58) = !([91, 58].isPrefixOf l) := by
    rw [← p]; simp only [bne, Bool.not_and]; rfl
  unfold strange
  rw [np]
  match l, h0, h with
  | [], _, _ => rfl
  | [c], _, _ => simp [namedClass, List.isPrefixOf]
  | c :: d :: t, h0, h =>
    by_cases q : c = 91 ∧ d = 58
    · obtain ⟨rfl, rfl⟩ := q
      obtain ⟨_, _, h3, e1⟩ := h.cons
      obtain ⟨_, _, h4, e2⟩ := h3.cons
      have i2 : i + 2 = i + 1 + 1 := by rw [UInt64.add_assoc]; rfl
      have x' : t.length < len' x := by have := h.fuel; simp only [List.length_cons] at this; omega
      have w := lowers_eq hj t (len' x) (i + 2) (by rw [i2]; exact h4) x'
      have t0 : 0 ∉ t.dropWhile (fun c => 97 ≤ c && c ≤ 122) := fun m => h0 (by simp [(List.dropWhile_sublist _).subset m])
      have p2 := two _ _ 58 93 (by decide) (by decide) t0 w
      rw [if_neg (by simp [List.isPrefixOf])]
      have p2 : (rd x (lowers (len' x) x (i + 2)) == 58 && rd x (lowers (len' x) x (i + 2) + 1) == 93) = [58, 93].isPrefixOf (t.dropWhile fun c => 97 ≤ c && c ≤ 122) := p2
      simp only [p2, namedClass]
    · have n : [91, 58].isPrefixOf (c :: d :: t) = false := by
        rw [Bool.eq_false_iff]; intro m
        simp only [List.isPrefixOf, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at m
        exact q ⟨m.1.symm, m.2.symm⟩
      have m : namedClass (c :: d :: t) = false := by
        unfold namedClass; split
        · next a e => cases e; exact absurd ⟨rfl, rfl⟩ q
        · rfl
      rw [n, m]; rfl
theorem bracket_eq {x i j c t} (h0 : 0 ∉ c :: t) (h : Seg x i j (c :: t)) (hj : rd x j = 0) :
    match equalOf (c :: t) with
    | some (d, r) => (bracket x i).k = 1 ∧ (bracket x i).c = d.toUInt64 ∧ Seg x (bracket x i).to j r ∧ 0 ∉ r ∧ r.length < (c :: t).length
    | none => bracket x i = repeated x i := by
  have no : ∀ {p : Bool}, p = false → ∀ (y : Br), (if p = true then y else repeated x i) = repeated x i := by
    intro p h y; rw [h]; rfl
  obtain ⟨_, g2, g3, _⟩ := h.cons
  simp only [List.mem_cons, not_or] at h0
  by_cases hc : c = 91
  case neg =>
    have e : equalOf (c :: t) = none := by unfold equalOf; split <;> simp_all
    have p : (rd x i == 91) = false := by rw [g2]; simp [eqn, hc]
    rw [e]; unfold bracket; exact no (by rw [p]; rfl) _
  subst hc
  have p1 : (rd x i == 91) = true := by rw [g2]; rfl
  cases t with
  | nil =>
    have e : rd x (i + 1) = 0 := by rw [g3.nil_eq, hj]
    have : equalOf [91] = none := rfl
    rw [this]; unfold bracket; simp only []; exact no (by simp [e]) _
  | cons a t =>
    obtain ⟨_, a2, a3, _⟩ := g3.cons
    rw [step2] at a3
    by_cases ha : a = 61
    case neg =>
      have e : equalOf (91 :: a :: t) = none := by unfold equalOf; split <;> simp_all
      have p : (rd x (i + 1) == 61) = false := by rw [a2]; simp [eqn, ha]
      rw [e]; unfold bracket; simp only []; exact no (by simp [p]) _
    subst ha
    have p2 : (rd x (i + 1) == 61) = true := by rw [a2]; rfl
    cases t with
    | nil =>
      have e : rd x (i + 2) = 0 := by rw [a3.nil_eq, hj]
      have : equalOf [91, 61] = none := rfl
      rw [this]; unfold bracket; simp only []; exact no (by simp [e]) _
    | cons b t =>
      simp only [List.mem_cons, not_or] at h0
      have p3 : (rd x (i + 2) != 0) = true := by rw [a3.cons.2.1]; simp [zero8, Ne.symm h0.2.2.1]
      obtain ⟨o1, o2, o3, o4⟩ := one_eq (l := b :: t) (by simp) (by simp only [List.mem_cons, not_or]; exact h0.2.2) a3 hj
      rw [equalOf, if_neg (by simp)]
      unfold bracket; simp only []; simp only [p1, p2, p3, Bool.true_and]
      generalize oneOf (b :: t) = o at o1 o2 o3 o4
      obtain ⟨d, r⟩ := o
      simp only at o1 o2 o3 o4 ⊢
      cases r with
      | nil =>
        have e : rd x (one x (i + 2)).to = 0 := by rw [o2.nil_eq, hj]
        exact no (by simp [e]) _
      | cons s r =>
        obtain ⟨_, s2, s3, _⟩ := o2.cons
        by_cases hs : s = 61
        case neg =>
          have e : equalled d (s :: r) = none := by unfold equalled; split <;> simp_all
          have p : (rd x (one x (i + 2)).to == 61) = false := by rw [s2]; simp [eqn, hs]
          rw [e]; exact no (by simp [p]) _
        subst hs
        cases r with
        | nil =>
          have e : rd x ((one x (i + 2)).to + 1) = 0 := by rw [s3.nil_eq, hj]
          exact no (by simp [e]) _
        | cons y rest =>
          obtain ⟨_, y2, y3, _⟩ := s3.cons
          rw [step2] at y3
          by_cases hy : y = 93
          case neg =>
            have e : equalled d (61 :: y :: rest) = none := by unfold equalled; split <;> simp_all
            have p : (rd x ((one x (i + 2)).to + 1) == 93) = false := by rw [y2]; simp [eqn, hy]
            rw [e]; exact no (by simp [p]) _
          subst hy
          rw [if_pos (by rw [s2, y2]; rfl), equalled]
          simp only [List.mem_cons, not_or] at o3
          refine ⟨rfl, o1, y3, o3.2.2, ?_⟩
          simp only [List.length_cons] at o4 ⊢; omega
/-- `expand` appends the entries of the SET, or something with 999 at the end -/
theorem expand_eq (R : Nat) (N : Nat) : R ≤ 2 → ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (x : List UInt8) (i j : UInt64) (b : Buf), 0 ∉ l → Seg x i j l → rd x j = 0 → l.length ≤ n →
    match chars R N l with
    | some s => expand n x i R.toUInt64 b = b ++ enc s ∧ (enc s).length ≤ 65536 * l.length ∧ (R ≠ 1 → s.2 = none)
    | none => ∃ E, expand n x i R.toUInt64 b = b ++ E ++ [999] ∧ E.length ≤ 65536 * l.length := by
  induction N generalizing R with
  | zero => intro _ l hl n x i j b _ h hj _; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rw [chars]; cases n <;> simp [expand, enc, nums, h.nil_eq, hj]
  | succ N ih =>
    intro hR l hl n x i j b h0 h hj hn
    match l, hl, h0, h, hn with
    | [], _, _, h, _ => rw [chars]; cases n <;> simp [expand, enc, nums, h.nil_eq, hj]
    | c :: t, hl, h0, h, hn =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
      have hc : ¬ (rd x i == 0) = true := by rw [h.cons.2.1]; simp only [List.mem_cons, not_or] at h0; simp [zero8, Ne.symm h0.1]
      have hk := classAt_eq h0 h hj
      -- one more piece `P`, and then the rest `r`
      have more : ∀ (P r : List UInt8) (k : UInt64), 0 ∉ r → Seg x k j r → r.length < (c :: t).length → P.length ≤ 65536 * ((c :: t).length - r.length) → expand (n + 1) x i R.toUInt64 b = expand n x k R.toUInt64 (b ++ nums P) →
          match (chars R N r).map (front P) with
          | some s => expand (n + 1) x i R.toUInt64 b = b ++ enc s ∧ (enc s).length ≤ 65536 * (c :: t).length ∧ (R ≠ 1 → s.2 = none)
          | none => ∃ E, expand (n + 1) x i R.toUInt64 b = b ++ E ++ [999] ∧ E.length ≤ 65536 * (c :: t).length := by
        intro P r k r0 hr hlt hP he
        have := ih R hR r (by omega) n x k j (b ++ nums P) r0 hr hj (by omega)
        simp only [List.length_cons] at hlt hP ⊢
        cases hA : chars R N r with
        | none =>
          rw [hA] at this; obtain ⟨E, e1, e2⟩ := this
          exact ⟨nums P ++ E, by rw [he, e1]; simp, by simp [nums]; omega⟩
        | some s =>
          rw [hA] at this; obtain ⟨e1, e2, e3⟩ := this
          exact ⟨by rw [he, e1, enc_front]; simp, by rw [enc_front]; simp [nums]; omega, fun q => e3 q⟩
      rw [chars.eq_def]
      simp only []
      cases hf : classes.find? (fun k => k.1.isPrefixOf (c :: t)) with
      | some e =>
        rw [hf] at hk; obtain ⟨k1, k2, k3⟩ := hk
        have hpre := List.isPrefixOf_iff_prefix.1 (by have := List.find?_some hf; exact this)
        obtain ⟨r, hr⟩ := hpre
        have hdrop : (c :: t).drop e.1.length = r := by rw [← hr]; simp
        simp only [hdrop]
        obtain ⟨m, m1, m2⟩ := (h.of_eq hr.symm).append
        have hlen := congrArg List.length hr; rw [List.length_append] at hlen
        have hm : (if classAt x i == 12 then i + 10 else i + 9) = m := by
          have l1 := m1.le
          apply UInt64.toNat_inj.1
          rw [← l1.1, k3]; split <;> rw [UInt64.toNat_add] <;> simp <;> split at k3 <;> simp_all <;> omega
        refine more _ r m (fun q => h0 (by rw [← hr]; simp [q])) m2 (by split at k3 <;> omega) ?_ ?_
        · have : (allChars.filter e.2).length ≤ 256 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (upFrom_length 256 0))
          split at k3 <;> omega
        · rw [expand, if_neg hc]; simp only [bne_iff_ne, ne_eq, k1, not_false_eq_true, if_true, hm]
          rw [show (0 : UInt64) = UInt8.toUInt64 0 from rfl, classAll_eq k2 256 0 b (by decide)]; rfl
      | none =>
        rw [hf] at hk; simp only []
        have nc : (classAt x i != 0) = false := by simpa using hk
        have st := strange_eq h0 h hj
        by_cases nm : namedClass (c :: t) = true
        · rw [if_pos nm]; simp only []
          refine ⟨[], ?_, by simp⟩
          rw [expand, if_neg hc]; simp only [nc, Bool.false_eq_true, if_false, st, nm, if_true, beq_self_eq_true]; simp [bpush]
        rw [if_neg nm]
        have nst : (strange x i == 1) = false := by rw [st, if_neg nm]; rfl
        have hb := bracket_eq h0 h hj
        cases he : equalOf (c :: t) with
        | some p =>
          obtain ⟨d, r⟩ := p
          rw [he] at hb; obtain ⟨b1, b2, b3, b4, b5⟩ := hb
          simp only []
          refine more [d] r _ b4 b3 b5 (by simp only [List.length_cons, List.length_nil] at b5 ⊢; omega) ?_
          rw [expand, if_neg hc]; simp only [nc, nst, Bool.false_eq_true, if_false, b1, beq_self_eq_true, if_true, b2]; rfl
        | none =>
          rw [he] at hb; simp only [] at hb ⊢
          have hr := repeated_eq h0 h hj
          cases hq : repeatOf (c :: t) with
          | some p =>
            obtain ⟨d, k, r⟩ := p
            rw [hq, ← hb] at hr; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr
            simp only []
            have rv : (R.toUInt64 == 0) = decide (R = 0) := by
              have : R = 0 ∨ R = 1 ∨ R = 2 := by omega
              rcases this with rfl | rfl | rfl <;> rfl
            have rv1 : (R.toUInt64 != 1) = decide (R ≠ 1) := by
              have : R = 0 ∨ R = 1 ∨ R = 2 := by omega
              rcases this with rfl | rfl | rfl <;> rfl
            have big : decide ((65536 : UInt64) < (bracket x i).n) = decide (65536 < k) := by rw [decide_eq_decide, lt64, b3]; rfl
            have zk : ((bracket x i).n == 0) = decide (k = 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, b3]; rfl
            have f21 : ((2 : UInt64) == 1) = false := rfl
            have step : expand (n + 1) x i R.toUInt64 b = if decide (R = 0 ∨ 65536 < k ∨ (k = 0 ∧ R ≠ 1)) = true then bpush b 999 else
                if k = 0 then expand n x (bracket x i).to 2 (bpush b (1000 + d.toUInt64)) else expand n x (bracket x i).to R.toUInt64 (copies 65536 x d.toUInt64 (bracket x i).n b) := by
              rw [expand, if_neg hc]; simp only [nc, nst, Bool.false_eq_true, if_false, b1, f21, beq_self_eq_true, if_true, rv, rv1, big, zk, b2]
              simp only [Bool.decide_or, Bool.decide_and, Bool.or_assoc, decide_eq_true_eq]
            by_cases bad : R = 0 ∨ 65536 < k ∨ (k = 0 ∧ R ≠ 1)
            · rw [if_pos bad]; rw [if_pos (by simpa using bad)] at step
              exact ⟨[], by rw [step]; simp [bpush], by simp⟩
            · rw [if_neg bad]; rw [if_neg (by simpa using bad)] at step
              by_cases z : k = 0
              · rw [if_pos z]; rw [if_pos z] at step
                have R1 : R = 1 := Classical.byContradiction fun q => bad (.inr (.inr ⟨z, q⟩))
                simp only [List.length_cons] at b6 hl hn
                have := ih 2 (by omega) r (by omega) n x _ j (bpush b (1000 + d.toUInt64)) b5 b4 hj (by omega)
                cases hA : chars 2 N r with
                | none =>
                  rw [hA] at this; obtain ⟨E, e1, e2⟩ := this
                  exact ⟨(1000 + d.toUInt64) :: E, by rw [step, show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, e1]; simp [bpush], by simp only [List.length_cons]; omega⟩
                | some s =>
                  rw [hA] at this; obtain ⟨e1, e2, e3⟩ := this
                  have s2 := e3 (by decide)
                  have en : enc ([], some (d, s.1)) = (1000 + d.toUInt64) :: enc s := by
                    obtain ⟨s1, s3⟩ := s; simp only at s2; subst s2; simp [enc, nums]
                  refine ⟨?_, ?_, fun q => absurd R1 q⟩
                  · rw [step, show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, e1, en]; simp [bpush]
                  · rw [en]; simp only [List.length_cons]; omega
              · rw [if_neg z]; rw [if_neg z] at step
                have kk : k ≤ 65536 := Nat.le_of_not_lt fun q => bad (.inr (.inl q))
                refine more (List.replicate k d) r _ b5 b4 b6 (by simp only [List.length_replicate, List.length_cons] at b6 ⊢; omega) ?_
                rw [step, copies_eq x _ 65536 _ _ (by omega), b3]; simp [nums]
          | none =>
            rw [hq, ← hb] at hr; simp only [] at hr ⊢
            have f01 : ((0 : UInt64) == 1) = false := rfl
            have f02 : ((0 : UInt64) == 2) = false := rfl
            obtain ⟨a1, a2, a3, a4⟩ := one_eq (by simp) h0 h hj
            have go1 : expand (n + 1) x i R.toUInt64 b = if rd x (one x i).to == 45 && rd x ((one x i).to + 1) != 0 then
                (if (one x ((one x i).to + 1)).c < (one x i).c then bpush b 999 else expand n x (one x ((one x i).to + 1)).to R.toUInt64 (range 256 (one x i).c (one x ((one x i).to + 1)).c b))
                else expand n x (one x i).to R.toUInt64 (bpush b (one x i).c) := by
              rw [expand, if_neg hc]; simp only [nc, nst, Bool.false_eq_true, if_false, hr, f01, f02]
            have plain : (rd x (one x i).to == 45 && rd x ((one x i).to + 1) != 0) = false → match (chars R N (oneOf (c :: t)).2).map (front [(oneOf (c :: t)).1]) with
                | some s => expand (n + 1) x i R.toUInt64 b = b ++ enc s ∧ (enc s).length ≤ 65536 * (c :: t).length ∧ (R ≠ 1 → s.2 = none)
                | none => ∃ E, expand (n + 1) x i R.toUInt64 b = b ++ E ++ [999] ∧ E.length ≤ 65536 * (c :: t).length := fun q =>
              more [(oneOf (c :: t)).1] _ _ a3 a2 a4 (by simp only [List.length_cons, List.length_nil] at a4 ⊢; omega) (by rw [go1, q, a1]; rfl)
            generalize oneOf (c :: t) = o at *
            obtain ⟨f, r⟩ := o
            simp only at a1 a2 a3 a4 plain
            match r, a2, a3, a4, plain with
            | [], a2, _, _, plain => exact plain (by rw [a2.nil_eq, hj]; rfl)
            | [b1], a2, _, _, plain =>
              have hb : rd x ((one x i).to + 1) = 0 := by rw [a2.cons.2.2.1.nil_eq]; exact hj
              exact plain (by rw [hb]; simp)
            | b1 :: d :: r, a2, a3, a4, plain =>
              obtain ⟨_, u2, u3, _⟩ := a2.cons
              obtain ⟨_, w2, w3, _⟩ := u3.cons
              simp only [List.mem_cons, not_or] at a3
              by_cases q : b1 = 45
              · subst q
                obtain ⟨z1, z2, z3, z4⟩ := one_eq (l := d :: r) (by simp) (by simp only [List.mem_cons, not_or]; exact a3.2) u3 hj
                rw [if_pos (by rw [u2, w2]; simp [zero8, Ne.symm a3.2.1]), z1, a1] at go1
                simp only [behindMinus, if_true]
                by_cases lt : (oneOf (d :: r)).1 < f
                · rw [if_pos (by rw [lt8]; exact lt)] at go1; rw [if_pos lt]; exact ⟨[], by rw [go1]; simp [bpush], by simp⟩
                · rw [if_neg (by rw [lt8]; exact lt)] at go1; rw [if_neg lt]
                  have hd := (oneOf (d :: r)).1.toNat_lt
                  rw [range_eq _ 256 f b (by omega)] at go1
                  simp only [List.length_cons] at a4 z4
                  exact more _ _ _ z3 z2 (by simp only [List.length_cons]; omega) (by rw [upFrom_length]; simp only [List.length_cons]; omega) go1
              · have := plain (by rw [u2]; simp [eqn, q])
                simp only [behindMinus, if_neg q]; exact this
/-! ## The characters of the text -/
theorem has1_eq (a : List UInt8) (c : UInt8) (N : Nat) (x : List UInt8) (hN : (nums a).length < 2 ^ 60) : ∀ (n : Nat) (k : UInt64) (l : List UInt8), Slice (nums a) k (bsize (nums a)) (nums l) → l.length ≤ n →
    has1 n x c.toUInt64 k (nums a) = if c ∈ l then 1 else 0 := by
  intro n; induction n with
  | zero => intro k l _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro k l h hn
    rw [has1]
    cases l with
    | nil => rw [if_neg (Slice.nil h).1]; rfl
    | cons b l =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons h
      rw [if_pos g1, g2, ih _ l g3 (by simpa using hn)]
      by_cases q : c = b
      · subst q; simp
      · simp [u8c, q, Ne.symm q]
theorem member {x : List UInt8} (a : List UInt8) (c : UInt8) (h : a.length ≤ 65536) : (has1 65536 x c.toUInt64 0 (nums a) == 1) = decide (c ∈ a) := by
  have hN : (nums a).length < 2 ^ 60 := by simp [nums]; omega
  rw [has1_eq a c 0 x hN 65536 0 a (Slice.all _ hN) h]; by_cases q : c ∈ a <;> simp [q]
theorem others_eq (x : List UInt8) (a : List UInt8) (h : a.length ≤ 65536) (n : Nat) : ∀ (c : UInt8) (b : Buf), c.toNat + n ≤ 256 → others n x c.toUInt64 (nums a) b = b ++ nums ((upFrom n c).filter (· ∉ a)) := by
  induction n with
  | zero => intro c b _; simp [others, upFrom, nums]
  | succ n ih =>
    intro c b hc
    have next : ∀ b, others n x (c.toUInt64 + 1) (nums a) b = b ++ nums ((upFrom n (c + 1)).filter (· ∉ a)) := by
      intro b; cases n with
      | zero => simp [others, upFrom, nums]
      | succ n =>
        have : c ≠ 255 := fun q => by subst q; have : UInt8.toNat 255 = 255 := rfl; omega
        rw [next_char c this]; refine ih (c + 1) b ?_
        rw [UInt8.toNat_add]; simp; omega
    rw [others, upFrom, member a c h, next, next, List.filter_cons]; by_cases q : c ∈ a <;> simp [q, nums, bpush]
theorem change_eq (x : List UInt8) (a B : List UInt8) (c : UInt8) (hB : B ≠ []) (hBl : B.length ≤ 65536) (ha : a.length ≤ 65536) : ∀ (n : Nat) (k : UInt64) (l : List UInt8) (r : UInt8), Slice (nums a) k (bsize (nums a)) (nums l) → l.length ≤ n →
    change n x c.toUInt64 k (nums a) (nums B) r.toUInt64 = ((l.zipIdx k.toNat).foldl (fun r p => if p.1 = c then B.getD p.2 (B.getLastD 0) else r) r).toUInt64 := by
  have hs : (bsize (nums B)).toNat = B.length := by rw [bsize_eq _ (by simp [nums]; omega)]; simp [nums]
  have hBp := List.length_pos_iff.2 hB
  intro n; induction n with
  | zero => intro k l r _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro k l r h hn
    rw [change]
    cases l with
    | nil => rw [if_neg (Slice.nil h).1]; rfl
    | cons b l =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons h
      have hk : (k + 1).toNat = k.toNat + 1 := by have := h.len; exact num_succ k (by omega)
      have hget : bget (nums B) (if k < bsize (nums B) then k else bsize (nums B) - 1) = (B.getD k.toNat (B.getLastD 0)).toUInt64 := by
        unfold bget nums
        by_cases q : k.toNat < B.length
        · rw [if_pos (by rw [lt64, show (bsize (List.map UInt8.toUInt64 B)) = bsize (nums B) from rfl, hs]; exact q)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q]
        · rw [if_neg (by rw [lt64, show (bsize (List.map UInt8.toUInt64 B)) = bsize (nums B) from rfl, hs]; exact q)]
          have e : (bsize (List.map UInt8.toUInt64 B) - 1).toNat = B.length - 1 := by
            rw [show (bsize (List.map UInt8.toUInt64 B)) = bsize (nums B) from rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; exact hBp)), hs]; rfl
          rw [e]
          have e2 : B.getLastD 0 = B[B.length - 1]'(by omega) := by
            rw [← List.getLast_eq_getElem hB, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hB]; rfl
          have e3 : B.getD k.toNat (B.getLastD 0) = B[B.length - 1]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt q)]; exact e2
          rw [e3]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show B.length - 1 < B.length by omega)]
      rw [if_pos g1, g2, hget, List.zipIdx_cons, List.foldl_cons, ← hk, ← ih _ l _ g3 (by simpa using hn)]
      by_cases q : b = c <;> simp [u8c, q]
/-- the character before, as `go` has it: 256 if there is none -/
def prev : Option UInt8 → UInt64 | none => 256 | some c => c.toUInt64
theorem prev_eq (c : UInt8) (p : Option UInt8) : (c.toUInt64 = prev p) ↔ some c = p := by
  cases p with
  | none => simp [prev]; intro q; have := congrArg UInt64.toNat q; have h := c.toNat_lt; simp at this; omega
  | some b => simp [prev, u8c]
/-- what `s` means: 0 nothing, 1 the characters of B, 2 those of A -/
def twins (s : UInt64) (A B : List UInt8) (b : UInt8) : Bool := s != 0 && (if s = 1 then b ∈ B else b ∈ A)
theorem go_eq (d t : Bool) (s : UInt64) (A B : List UInt8) (hA : A.length ≤ 65536) (hB : B.length ≤ 65536) (ht : t = true → B ≠ []) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (p : Option UInt8) (o : List UInt8), Seg x i e l → l.length ≤ n →
    go n x (if d then 1 else 0) (if t then 1 else 0) s (nums A) (nums B) i e (prev p) o = o ++ run (fun b => d && b ∈ A) (if t then changed A B else id) (twins s A B) p l := by
  induction l with
  | nil => intro n x i e p o h _; cases n <;> simp [go, h.nil, run]
  | cons b l ih =>
    intro n x i e p o h hn
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hNA : (nums A).length < 2 ^ 60 := by simp [nums]; omega
      have hc : (if t then change 65536 x b.toUInt64 0 (nums A) (nums B) b.toUInt64 else b.toUInt64) = ((if t then changed A B else id) b).toUInt64 := by
        cases t with
        | false => rfl
        | true => exact change_eq x A B b (ht rfl) hB hA 65536 0 A b (Slice.all _ hNA) hA
      have next := fun p o => ih n x (i + 1) e p o g3 (by simpa using hn)
      rw [go, if_pos g1, run]
      simp only [g2, member A b hA, bit, hc]
      by_cases q : (d && decide (b ∈ A)) = true
      · rw [if_pos q, if_pos q, next]
      · rw [if_neg q, if_neg q]
        generalize (if t then changed A B else id) b = c at *
        have hm : (s != 0 && c.toUInt64 == prev p && (if s == 1 then has1 65536 x c.toUInt64 0 (nums B) else has1 65536 x c.toUInt64 0 (nums A)) == 1) = decide (some c = p ∧ twins s A B c) := by
          have h1 : (c.toUInt64 == prev p) = decide (some c = p) := by rw [Bool.eq_iff_iff]; simp [prev_eq]
          have h2 : ((if s == 1 then has1 65536 x c.toUInt64 0 (nums B) else has1 65536 x c.toUInt64 0 (nums A)) == 1) = (if s = 1 then decide (c ∈ B) else decide (c ∈ A)) := by
            by_cases r : s = 1
            · simp only [r, beq_self_eq_true, if_true, member B c hB]
            · simp only [beq_iff_eq, r, if_false, member A c hA]
          rw [h1, h2, twins]; cases (s != 0) <;> by_cases r : some c = p <;> by_cases r' : s = 1 <;> simp [r, r']
        rw [hm]
        by_cases r : some c = p ∧ twins s A B c
        · rw [if_pos (by simpa using r), if_pos r, next]
        · have h3 := next (some c) (put o c.toUInt64)
          simp only [prev] at h3
          rw [if_neg (by simpa using r), if_neg r, h3]; simp [put]
theorem wrong1_ok (E : Buf) (h : E.length < 2 ^ 60) (no : ∀ w ∈ E, w ≠ 999) : wrong1 E = 0 := by
  have hs := bsize_eq _ h
  rw [wrong1]
  by_cases h0 : E = []
  · subst h0; rfl
  · have hp : 0 < E.length := List.length_pos_iff.2 h0
    have e : (bsize E - 1).toNat = E.length - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; exact hp)), hs]; rfl
    have : bget E (bsize E - 1) ≠ 999 := by
      unfold bget; rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact no _ (List.getElem_mem _)
    split
    · rfl
    · rw [if_neg (by simpa using this)]
theorem wrong1_bad (E : Buf) (h : E.length + 1 < 2 ^ 60) : wrong1 (E ++ [999]) = 1 := by
  have hN : (E ++ [999]).length < 2 ^ 60 := by simpa using h
  have hs := bsize_eq _ hN; simp at hs
  have e : (bsize (E ++ [999]) - 1).toNat = E.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; simp)), hs]; rfl
  have h0 : ¬ bsize (E ++ [999]) = 0 := fun q => by rw [q] at hs; simp at hs
  rw [wrong1, if_neg (by simpa using h0)]; unfold bget; rw [e]; simp [List.getD_eq_getElem?_getD]
theorem nums_small (l : List UInt8) : ∀ w ∈ nums l, w.toNat < 256 := by
  intro w h; simp only [nums, List.mem_map] at h; obtain ⟨c, _, rfl⟩ := h; simpa using c.toNat_lt
theorem mark_val (c : UInt8) : (1000 + c.toUInt64).toNat = 1000 + c.toNat := by
  have := c.toNat_lt; rw [UInt64.toNat_add]; simp; omega
theorem enc_ok (s : Chars) : ∀ w ∈ enc s, w ≠ 999 := by
  intro w h q
  subst q
  obtain ⟨a, b⟩ := s
  simp only [enc, List.mem_append] at h
  have f : UInt64.toNat 999 = 999 := rfl
  rcases h with h | h
  · have := nums_small a _ h; omega
  · cases b with
    | none => simp at h
    | some p =>
      simp only [List.mem_cons] at h
      rcases h with h | h
      · have := congrArg UInt64.toNat h; rw [mark_val, f] at this; omega
      · have := nums_small p.2 _ h; omega
/-- a SET of the block: right, or wrong -/
theorem set_eq {x i j w} (R : Nat) (hR : R ≤ 2) (h0 : 0 ∉ w) (h : Seg x i j w) (hj : rd x j = 0) :
    match chars R w.length w with
    | some s => expand (len' x) x i R.toUInt64 bnew = enc s ∧ wrong1 (enc s) = 0 ∧ (enc s).length < 2 ^ 50 ∧ (R ≠ 1 → s.2 = none)
    | none => wrong1 (expand (len' x) x i R.toUInt64 bnew) = 1 := by
  have := expand_eq R w.length hR w (Nat.le_refl _) (len' x) x i j bnew h0 h hj h.fuel
  have hl := h.le
  cases hA : chars R w.length w with
  | some s => rw [hA] at this; exact ⟨by rw [this.1]; rfl, wrong1_ok _ (by omega) (enc_ok s), by omega, this.2.2⟩
  | none => rw [hA] at this; obtain ⟨E, e1, e2⟩ := this; rw [e1]; exact wrong1_bad E (by omega)
/-- what `fill` does to an entry -/
def unmark (k w : UInt64) : List UInt64 := if 1000 ≤ w then List.replicate k.toNat (w - 1000) else [w]
theorem fill_eq (x : List UInt8) (b : Buf) (hb : b.length < 2 ^ 60) (k : UInt64) (hk : k.toNat ≤ 65536) : ∀ (n : Nat) (j : UInt64) (l : List UInt64) (o : Buf), Slice b j (bsize b) l → l.length ≤ n →
    fill n x j b k o = o ++ l.flatMap (unmark k) := by
  intro n; induction n with
  | zero => intro j l o _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [fill]
  | succ n ih =>
    intro j l o h hn
    rw [fill]
    cases l with
    | nil => rw [if_neg (Slice.nil h).1]; simp
    | cons w l =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons h
      rw [if_pos g1]; simp only [g2]
      have next := fun o => ih (j + 1) l o g3 (by simpa using hn)
      rw [next, next, List.flatMap_cons, unmark]
      by_cases q : 1000 ≤ w
      · rw [if_pos q, if_pos q, copies_eq x _ 65536 k o hk]; simp
      · rw [if_neg q, if_neg q]; simp [bpush]
theorem unmark_nums (k : UInt64) (l : List UInt8) : (nums l).flatMap (unmark k) = nums l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have : ¬ 1000 ≤ c.toUInt64 := by rw [UInt64.le_iff_toNat_le]; have := c.toNat_lt; simp; omega
    simp only [nums, List.map_cons, List.flatMap_cons, unmark, if_neg this] at ih ⊢; rw [ih]; rfl
theorem filled_eq (x : List UInt8) (A : List UInt8) (hA : A.length ≤ 65536) (s : Chars) (hs : size s ≤ 65536) :
    fill 65536 x 0 (enc s) (if bsize (enc s) - 1 < bsize (nums A) then bsize (nums A) - (bsize (enc s) - 1) else 0) bnew = nums (filled A.length s) ∧ (filled A.length s).length ≤ 65536 := by
  have hE : (enc s).length < 2 ^ 60 := by rw [enc_len]; omega
  have sA : (bsize (nums A)).toNat = A.length := by rw [bsize_eq _ (by simp [nums]; omega)]; simp [nums]
  have sE : (bsize (enc s)).toNat = size s := by rw [bsize_eq _ hE, enc_len]
  generalize hk : (if bsize (enc s) - 1 < bsize (nums A) then bsize (nums A) - (bsize (enc s) - 1) else 0 : UInt64) = k
  have kb : k.toNat ≤ 65536 := by
    rw [← hk]; split
    · rename_i z; rw [lt64] at z; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (Nat.le_of_lt z)), sA]; omega
    · simp
  rw [fill_eq x (enc s) hE k kb 65536 0 (enc s) bnew (Slice.all _ hE) (by rw [enc_len]; omega)]
  obtain ⟨a, m⟩ := s
  cases m with
  | none =>
    simp only [size, Option.map_none, Option.getD_none, Nat.add_zero] at hs
    refine ⟨?_, by simpa [filled] using hs⟩
    simp [enc, filled, unmark_nums, bnew]
  | some p =>
    obtain ⟨c, z⟩ := p
    simp only [size, Option.map_some, Option.getD_some] at hs sE
    have s1 : (bsize (enc (a, some (c, z))) - 1).toNat = a.length + z.length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [sE]; simp; omega)), sE]; simp <;> omega
    have kv : k.toNat = A.length - (a.length + z.length) := by
      rw [← hk]; split <;> rename_i q <;> rw [lt64, s1, sA] at q
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [s1, sA]; omega)), s1, sA]
      · simp; omega
    have mk : 1000 ≤ 1000 + c.toUInt64 := by rw [UInt64.le_iff_toNat_le, mark_val]; simp
    have back : 1000 + c.toUInt64 - 1000 = c.toUInt64 := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_sub_of_le _ _ mk, mark_val]; simp
    refine ⟨?_, by simp [filled]; omega⟩
    simp only [enc, filled, List.flatMap_append, List.flatMap_cons, unmark_nums, unmark, if_pos mk, back, kv]
    simp [nums, bnew]
theorem tr_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x73644363) (w := 0) (F := [99, 67, 100, 115]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  have h0 := op 0
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  rw [m, spec]
  match ho : options [99, 67, 100, 115] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x73644363 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, v :: ws) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 v (by simp))
    have f1 : flag x 100 = if has 100 l then 1 else 0 := (op 100).flag
    have f2 : flag x 115 = if has 115 l then 1 else 0 := (op 115).flag
    have f3 : flag x 99 = if has 99 l then 1 else 0 := (op 99).flag
    have f4 : flag x 67 = if has 67 l then 1 else 0 := (op 67).flag
    have hp : ¬ ((optOf x 0x73644363 0 0).ops == 0 || (optOf x 0x73644363 0 0).ops == argsEnd x) = true := by simp [k0]; rw [ops_end k1]; simp
    have hq := ops_end g3
    have sA := set_eq 0 (by decide) (k2 v (by simp)) g1 g2
    simp only [Nat.toUInt64_eq, show UInt64.ofNat 0 = 0 from rfl] at sA
    simp only [if_neg hp, f1, f2, f3, f4]
    generalize (optOf x 0x73644363 0 0).ops = p at *
    -- the end: both SETs are known
    have fin : ∀ (A : List UInt8) (Bs : Chars) (two : Bool), A.length ≤ 65536 → size Bs ≤ 65536 → (two = false → Bs = ([], none)) →
        (let a := turned x ((if has 99 l then 1 else 0) + (if has 67 l then 1 else 0)) (nums A) bnew
         let f := fill 65536 x 0 (enc Bs) (if bsize (enc Bs) - 1 < bsize a then bsize a - (bsize (enc Bs) - 1) else 0) bnew
         if (if two && !has 100 l then 1 else 0 : UInt64) == 1 && bsize f == 0 then put [] 1 else
           go (len' x) x (if has 100 l then 1 else 0) (if two && !has 100 l then 1 else 0) (if has 115 l then 2 - (if two then 1 else 0) else 0) a f (argsEnd x) (len x) 256 (put [] 0)) =
        (let A' := if has 99 l || has 67 l then allChars.filter (· ∉ A) else A
         let B := filled A'.length Bs
         let r : UInt8 × List UInt8 := if two = true ∧ (!has 100 l) = true ∧ B = [] then (1, []) else
           (0, run (fun b => has 100 l && b ∈ A') (if two && !has 100 l then changed A' B else id) (fun b => has 115 l && b ∈ (if two then B else A')) none inp)
         r.1 :: r.2) := by
      intro A Bs two hA hBs hB2
      have ht : turned x ((if has 99 l then 1 else 0) + (if has 67 l then 1 else 0)) (nums A) bnew = nums (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) := by
        have ho : others 256 x 0 (nums A) bnew = nums (allChars.filter (· ∉ A)) := (others_eq x A hA 256 0 bnew (by decide)).trans (List.nil_append _)
        have hz : ∀ c k : Bool, (((if c then 1 else 0 : UInt64) + if k then 1 else 0) == 0) = !(c || k) := by decide
        rw [turned, hz]
        cases (has 99 l || has 67 l)
        · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, ho]
      have hA' : (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A).length ≤ 65536 := by
        split
        · exact Nat.le_trans (List.length_filter_le _ _) (by rw [allChars, upFrom_length]; decide)
        · exact hA
      simp only [ht]
      generalize (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) = A' at hA' ⊢
      obtain ⟨e1, e2⟩ := filled_eq x A' hA' Bs hBs
      simp only [e1]
      have hz : (bsize (nums (filled A'.length Bs)) == 0) = decide (filled A'.length Bs = []) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, bsize_eq _ (show (nums (filled A'.length Bs)).length < 2 ^ 60 by simp [nums]; omega)]; simp [nums]
      have t1 : ∀ c : Bool, ((if c then 1 else 0 : UInt64) == 1) = c := by decide
      simp only [hz, t1]
      by_cases bad : two = true ∧ (!has 100 l) = true ∧ filled A'.length Bs = []
      · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨bad.1, bad.2.1⟩, bad.2.2⟩), if_pos bad]; rfl
      · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun q => bad ⟨q.1.1, q.1.2, q.2⟩), if_neg bad]
        have ne : (two && !has 100 l) = true → filled A'.length Bs ≠ [] := fun q r => by
          rw [Bool.and_eq_true] at q; exact bad ⟨q.1, q.2, r⟩
        rw [show (256 : UInt64) = prev none from rfl, go_eq _ _ _ _ _ hA' e2 ne inp _ x _ _ none _ hi hi.fuel]
        have hT : twins (if has 115 l then 2 - (if two then 1 else 0) else 0) A' (filled A'.length Bs) = fun b => has 115 l && b ∈ (if two then filled A'.length Bs else A') := by
          funext b; unfold twins; cases has 115 l <;> cases two <;> simp
        rw [hT]; rfl
    have big : ∀ E : Buf, E.length < 2 ^ 50 → decide (65536 < bsize E) = decide (65536 < E.length) := by
      intro E h; rw [decide_eq_decide, lt64, bsize_eq _ (by omega)]; exact Iff.rfl
    have beq : ∀ d s : Bool, ((if d then 1 else 0 : UInt64) == if s then 1 else 0) = (d == s) := by decide
    match ws, k2, g3, hq with
    | [], _, g3, hq =>
      have hq := hq.2 rfl
      simp only [hq, beq_self_eq_true, if_true, second, show ((0 : UInt64) == 1) = false from rfl, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_and, Bool.false_eq_true, if_false, beq, List.length_nil, Nat.not_lt_zero, ne_eq, not_true_eq_false, false_and, or_false, true_and, false_or, List.headD_nil,
        show wrong1 bnew = 0 from rfl, show bsize bnew = 0 from rfl, show decide ((65536 : UInt64) < 0) = false from rfl, chars]
      by_cases hds : has 100 l = has 115 l
      · rw [if_pos (by simpa using hds), if_pos hds]; rfl
      · rw [if_neg (by simpa using hds), if_neg hds]
        cases hA : chars 0 v.length v with
        | none => rw [hA] at sA; simp [sA, put]
        | some As =>
          rw [hA] at sA; obtain ⟨a1, a2, a3, a4⟩ := sA
          obtain ⟨A, mk⟩ := As
          have : mk = none := a4 (by decide)
          subst this
          have en : enc (A, none) = nums A := by simp [enc]
          rw [en] at a1 a2 a3
          have al : (nums A).length = A.length := by simp [nums]
          rw [a1, a2, big _ a3, al]
          simp only [show size ([], none) = 0 from rfl, Nat.not_lt_zero, or_false]
          by_cases hl : 65536 < A.length
          · simp [hl, put]
          · have := fin A ([], none) false (by omega) (by decide) (fun _ => rfl)
            simp only [Bool.false_and, Bool.false_eq_true, if_false, false_and, UInt64.sub_zero] at this
            simp only [hl, decide_false, show ((0 : UInt64) == 1) = false from rfl, Bool.or_self, Bool.false_eq_true, if_false, Bool.false_and]
            have hs0 : (if (if has 115 l then 1 else 0 : UInt64) == 0 then 0 else 2 - 0 : UInt64) = if has 115 l then 2 else 0 := by cases has 115 l <;> rfl
            rw [hs0]; exact this
    | [w], k2, g3, hq =>
      have hq : ¬ argEnd (len' x) x p + 1 = argsEnd x := fun q => by simpa using hq.1 q
      obtain ⟨m1, m2, m3, m4⟩ := arg_step g3 (k2 w (by simp))
      have sB := set_eq (if has 100 l then 2 else 1) (by split <;> omega) (k2 w (by simp)) m1 m2
      have he := m3.nil_eq
      have rep : (2 - (if (if has 100 l then 1 else 0 : UInt64) == 0 then 1 else 0) : UInt64) = (if has 100 l then 2 else 1 : Nat).toUInt64 := by cases has 100 l <;> rfl
      simp only [show (argEnd (len' x) x p + 1 == argsEnd x) = false by simpa using hq, Bool.false_eq_true, if_false, he, bne_self_eq_false, Bool.and_false, second, beq_self_eq_true, if_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_and, Bool.false_or, Bool.true_and, rep,
        List.length_cons, List.length_nil, Nat.lt_irrefl, Nat.zero_add, reduceCtorEq, ne_eq, not_false_eq_true, false_and, true_and, false_or, List.headD_cons]
      have tt : ∀ c : Bool, (if (if c then 1 else 0 : UInt64) == 0 then 1 else 0 : UInt64) = if !c then 1 else 0 := by decide
      cases hd : has 100 l <;> cases hs : has 115 l
      case true.false => rfl
      all_goals
        simp only [hd, hs] at fin sB ⊢
        cases hA : chars 0 v.length v with
        | none => rw [hA] at sA; simp [sA, put]
        | some As =>
          rw [hA] at sA; obtain ⟨a1, a2, a3, a4⟩ := sA
          obtain ⟨A, mk⟩ := As
          have : mk = none := a4 (by decide)
          subst this
          have en : enc (A, none) = nums A := by simp [enc]
          rw [en] at a1 a2 a3
          have al : (nums A).length = A.length := by simp [nums]
          rw [a1, a2, big _ a3, al]
          simp only [Bool.false_eq_true, if_false, if_true, show (1 : Nat).toUInt64 = 1 from rfl, show (2 : Nat).toUInt64 = 2 from rfl] at sB ⊢
          generalize chars _ w.length w = cB at sB ⊢
          cases cB with
          | none => simp only [] at sB; simp [sB, put]
          | some Bs =>
            simp only [] at sB; obtain ⟨b1, b2, b3, _⟩ := sB
            rw [b1, b2, big _ b3, enc_len]
            simp only []
            by_cases h1 : 65536 < A.length
            · simp [h1, put]
            · by_cases h2 : 65536 < size Bs
              · simp [h2, put]
              · have := fin A Bs true (by omega) (by omega) (by simp)
                simpa [h1, h2] using this
    | w :: w' :: ws, k2, g3, hq =>
      have hq : ¬ argEnd (len' x) x p + 1 = argsEnd x := fun q => by simpa using hq.1 q
      obtain ⟨m1, m2, m3, m4⟩ := arg_step g3 (k2 w (by simp))
      have := ops_end m3
      rw [if_pos (by simp [hq, this])]; simp [put]

/-! examples as theorems on `spec` itself: an ordinary case, an edge (delete), and an error, checked by the kernel -/
example : spec [[97, 98], [120, 121]] [] ("abc".toUTF8.toList) = (0, "xyc".toUTF8.toList) := by decide +kernel
example : spec [[45, 100], [97]] [] ("banana".toUTF8.toList) = (0, "bnn".toUTF8.toList) := by decide +kernel
example : spec [[97], [98], [99]] [] ("z".toUTF8.toList) = (1, []) := by decide +kernel
