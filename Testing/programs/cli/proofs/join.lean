-- uses: Text Opts Files Same AllOpts Order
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
/-- the lines of `s` that have no partner in `t` -/
def unpaired (c : Option UInt8) (t s : List (List UInt8)) : List (List UInt8) := s.filter fun a => decide (t.filter (fun b => key c a = key c b) = [])
def shown (c : Option UInt8) (a : List UInt8) : List UInt8 := key c a ++ others c a ++ [10]
/-- the lines without a partner of both texts, the one with the smaller key first -/
def bothAlone (c : Option UInt8) (s t : List (List UInt8)) : List UInt8 :=
  (List.merge (unpaired c t s) (unpaired c s t) fun a b => decide (¬ key c b < key c a)).flatMap (shown c)
/-- 116 is `t`, 97 `a`, 118 `v`, 49 and 50 are `1` and `2`. `-v 1` and `-v 2` together, in either order: `bothAlone` -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  let s := lines (files.getD 0 []); let t := lines (files.getD 1 [])
  match only (options [] [97, 116, 118] [] args) with
  | none => (1, [])
  | some l =>
    if has 116 l ∧ (valueOf 116 l).bind one? = none then (1, []) else
    let c := (valueOf 116 l).bind one?
    if valueOf 97 l = none ∧ (valueOf 118 l = some [49] ∨ valueOf 118 l = some [50]) ∧ (118, [49]) ∈ l ∧ (118, [50]) ∈ l then (0, bothAlone c s t) else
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
theorem asked_eq {x} (d : UInt8) (hd : d ≠ 0) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k : UInt64) (s t : Buf), Listed x [] l t → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    asked n x k d.toUInt64 (s ++ t) = if (118, [d]) ∈ l then 1 else 0 := by
  induction l with
  | nil =>
    intro n k s t h hk hl hn
    have : t = [] := h
    subst this
    cases n with
    | zero => omega
    | succ n =>
      have : ¬ k < bsize (s ++ []) := by
        rw [lt64]; simp only [bsize, List.append_nil, Nat.toUInt64_eq, UInt64.toNat_ofNat'] at hl ⊢; omega
      rw [asked, if_neg this]; simp
  | cons p l ih =>
    obtain ⟨c, a⟩ := p
    intro n k s t h hk hl hn
    obtain ⟨q, t', rfl, h1, h2⟩ := h
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_append, List.length_cons] at hl
      obtain ⟨_, z, j, g1, g2⟩ := h1 (by simp)
      have lt : k < bsize (s ++ c.toUInt64 :: q :: t') := by
        rw [lt64]; simp only [bsize, List.length_append, List.length_cons, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
      have e1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have e2 : (k + 2).toNat = k.toNat + 2 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have b0 : bget (s ++ c.toUInt64 :: q :: t') k = c.toUInt64 := by unfold bget; rw [hk]; simp [List.getD_eq_getElem?_getD]
      have b1 : bget (s ++ c.toUInt64 :: q :: t') (k + 1) = q := by unfold bget; rw [e1, hk]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      have val : (rd x q == d.toUInt64 && rd x (q + 1) == 0) = decide (a = [d]) := by
        match a, g1, z with
        | [], g1, _ =>
          have : rd x q = 0 := g1.nil_eq ▸ g2
          have zd : ¬ (0 : UInt64) = d.toUInt64 := fun q => hd (by have := congrArg UInt64.toUInt8 q; simpa using this.symm)
          simp [this, zd, Ne.symm hd]
        | [w], g1, z =>
          obtain ⟨_, k2, k3, _⟩ := g1.cons
          have : rd x (q + 1) = 0 := k3.nil_eq ▸ g2
          have e : (w.toUInt64 == d.toUInt64) = decide (w = d) := by rw [Bool.eq_iff_iff]; simp [u64_eq]
          simp [k2, this, e]
        | w :: v :: r, g1, z =>
          obtain ⟨_, k2, k3, _⟩ := g1.cons
          have hv : v ≠ 0 := by simp at z; exact Ne.symm z.2.1
          simp [k3.cons.2.1, zero8, hv]
      have more := ih n (k + 2) (s ++ [c.toUInt64, q]) t' h2 (by rw [e2]; simp; omega) (by simp; omega) (by simp at hn; omega)
      rw [show s ++ [c.toUInt64, q] ++ t' = s ++ c.toUInt64 :: q :: t' by simp] at more
      rw [asked, if_pos lt, b0, b1, more, Bool.and_assoc, val]
      have c118 : (c.toUInt64 == 118) = decide (c = 118) := by
        rw [show (118 : UInt64) = (118 : UInt8).toUInt64 from rfl, Bool.eq_iff_iff]; simp only [beq_iff_eq, u64_eq, decide_eq_true_eq]
      rw [c118]
      by_cases u : c = 118 <;> by_cases v : a = [d]
      · subst u v; simp
      · subst u; rw [if_neg (by simp [v])]; simp [Ne.symm v]
      · rw [if_neg (by simp [u])]; simp [Ne.symm u]
      · rw [if_neg (by simp [u])]; simp [Ne.symm u]
/-- `lone` skips the lines that have a partner -/
theorem lone_eq (c : Option UInt8) {x k f t} (ht : Seg x k f t) (e : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (i : UInt64), Seg x i e l → l.length ≤ n → ∃ l', Seg x (lone n x (sepNum c) i e k f) e l' ∧ l'.length ≤ l.length ∧
      lines l' = (lines l).dropWhile fun a => !decide ((lines t).filter (fun b => key c a = key c b) = []) := by
  induction l using byLines with
  | nil =>
    intro n i h _
    have : lone n x (sepNum c) i e k f = i := by cases n <;> simp [lone, h.nil]
    exact ⟨[], by rw [this]; exact h, Nat.le_refl _, by simp [lines_nil]⟩
  | more l hl ih =>
    intro n i h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) hn))
    obtain ⟨a, r, g1, _, g3, g4, g5, _⟩ := line_step h hl
    obtain ⟨k1, k2⟩ := line_fields c g4
    have fd := (pairs_eq c k1 k2 f t (len' x) k [] ht ht.fuel).2
    rw [lone, if_neg (by simp [h.pos hl])]
    simp only [fd, g1]
    by_cases q : (lines t).filter (fun b => key c a = key c b) = []
    · refine ⟨l, ?_, Nat.le_refl _, ?_⟩
      · rw [if_pos (by simp [q])]; exact h
      · rw [g1, List.dropWhile_cons, if_neg (by simp [q])]
    · obtain ⟨l', a1, a2, a3⟩ := ih r g3 n _ g5 (by omega)
      refine ⟨l', ?_, by omega, ?_⟩
      · rw [if_neg (by simp [q])]; exact a1
      · rw [List.dropWhile_cons, if_pos (by simp [q])]; exact a3
theorem filter_dropped {A : Type} (p : A → Bool) (l : List A) : (l.dropWhile fun a => !p a).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, List.dropWhile_cons, List.filter_cons, ih]
theorem dropped_head {A : Type} (p : A → Bool) (l : List A) {a r} (h : (l.dropWhile fun a => !p a) = a :: r) : p a = true := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.dropWhile_cons] at h
    by_cases q : p b = true
    · rw [if_neg (by simp [q])] at h; injection h with h1 _; exact h1 ▸ q
    · rw [if_pos (by simp [q])] at h; exact ih h
/-- the next line without partner of one text: there is none, or it is the first of those that are left -/
theorem next_alone (c : Option UInt8) {x k f t} (ht : Seg x k f t) {e i l} (h : Seg x i e l) :
    (¬ lone (len' x) x (sepNum c) i e k f < e ∧ unpaired c (lines t) (lines l) = []) ∨
    ∃ a r, lone (len' x) x (sepNum c) i e k f < e ∧ r.length < l.length ∧ unpaired c (lines t) (lines l) = a :: unpaired c (lines t) (lines r) ∧
      Seg x (after x (lone (len' x) x (sepNum c) i e k f) e) e r ∧
      (∀ o, alone x (sepNum c) (lone (len' x) x (sepNum c) i e k f) e o = o ++ shown c a) ∧
      Seg x (lone (len' x) x (sepNum c) i e k f) (lineEnd (len' x) x (lone (len' x) x (sepNum c) i e k f) e) a := by
  obtain ⟨l', h1, h2, h3⟩ := lone_eq c ht e l _ i h h.fuel
  generalize lone (len' x) x (sepNum c) i e k f = j at *
  have fl : unpaired c (lines t) (lines l) = unpaired c (lines t) (lines l') := by
    rw [h3]; exact (filter_dropped (fun a => decide ((lines t).filter (fun b => key c a = key c b) = [])) (lines l)).symm
  by_cases q : l' = []
  · subst q; exact .inl ⟨h1.nil, by rw [fl]; simp [unpaired, lines_nil]⟩
  · obtain ⟨a, r, g1, _, g3, g4, g5, _⟩ := line_step h1 q
    have pa := dropped_head (fun a => decide ((lines t).filter (fun b => key c a = key c b) = [])) (lines l) (h3.symm.trans g1)
    refine .inr ⟨a, r, h1.pos q, by omega, ?_, g5, fun o => ?_, g4⟩
    · rw [fl, g1, unpaired, List.filter_cons, if_pos pa]; rfl
    · obtain ⟨k1, k2⟩ := line_fields c g4
      simp only [alone, copy_all k1, k2, shown, put_eq]; simp
theorem sooner_eq (c : Option UInt8) {x i e k f a b} (ha : Seg x i (lineEnd (len' x) x i e) a) (hb : Seg x k (lineEnd (len' x) x k f) b) :
    sooner x (sepNum c) i e k f = if key c b < key c a then 1 else 0 := by
  have k1 := (line_fields c ha).1
  have k2 := (line_fields c hb).1
  simp only [sooner, order_seg k2 k1]
  by_cases q : key c b = key c a
  · simp [q, List.lt_irrefl]
  · by_cases w : key c b < key c a <;> simp [q, w]
theorem merged_eq (c : Option UInt8) {x a e b f L R} (hL : Seg x a e L) (hR : Seg x b f R) (n : Nat) : ∀ (i k : UInt64) (l r o : List UInt8), Seg x i e l → Seg x k f r → l.length + r.length ≤ n →
    merged n x (sepNum c) i a e k b f o = o ++ (List.merge (unpaired c (lines R) (lines l)) (unpaired c (lines L) (lines r)) fun a b => decide (¬ key c b < key c a)).flatMap (shown c) := by
  induction n with
  | zero =>
    intro i k l r o h h' hn
    have h1 : l = [] := List.eq_nil_of_length_eq_zero (by omega); have h2 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2; simp [merged, unpaired, lines_nil]
  | succ n ih =>
    intro i k l r o h h' hn
    rw [merged]
    rcases next_alone c hR h with ⟨n1, u1⟩ | ⟨p, l2, n1, s1, u1, g1, w1, z1⟩
    · rcases next_alone c hL h' with ⟨n2, u2⟩ | ⟨q, r2, n2, s2, u2, g2, w2, z2⟩
      · rw [if_neg (by simp [n1]), if_neg n2, u1, u2]; simp
      · rw [if_neg (by simp [n1]), if_pos n2, w2]
        have := ih (lone (len' x) x (sepNum c) i e b f) _ [] r2 (o ++ shown c q) ?_ g2 (by simp; omega)
        · rw [u1, u2]
          have z : unpaired c (lines R) (lines []) = [] := by simp [unpaired, lines_nil]
          rw [this, z]; simp
        · obtain ⟨l', h1, _, h3⟩ := lone_eq c hR e l _ i h h.fuel
          have : l' = [] := by
            cases l' with
            | nil => rfl
            | cons d t => exact absurd (h1.pos (by simp)) n1
          rw [this] at h1; exact h1
    · -- the first file has a line left
      have back : Seg x (lone (len' x) x (sepNum c) i e b f) e (l.drop (l.length - (e.toNat - (lone (len' x) x (sepNum c) i e b f).toNat))) ∧ unpaired c (lines R) (lines (l.drop (l.length - (e.toNat - (lone (len' x) x (sepNum c) i e b f).toNat)))) = p :: unpaired c (lines R) (lines l2) := by
        obtain ⟨l', h1, h2, h3⟩ := lone_eq c hR e l _ i h h.fuel
        have e1 : l.drop (l.length - (e.toNat - (lone (len' x) x (sepNum c) i e b f).toNat)) = l' := by
          have hl := h.2.1; have hl' := h1.2.1
          have c1 := h.2.2.1; have c2 := h1.2.2.1
          have d : x.drop (lone (len' x) x (sepNum c) i e b f).toNat = (x.drop i.toNat).drop (l.length - l'.length) := by
            rw [List.drop_drop]; congr 1; omega
          rw [hl', hl, List.drop_append_of_le_length (by omega)] at d
          have := List.append_cancel_right d
          rw [this]; congr 1; omega
        rw [e1]
        refine ⟨h1, ?_⟩
        have fl : unpaired c (lines R) (lines l') = unpaired c (lines R) (lines l) := by
          rw [h3]; exact filter_dropped (fun a => decide ((lines R).filter (fun b => key c a = key c b) = [])) (lines l)
        rw [fl, u1]
      obtain ⟨b1, b2⟩ := back
      have le1 : (l.drop (l.length - (e.toNat - (lone (len' x) x (sepNum c) i e b f).toNat))).length ≤ l.length := by simp
      rcases next_alone c hL h' with ⟨n2, u2⟩ | ⟨q, r2, n2, s2, u2, g2, w2, z2⟩
      · rw [if_pos (by simp [n1, n2]), w1]
        have kk : Seg x (lone (len' x) x (sepNum c) k f a e) f [] := by
          obtain ⟨r', h1, _, _⟩ := lone_eq c hL f r _ k h' h'.fuel
          have : r' = [] := by
            cases r' with
            | nil => rfl
            | cons d t => exact absurd (h1.pos (by simp)) n2
          rw [this] at h1; exact h1
        have := ih _ _ l2 [] (o ++ shown c p) g1 kk (by simp; omega)
        have z : unpaired c (lines L) (lines []) = [] := by simp [unpaired, lines_nil]
        rw [this, u1, u2, z]; simp
      · have so := sooner_eq c (e := e) (f := f) z1 z2
        have back2 : ∃ r1, Seg x (lone (len' x) x (sepNum c) k f a e) f r1 ∧ r1.length ≤ r.length ∧ unpaired c (lines L) (lines r1) = q :: unpaired c (lines L) (lines r2) := by
          obtain ⟨r', h1, h2, h3⟩ := lone_eq c hL f r _ k h' h'.fuel
          refine ⟨r', h1, h2, ?_⟩
          have fl : unpaired c (lines L) (lines r') = unpaired c (lines L) (lines r) := by
            rw [h3]; exact filter_dropped (fun a => decide ((lines L).filter (fun b => key c a = key c b) = [])) (lines r)
          rw [fl, u2]
        obtain ⟨r1, c1, c2, c3⟩ := back2
        rw [u1, u2, List.cons_merge_cons]
        by_cases w : key c q < key c p
        · have so' : sooner x (sepNum c) (lone (len' x) x (sepNum c) i e b f) e (lone (len' x) x (sepNum c) k f a e) f = 1 := by rw [so, if_pos w]
          rw [if_neg (by simp [n1, n2, so']), if_pos n2, w2, if_neg (by simp [w])]
          rw [ih _ _ _ r2 (o ++ shown c q) b1 g2 (by omega), b2]; simp
        · have so' : sooner x (sepNum c) (lone (len' x) x (sepNum c) i e b f) e (lone (len' x) x (sepNum c) k f a e) f = 0 := by rw [so, if_neg w]
          rw [if_pos (by simp [n1, so']), w1, if_pos (by simp [w])]
          rw [ih _ _ l2 r1 (o ++ shown c p) g1 c1 (by omega), c3]; simp
theorem join_correct : Correct m spec 2 := by
  intro args fs inp hf h
  obtain ⟨f, g, rfl⟩ : ∃ f g, fs = [f, g] := by
    match fs, hf with | [f, g], _ => exact ⟨f, g, rfl⟩
  have op := fun q => opt_eq (f := 0) (w := 0x766174) (F := []) (W := [97, 116, 118]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hb := (block_at h).1
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  generalize hx : block args [f, g] inp = x at *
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
      -- the options one by one, to see whether both `-v` are there
      have hg := all_eq (f := 0) (w := 0x50000200000000) (F := []) (W := [97, 116, 118]) h (masked _ _ (by decide)) (masked _ _ (by decide))
      rw [hx, ho] at hg
      obtain ⟨_, _, _, tb, t1, t2⟩ := hg
      have ln := listed_len _ _ t2
      have cnt := options_count [] [97, 116, 118] [] args l [] ho
      have hxl : x.length < 2 ^ 32 := p1.1
      have argsl : (words args).length < x.length := by
        have l1 := hb.le; have l2 := hb.2.2.1; have l3 := hb.2.2.2; simp only [UInt64.reduceToNat] at l2; omega
      have small : ([] ++ tb : Buf).length < 2 ^ 60 := by simp at cnt ⊢; omega
      have few : l.length < len' x := by simp at cnt; unfold len'; omega
      have z0 : (0 : UInt64).toNat = ([] : Buf).length := rfl
      have q1 := asked_eq (x := x) 49 (by decide) l (len' x) 0 [] tb t2 z0 small few
      have q2 := asked_eq (x := x) 50 (by decide) l (len' x) 0 [] tb t2 z0 small few
      simp only [show UInt8.toUInt64 49 = 49 from rfl, show UInt8.toUInt64 50 = 50 from rfl, List.nil_append] at q1 q2
      have gb : (getAll (len' x) x 1 (argsEnd x) 0 0x50000200000000 0 bnew).b = tb := by rw [t1]; rfl
      rw [gb, q1, q2]
      have bit1 : ∀ P : Prop, [Decidable P] → ((if P then (1 : UInt64) else 0) == 1) = decide P := by intro P _; by_cases p : P <;> simp [p]
      simp only [bit1]
      have mrg := merged_eq c p1 p2 (len' x) _ _ f g [0] p1 p2 (two_fit p1 p2)
      cases ha : valueOf 97 l with
      | none =>
        cases hv : valueOf 118 l with
        | none => simp [fa.2 ha, fv.2 hv, s2, put, a1]
        | some b =>
          obtain ⟨n0, b0, v1⟩ := vv b hv
          obtain ⟨m1, m2, m3⟩ := num b b0
          rw [← v1] at m1 m2 m3
          by_cases both : (118, [49]) ∈ l ∧ (118, [50]) ∈ l
          · by_cases b1 : b = [49]
            · subst b1
              have u := m1.2 rfl
              simp only [true_and, both, and_self, if_true, reduceCtorEq, true_or, List.cons.injEq, Option.some.injEq]
              simp [fa.2 ha, n0, u, s2, both.1, both.2, put, mrg, bothAlone]
            · by_cases b2 : b = [50]
              · subst b2
                have u := m2.2 rfl
                simp only [true_and, both, and_self, if_true, or_true, Option.some.injEq]
                simp [fa.2 ha, n0, u, s2, both.1, both.2, put, mrg, bothAlone]
              · rw [if_pos (by simp [fa.2 ha, n0, m3, mt m1.1 b1, mt m2.1 b2])]
                simp only [Option.some.injEq, b1, b2, or_self, false_and, and_false, if_false]
                split <;> simp_all [put]
          · have nb : (decide ((118, [49]) ∈ l) && decide ((118, [50]) ∈ l)) = false := by
              by_cases u : (118, [49]) ∈ l <;> by_cases w : (118, [50]) ∈ l <;> simp_all
            simp only [both, and_false, if_false]
            by_cases b1 : b = [49]
            · subst b1; simp [fa.2 ha, n0, m1.2 rfl, s2, put, a3, both, Bool.and_assoc, nb]
            · by_cases b2 : b = [50]
              · subst b2; simp [fa.2 ha, n0, m2.2 rfl, s2, put, a4, both, Bool.and_assoc, nb]
              · rw [if_pos (by simp [fa.2 ha, n0, m3, mt m1.1 b1, mt m2.1 b2])]
                split <;> simp_all [put]
      | some a =>
        obtain ⟨n0, b0, v1⟩ := va a ha
        obtain ⟨m1, _, _⟩ := num a b0
        rw [← v1] at m1
        simp only [reduceCtorEq, false_and, if_false]
        cases hv : valueOf 118 l with
        | some b => rw [if_pos (by simp [(vv b hv).1, n0])]; split <;> simp_all [put]
        | none =>
          by_cases b1 : a = [49]
          · subst b1; simp [fv.2 hv, n0, m1.2 rfl, s2, put, a2]
          · rw [if_pos (by simp [n0, mt m1.1 b1])]; split <;> simp_all [put]
  · have h1 : ((optOf x 0 0x766174 0).ops != argsEnd x) = true := h1
    rw [if_pos h1, ho]; rfl
