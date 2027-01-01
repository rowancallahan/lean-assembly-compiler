-- lib: Opts
-- uses: Text Opts Files Same AllOpts Order NumOpt
/-- does the byte end a field? `none`: blanks (32 space, 9 tab), else one separator -/
def sep? (c : Option UInt8) (b : UInt8) : Bool := match c with | some c => b == c | none => b == 32 || b == 9
/-- the first field: blanks in front of it do not count -/
def noBlanks (c : Option UInt8) (l : List UInt8) : List UInt8 := if c = none then l.dropWhile (sep? c) else l
theorem noBlanks_le (c : Option UInt8) (l : List UInt8) : (noBlanks c l).length ≤ l.length := by
  unfold noBlanks; split
  · exact (List.dropWhile_suffix _).length_le
  · exact Nat.le_refl _
/-- the fields from the start of one on: each ends at a separator; with blanks, the blanks behind it are passed over -/
def splitF (c : Option UInt8) (l : List UInt8) : List (List UInt8) :=
  l.takeWhile (fun b => !sep? c b) :: match h : l.dropWhile (fun b => !sep? c b) with
    | [] => []
    | _ :: t => splitF c (noBlanks c t)
termination_by l.length
decreasing_by
  have h1 := (List.dropWhile_suffix (p := fun b => !sep? c b) (l := l)).length_le
  have h2 := noBlanks_le c t
  rw [h] at h1; simp at h1; omega
def fieldsOf (c : Option UInt8) (l : List UInt8) : List (List UInt8) := if noBlanks c l = [] then [] else splitF c (noBlanks c l)
/-- field `m` of a line, from 1; empty if there is none -/
def fieldOf (c : Option UInt8) (m : Nat) (l : List UInt8) : List UInt8 := (fieldsOf c l).getD (m - 1) []
def isDigit (b : UInt8) : Bool := digit? b
def numOf (v : Nat) (l : List UInt8) : Nat := l.foldl (fun n d => min (n * 10 + (d.toNat - 48)) 1099511627776) v
theorem digit_range : ∀ c : UInt8, (decide (48 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57)) = isDigit c := allBytes (by decide)
def one? (a : List UInt8) : Option UInt8 := match a with | [c] => some c | _ => none
/-- the items of one LIST of `-o`: `0` (the join field, file 0) or `1.m`, `2.m`, with one comma, blank or tab between two -/
def parseList : List UInt8 → Option (List (Nat × Nat))
  | [] => none
  | n :: r =>
    if n = 48 then
      match r with
      | [] => some [(0, 0)]
      | s :: r' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r').map ((0, 0) :: ·) else none
    else match r with
    | d :: r1 =>
      let digs := r1.takeWhile isDigit
      let v := numOf 0 digs
      if (n = 49 ∨ n = 50) ∧ d = 46 ∧ digs ≠ [] ∧ v ≠ 0 then
        match h : r1.dropWhile isDigit with
        | [] => some [(n.toNat - 48, v)]
        | s :: r' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r').map ((n.toNat - 48, v) :: ·) else none
      else none
    | [] => none
termination_by l => l.length
decreasing_by
  · simp; omega
  · have h1 := (List.dropWhile_suffix (p := isDigit) (l := r1)).length_le
    rw [h] at h1; simp at h1 ⊢; omega
/-- all `-o`, one behind the other -/
def allLists : List (UInt8 × List UInt8) → Option (List (Nat × Nat))
  | [] => some []
  | (c, a) :: l => if c = 111 then (parseList a).bind fun x => (allLists l).map (x ++ ·) else allLists l
/-- `c`: the separator (`none`: blanks); `f1 f2`: the join fields; `e`: TEXT; `a1 a2`: write the lines of file 1, 2 without
a partner; `pairs`; `o`: the items of `-o` -/
structure Conf where
  c : Option UInt8
  f1 : Nat
  f2 : Nat
  e : List UInt8
  a1 : Bool
  a2 : Bool
  pairs : Bool
  o : List (Nat × Nat)
def outByte (cf : Conf) : UInt8 := cf.c.getD 32
/-- one output line for the line `a` of file 1 and `b` of file 2 (an absent one is empty), with the join field `k` -/
def outLine (cf : Conf) (a b k : List UInt8) : List UInt8 :=
  (if cf.o = [] then
    k ++ ((fieldsOf cf.c a).eraseIdx (cf.f1 - 1) ++ (fieldsOf cf.c b).eraseIdx (cf.f2 - 1)).flatMap (outByte cf :: ·)
  else [outByte cf].intercalate (cf.o.map fun it =>
    let v := if it.1 = 0 then k else if it.1 = 1 then fieldOf cf.c it.2 a else fieldOf cf.c it.2 b
    if v = [] then cf.e else v)) ++ [10]
/-- what stands for the line `a` of file 1: its pairs, or itself if it has no partner in `t` -/
def block1 (cf : Conf) (t : List (List UInt8)) (a : List UInt8) : List UInt8 :=
  let k := fieldOf cf.c cf.f1 a
  let same := t.filter fun b => k = fieldOf cf.c cf.f2 b
  (if cf.pairs then same.flatMap fun b => outLine cf a b k else []) ++ (if cf.a1 ∧ same = [] then outLine cf a [] k else [])
/-- the lines of file 2 that are written alone -/
def lone2 (cf : Conf) (s t : List (List UInt8)) : List (List UInt8) :=
  if cf.a2 then t.filter fun b => decide (s.filter (fun a => fieldOf cf.c cf.f2 b = fieldOf cf.c cf.f1 a) = []) else []
def item1 (cf : Conf) (t : List (List UInt8)) (a : List UInt8) : List UInt8 × List UInt8 := (fieldOf cf.c cf.f1 a, block1 cf t a)
def item2 (cf : Conf) (b : List UInt8) : List UInt8 × List UInt8 := (fieldOf cf.c cf.f2 b, outLine cf [] b (fieldOf cf.c cf.f2 b))
/-- the lines of file 1 with their pairs, and the lines of file 2 that stand alone, merged by the join field -/
def output (cf : Conf) (s t : List (List UInt8)) : List UInt8 :=
  (List.merge (s.map (item1 cf t)) ((lone2 cf s t).map (item2 cf)) fun x y => decide (¬ y.1 < x.1)).flatMap (·.2)
def oneTwo (a : List UInt8) : Bool := a = [49] || a = [50]
/-- 116 is `t`, 97 `a`, 118 `v`, 101 `e`, 111 `o`, 49 and 50 are `1` and `2` -/
def spec (args files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  let s := lines (files.getD 0 []); let t := lines (files.getD 1 [])
  match only (options [] [116, 97, 118, 101, 111, 49, 50] [] args) with
  | none => (1, [])
  | some l =>
    if has 116 l ∧ (valueOf 116 l).bind one? = none then (1, [])
    else if l.any (fun o => (o.1 = 97 || o.1 = 118) && !oneTwo o.2) ∨ (has 97 l ∧ has 118 l) then (1, []) else
    match numberTo (2 ^ 40) 1 (valueOf 49 l), numberTo (2 ^ 40) 1 (valueOf 50 l), allLists l with
    | some f1, some f2, some o =>
      let named := fun k => l.any fun x => (x.1 = 97 || x.1 = 118) && x.2 = [k]
      (0, output ⟨(valueOf 116 l).bind one?, f1, f2, (valueOf 101 l).getD [], named 49, named 50, !has 118 l, o⟩ s t)
    | _, _, _ => (1, [])
/-- the separator as the program has it -/
def sepNum : Option UInt8 → UInt64 | some c => c.toUInt64 | none => 256
theorem lt256 (c : UInt8) : ¬ c.toUInt64 = 256 := fun q => by have := congrArg UInt64.toNat q; have := c.toNat_lt; simp at *; omega
theorem isSep_eq (c : Option UInt8) (b : UInt8) : isSep (sepNum c) b.toUInt64 = if sep? c b then 1 else 0 := by
  cases c with
  | none => simp [isSep, sepNum, sep?, lt256, eqn]
  | some c => simp [isSep, sepNum, sep?, lt256, u8c]
theorem sepNum_256 (c : Option UInt8) : (sepNum c == 256) = decide (c = none) := by cases c <;> simp [sepNum, lt256]
theorem fieldStart_eq (c : Option UInt8) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64), Seg x i j l → l.length ≤ n → Seg x (fieldStart n x (sepNum c) i j) j (noBlanks c l) := by
  induction l with
  | nil => intro n x i j h _; have : noBlanks c [] = [] := by simp [noBlanks]
           rw [this]; cases n <;> simp [fieldStart, h.nil, h]
  | cons b l ih =>
    intro n x i j h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [fieldStart, sepNum_256, g1, g2, isSep_eq, bit, decide_true, Bool.and_true]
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
/-- the loop over the arguments does what `options` says; all letters take a value -/
theorem readOpts_eq {x e} (n : Nat) : ∀ (as : List (List UInt8)) (p : UInt64) (b : Buf), 0 < p.toNat → Seg x p e (words as) → (∀ a ∈ as, 0 ∉ a) → as.length < n →
    AllRight x e [] b (readOpts n x p e b) (options [] [116, 97, 118, 101, 111, 49, 50] [] as) := by
  induction n with
  | zero => intro as p b _ _ _ h; omega
  | succ n ih =>
    intro as p b hp h h0 hn
    have stop : ∀ (as : List (List UInt8)) (i : UInt64), 0 < i.toNat → (∀ a ∈ as, 0 ∉ a) → Seg x i e (words as) → AllRight x e [] b { b := b, ops := i } (some ([], as)) :=
      fun as i hi has h => ⟨ne_zero_of_seg h hi, h, has, [], by simp, rfl⟩
    rw [readOpts]
    cases as with
    | nil => rw [if_neg (by simp [h.nil])]; simp only [options]; exact stop [] _ hp h0 h
    | cons a as =>
      have ha := h0 a (by simp)
      have has : ∀ a ∈ as, 0 ∉ a := fun b hb => h0 b (by simp [hb])
      obtain ⟨g1, g2, g3, g4⟩ := arg_step h ha
      have hw : words (a :: as) = a ++ 0 :: words as := by simp [words]
      have h' := h
      rw [hw] at h'
      have hle := h'.le
      cases a with
      | nil => rw [if_neg (by simp [h'.cons.2.1])]; simp only [options]; exact stop _ _ hp h0 h
      | cons c0 a =>
        obtain ⟨_, k2, k3, k4⟩ := h'.cons
        simp only [List.length_cons, List.cons_append, List.length_append] at hle
        by_cases hd : c0 = 45
        case neg =>
          have : (rd x p == 45) = false := by
            rw [k2]; simp only [beq_eq_false_iff_ne, ne_eq]
            exact fun q => hd (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat q))
          rw [if_neg (by simp [this])]
          have plain : options [] [116, 97, 118, 101, 111, 49, 50] [] ((c0 :: a) :: as) = some ([], (c0 :: a) :: as) := by
            rw [options]
            · intro q; injection q with q _; exact hd q
            · intro _ _ q; injection q with q _; exact hd q
          rw [plain]; exact stop _ _ hp h0 h
        case pos =>
        subst hd
        cases a with
        | nil =>
          rw [if_neg (by simp [k3.cons.2.1])]
          have : options [] [116, 97, 118, 101, 111, 49, 50] [] ([45] :: as) = some ([], [45] :: as) := by simp [options]
          rw [this]; exact stop _ _ hp h0 h
        | cons c a =>
          obtain ⟨_, m2, m3, m4⟩ := k3.cons
          simp only [List.mem_cons, not_or] at ha
          have hc : c ≠ 0 := Ne.symm ha.2.1
          have e2 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
          rw [e2] at m3
          rw [e2] at m4
          have p1 : (p + 1).toNat = p.toNat + 1 := k4
          have p2 : (p + 2).toNat = p.toNat + 2 := by omega
          have pl : p < e := g4
          rw [if_pos (by simp [pl, k2, m2, zero8, hc, eqn])]
          simp only [m2]
          have dash : (c.toUInt64 == 45) = decide (c = 45) := by
            rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; rw [show (45 : UInt64) = (45 : UInt8).toUInt64 from rfl, u64_eq]
          have third : (rd x (p + 2) == 0) = decide (a = []) := by
            cases a with
            | nil =>
              have : argEnd (len' x) x p = p + 2 := UInt64.toNat_inj.1 (by have := g1.le; simp at this; omega)
              rw [← this, g2]; rfl
            | cons d a =>
              have hd0 : d ≠ 0 := by have := ha.2.2; simp at this; exact Ne.symm this.1
              rw [m3.cons.2.1]; simp [zero8, hd0]
          have enda : a = [] → argEnd (len' x) x p = p + 2 := fun q => UInt64.toNat_inj.1 (by have := g1.le; subst q; simp at this; omega)
          by_cases two : c = 45 ∧ a = []
          · obtain ⟨c45, an⟩ := two
            rw [if_pos (by rw [dash, third]; simp [c45, an])]
            subst c45 an
            have e3 : argEnd (len' x) x p + 1 = p + 3 := by rw [enda rfl, UInt64.add_assoc]; rfl
            rw [e3] at g3
            have : options [] [116, 97, 118, 101, 111, 49, 50] [] ([45, 45] :: as) = some ([], as) := by simp [options]
            rw [this]
            have : p.toNat + 3 < 2 ^ 64 := by have := g1.le; have := g3.le; simp at this; omega
            exact stop as _ (by rw [add_nat _ _ (by simpa using this)]; omega) has g3
          rw [if_neg (by rw [dash, third]; simpa using two)]
          have opt : options [] [116, 97, 118, 101, 111, 49, 50] [] ((45 :: c :: a) :: as) = options [] [116, 97, 118, 101, 111, 49, 50] (c :: a) as := by
            rw [options]
            all_goals (intros; simp_all)
          rw [opt, options_cons, if_neg (show c ∉ ([] : List UInt8) from List.not_mem_nil)]
          have inW : (c.toUInt64 == 116 || c.toUInt64 == 97 || c.toUInt64 == 118 || c.toUInt64 == 101 || c.toUInt64 == 111 || c.toUInt64 == 49 || c.toUInt64 == 50) = true ↔ c ∈ ([116, 97, 118, 101, 111, 49, 50] : List UInt8) := by
            have q : ∀ d : UInt8, (c.toUInt64 = d.toUInt64) = (c = d) := fun d => u8c c d
            simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
            rw [show (116 : UInt64) = (116 : UInt8).toUInt64 from rfl, show (97 : UInt64) = (97 : UInt8).toUInt64 from rfl, show (118 : UInt64) = (118 : UInt8).toUInt64 from rfl,
              show (101 : UInt64) = (101 : UInt8).toUInt64 from rfl, show (111 : UInt64) = (111 : UInt8).toUInt64 from rfl, show (49 : UInt64) = (49 : UInt8).toUInt64 from rfl,
              show (50 : UInt64) = (50 : UInt8).toUInt64 from rfl]
            simp only [q, or_assoc]
          by_cases w : c ∈ ([116, 97, 118, 101, 111, 49, 50] : List UInt8)
          case neg => rw [if_neg (fun r => w (inW.1 r)), if_neg w]; rfl
          rw [if_pos (inW.2 w), if_pos w]
          -- the value: behind the letter, or the next argument
          have value : ∀ (v : UInt64) (val : List UInt8) (rest : List (List UInt8)), 0 < v.toNat → p.toNat < v.toNat → 0 ∉ val → (∀ a ∈ rest, 0 ∉ a) → rest.length < n → Seg x v e (words (val :: rest)) →
              AllRight x e [] b (if v < e then readOpts n x (argEnd (len' x) x v + 1) e (bpush (bpush b c.toUInt64) v) else { b := b, ops := 0 })
                (add (c, val) (options [] [116, 97, 118, 101, 111, 49, 50] [] rest)) := by
            intro v val rest hv _ hval hrest hlen h
            obtain ⟨v1, v2, v3, v4⟩ := arg_step h hval
            have l1 := v1.le; have l3 := h.le
            have e1 := suc x (argEnd (len' x) x v) (by rw [lt64] at v4; simp [words] at l3; omega) (by omega)
            rw [if_pos v4]
            exact all_add (ih rest _ _ (by omega) v3 hrest hlen) fun _ => ⟨hv, hval, _, v1, v2⟩
          simp only [List.length_cons] at hn
          by_cases an : a = []
          · subst an
            rw [show (if (rd x (p + 2) == 0) = true then p + 3 else p + 2) = p + 3 by rw [third]; rfl]
            simp only [ne_eq, not_true_eq_false, if_false]
            have e3 : argEnd (len' x) x p + 1 = p + 3 := by rw [enda rfl, UInt64.add_assoc]; rfl
            rw [e3] at g3
            have p3 : (p + 3).toNat = p.toNat + 3 := by
              have := g1.le; have := g3.le; exact add_nat _ _ (by simp; omega)
            cases as with
            | nil => simp only [if_neg (Seg.nil g3)]; rfl
            | cons a2 as =>
              exact value _ a2 as (by omega) (by omega) (has a2 (by simp)) (fun b hb => has b (by simp [hb])) (by simp at hn; omega) g3
          · rw [show (if (rd x (p + 2) == 0) = true then p + 3 else p + 2) = p + 2 by rw [third, if_neg (by simpa using an)], if_pos an]
            have hv : Seg x (p + 2) e (words (a :: as)) := by simpa [words] using m3
            have av : 0 ∉ a := ha.2.2
            exact value _ a as (by omega) (by omega) av has (by omega) hv
/-- a string that stops at a 0 byte -/
def Txt (x : List UInt8) (i e : UInt64) (l : List UInt8) : Prop := Seg x i e l ∧ rd x e = 0 ∧ 0 ∉ l
theorem Txt.nil {x i e} (h : Txt x i e []) : rd x i = 0 := by rw [h.1.nil_eq]; exact h.2.1
theorem Txt.cons {x i e b l} (h : Txt x i e (b :: l)) : rd x i = b.toUInt64 ∧ b ≠ 0 ∧ Txt x (i + 1) e l ∧ (i + 1).toNat = i.toNat + 1 := by
  obtain ⟨_, h2, h3, h4⟩ := h.1.cons
  have z := h.2.2; simp at z
  exact ⟨h2, Ne.symm z.1, ⟨h3, h.2.1, z.2⟩, h4⟩
theorem digits_walk {x e} (l : List UInt8) : ∀ (n : Nat) (i v : UInt64), Txt x i e l → l.length ≤ n → v.toNat ≤ 1099511627776 →
    Seg x i (digitsEnd n x i) (l.takeWhile isDigit) ∧ Txt x (digitsEnd n x i) e (l.dropWhile isDigit) ∧ (digitsFrom n x i v).toNat = numOf v.toNat (l.takeWhile isDigit) := by
  induction l with
  | nil =>
    intro n i v h _ _
    have a : digitsEnd n x i = i := by
      cases n with
      | zero => rfl
      | succ n => rw [digitsEnd, h.nil]; rfl
    have b : digitsFrom n x i v = v := by
      cases n with
      | zero => rfl
      | succ n => rw [digitsFrom, h.nil]; rfl
    rw [a, b]; exact ⟨Seg.none h.1.le.2.2 (by have := h.1.le; omega), h, rfl⟩
  | cons c l ih =>
    intro n i v h hn hv
    obtain ⟨g1, _, g3, g4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have dg : (decide (48 ≤ rd x i) && decide (rd x i ≤ 57)) = isDigit c := by rw [g1]; exact digit_range c
      rw [digitsEnd, digitsFrom, dg]
      by_cases q : isDigit c
      · have c48 : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
          have := q; simp only [isDigit, digit?, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at this; simpa using this
        have s : (rd x i - 48).toNat = c.toNat - 48 := by
          rw [g1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        have e1 : (v * 10 + (rd x i - 48)).toNat = v.toNat * 10 + (c.toNat - 48) := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, s]; simp only [UInt64.reduceToNat]; omega
        have e2 : (if 1099511627776 < v * 10 + (rd x i - 48) then 1099511627776 else v * 10 + (rd x i - 48)).toNat = min (v.toNat * 10 + (c.toNat - 48)) 1099511627776 := by
          have cc : (1099511627776 < v * 10 + (rd x i - 48)) ↔ 1099511627776 < v.toNat * 10 + (c.toNat - 48) := by rw [lt64, e1]; rfl
          by_cases w : 1099511627776 < v.toNat * 10 + (c.toNat - 48)
          · rw [if_pos (cc.2 w)]; simp only [UInt64.reduceToNat]; omega
          · rw [if_neg (fun r => w (cc.1 r)), e1]; omega
        obtain ⟨k1, k2, k3⟩ := ih n _ _ g3 (by simpa using hn) (by rw [e2]; omega)
        simp only [if_pos q, List.takeWhile_cons_of_pos q, List.dropWhile_cons_of_pos q]
        have one : Seg x i (i + 1) [c] := by
          obtain ⟨j, j1, j2⟩ := (show Seg x i e ([c] ++ l) from h.1).append
          have : j = i + 1 := UInt64.toNat_inj.1 (by have := j1.le; simp at this; omega)
          rwa [this] at j1
        refine ⟨one.join k1, k2, ?_⟩
        rw [k3, e2]; simp [numOf]
      · simp only [if_neg q, List.takeWhile_cons_of_neg q, List.dropWhile_cons_of_neg q]
        exact ⟨Seg.none h.1.le.2.2 (by have := h.1.le; omega), h, rfl⟩
/-- how the items stand in the buffer -/
def enc (its : List (Nat × Nat)) : Buf := its.flatMap fun it => [it.1.toUInt64, it.2.toUInt64]
theorem items_eq {x e} (n : Nat) : ∀ (v : List UInt8) (p : UInt64) (g : Buf), Txt x p e v → v.length < n →
    match parseList v with
    | none => (items n x p g).ops = 0
    | some its => (items n x p g).ops = 1 ∧ (items n x p g).b = g ++ enc its := by
  induction n with
  | zero => intro v p g _ h; omega
  | succ n ih =>
    intro v p g h hn
    have le := h.1.le
    rw [items]
    cases v with
    | nil =>
      rw [parseList]
      simp only [h.nil]
      rfl
    | cons c r =>
      obtain ⟨g1, g2, g3, g4⟩ := h.cons
      simp only [List.length_cons] at hn le
      have isn : ∀ (d : UInt8), (rd x p == d.toUInt64) = decide (c = d) := fun d => by
        rw [g1, Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, u64_eq]
      have i48 : (rd x p == 48) = decide (c = 48) := isn 48
      have i49 : (rd x p == 49) = decide (c = 49) := isn 49
      have i50 : (rd x p == 50) = decide (c = 50) := isn 50
      -- what follows an item: nothing, or one separator and more
      have follow : ∀ (q : UInt64) (r : List UInt8) (it : Nat × Nat) (h2 : Buf), Txt x q e r → r.length < n + 1 → h2 = g ++ enc [it] → r.length ≤ c.toNat * 0 + r.length →
          (match (motive := List UInt8 → Option (List (Nat × Nat))) r with
            | [] => some [it]
            | s :: r' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r').map (it :: ·) else none) = match r with
            | [] => some [it]
            | s :: r' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r').map (it :: ·) else none := fun _ r _ _ _ _ _ _ => by cases r <;> rfl
      have tail : ∀ (q : UInt64) (r' : List UInt8) (it : Nat × Nat), Txt x q e r' → r'.length ≤ n →
          match (match r' with
            | [] => some [it]
            | s :: r'' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r'').map (it :: ·) else none) with
          | none => (if (rd x q == 0) = true then ({ b := g ++ enc [it], ops := 1 } : Given)
              else if (rd x q == 44 || blank (rd x q) == 1) = true then items n x (q + 1) (g ++ enc [it]) else { b := g ++ enc [it], ops := 0 }).ops = 0
          | some its => (if (rd x q == 0) = true then ({ b := g ++ enc [it], ops := 1 } : Given)
              else if (rd x q == 44 || blank (rd x q) == 1) = true then items n x (q + 1) (g ++ enc [it]) else { b := g ++ enc [it], ops := 0 }).ops = 1 ∧
              (if (rd x q == 0) = true then ({ b := g ++ enc [it], ops := 1 } : Given)
              else if (rd x q == 44 || blank (rd x q) == 1) = true then items n x (q + 1) (g ++ enc [it]) else { b := g ++ enc [it], ops := 0 }).b = g ++ enc its := by
        intro q r' it t hl
        cases r' with
        | nil => simp only [t.nil, beq_self_eq_true, if_true]; exact ⟨trivial, trivial⟩
        | cons s r'' =>
          obtain ⟨s1, s2, s3, _⟩ := t.cons
          have nz : (rd x q == 0) = false := by rw [s1]; simp [zero8, s2]
          have sp : (rd x q == 44 || blank (rd x q) == 1) = decide (s = 44 ∨ s = 32 ∨ s = 9) := by
            have e : ∀ d : UInt8, (s.toUInt64 = d.toUInt64) = (s = d) := fun d => u8c s d
            have e44 : (s.toUInt64 == 44) = decide (s = 44) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (e 44)
            have e32 : (s.toUInt64 == 32) = decide (s = 32) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (e 32)
            have e9 : (s.toUInt64 == 9) = decide (s = 9) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (e 9)
            rw [s1, blank, e44, e32, e9]
            by_cases a : s = 44 <;> by_cases b : s = 32 <;> by_cases d : s = 9 <;> simp [a, b, d]
          simp only [nz, Bool.false_eq_true, if_false, sp, decide_eq_true_eq]
          by_cases w : s = 44 ∨ s = 32 ∨ s = 9
          · simp only [if_pos w]
            have := ih r'' (q + 1) (g ++ enc [it]) s3 (by simp at hl; omega)
            cases pl : parseList r'' with
            | none => rw [pl] at this; exact this
            | some its => rw [pl] at this; simp only [Option.map_some]; exact ⟨this.1, by rw [this.2]; simp [enc]⟩
          · simp only [if_neg w]
      have push : ∀ (a b : UInt64), bpush (bpush g a) b = g ++ [a, b] := fun a b => by simp [bpush]
      by_cases z : c = 48
      · have c48 : (rd x p == 48) = true := by rw [i48]; simp [z]
        have c49 : (rd x p == 49 || rd x p == 50) = false := by rw [i49, i50, z]; rfl
        have enc0 : bpush (bpush g 0) 0 = g ++ enc [(0, 0)] := by rw [push]; rfl
        have one : ((1 : UInt64) == 0) = false := rfl
        simp only [c48, c49, Bool.false_eq_true, if_false, if_true, one, enc0]
        have := tail (p + 1) r (0, 0) g3 (by omega)
        have pp : parseList (c :: r) = match r with
            | [] => some [(0, 0)]
            | s :: r' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r').map ((0, 0) :: ·) else none := by
          rw [parseList.eq_def]; simp only [if_pos z]; cases r <;> rfl
        cases r with
        | nil => rw [pp]; exact this
        | cons y ys => rw [pp]; exact this
      · have c48 : (rd x p == 48) = false := by rw [i48]; simp [z]
        simp only [c48, Bool.false_eq_true, if_false]
        have bad : ∀ (a b : Given), a.ops = 0 → ((0 : UInt64) == 0) = true := fun _ _ _ => rfl
        cases r with
        | nil =>
          have pp : parseList [c] = none := by rw [parseList.eq_def]; simp only [if_neg z]
          rw [pp]
          have d46 : (rd x (p + 1) == 46) = false := by rw [g3.nil]; rfl
          simp only [d46, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
        | cons d r1 =>
          obtain ⟨d1, _, d3, _⟩ := g3.cons
          have e2 : p + 1 + 1 = p + 2 := by rw [UInt64.add_assoc]; rfl
          rw [e2] at d3
          have d46 : (rd x (p + 1) == 46) = decide (d = 46) := by
            rw [d1, Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (u8c d 46)
          by_cases nn : c = 49 ∨ c = 50
          case neg =>
            have c49 : (rd x p == 49 || rd x p == 50) = false := by rw [i49, i50]; simpa using nn
            have pp : parseList (c :: d :: r1) = none := by
              rw [parseList.eq_def]; simp only [if_neg z]; rw [if_neg (fun w => nn w.1)]
            rw [pp]
            simp only [c49, Bool.false_and, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
          have c49 : (rd x p == 49 || rd x p == 50) = true := by rw [i49, i50]; simpa using nn
          simp only [c49, if_true, Bool.true_and]
          obtain ⟨w1, w2, w3⟩ := digits_walk (x := x) (e := e) r1 (len' x) (p + 2) 0 d3 d3.1.fuel (by decide)
          simp only [UInt64.toNat_zero] at w3
          generalize digitsEnd (len' x) x (p + 2) = q at w1 w2 ⊢
          generalize digitsFrom (len' x) x (p + 2) 0 = vv at w3 ⊢
          have dq : (p + 2 < q) ↔ r1.takeWhile isDigit ≠ [] := by
            have := w1.le
            rw [lt64]
            cases hh : r1.takeWhile isDigit with
            | nil => rw [hh] at this; simp at this ⊢; omega
            | cons y ys => rw [hh] at this; simp at this ⊢; omega
          have v0 : (vv != 0) = decide (numOf 0 (r1.takeWhile isDigit) ≠ 0) := by
            rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, ← UInt64.toNat_inj, w3]; rfl
          have cond : (if (rd x (p + 1) == 46 && decide (p + 2 < q) && vv != 0) = true then (1 : UInt64) else 0) =
              if d = 46 ∧ r1.takeWhile isDigit ≠ [] ∧ numOf 0 (r1.takeWhile isDigit) ≠ 0 then 1 else 0 := by
            rw [d46, v0]; simp only [dq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
          rw [cond]
          by_cases good : d = 46 ∧ r1.takeWhile isDigit ≠ [] ∧ numOf 0 (r1.takeWhile isDigit) ≠ 0
          case neg =>
            have pp : parseList (c :: d :: r1) = none := by
              rw [parseList.eq_def]; simp only [if_neg z]; rw [if_neg (fun w => good w.2)]
            rw [pp]
            simp only [if_neg good, beq_self_eq_true, if_true]
          have one : ((1 : UInt64) == 0) = false := rfl
          simp only [if_pos good, one, Bool.false_eq_true, if_false]
          have cn : c - 0 = c := by simp
          have nat : c.toNat = 49 ∨ c.toNat = 50 := by rcases nn with h | h <;> simp [h]
          have encd : bpush (bpush g (rd x p - 48)) vv = g ++ enc [(c.toNat - 48, numOf 0 (r1.takeWhile isDigit))] := by
            rw [push]; simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            congr 2
            · apply UInt64.toNat_inj.1
              rw [g1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), Nat.toUInt64_eq, UInt64.toNat_ofNat']; simp; omega
            · congr 1; apply UInt64.toNat_inj.1
              have : numOf 0 (r1.takeWhile isDigit) < 2 ^ 64 := by rw [← w3]; exact UInt64.toNat_lt _
              rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', w3]; omega
          rw [encd]
          have pp : parseList (c :: d :: r1) = match r1.dropWhile isDigit with
              | [] => some [(c.toNat - 48, numOf 0 (r1.takeWhile isDigit))]
              | s :: r' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r').map ((c.toNat - 48, numOf 0 (r1.takeWhile isDigit)) :: ·) else none := by
            rw [parseList.eq_def]; simp only [if_neg z]; rw [if_pos ⟨nn, good⟩]
            split <;> rename_i h <;> rw [h]
          rw [pp]
          have l1 : (r1.dropWhile isDigit).length ≤ r1.length := (List.dropWhile_suffix _).length_le
          exact tail q _ _ w2 (by simp at hn; omega)
theorem lists_eq {x F} (hF : (111 : UInt8) ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k : UInt64) (s t g : Buf), Listed x F l t → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    match allLists l with
    | none => (lists n x k (s ++ t) g).ops = 0
    | some its => (lists n x k (s ++ t) g).ops = 1 ∧ (lists n x k (s ++ t) g).b = g ++ enc its := by
  induction l with
  | nil =>
    intro n k s t g h hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; rw [allLists, lists, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]; simp [enc]
  | cons o l ih =>
    intro n k s t g h hk hl hn
    obtain ⟨c, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, hp, h'⟩ := h
    have k1 : (k + 1).toNat = (s ++ [c.toUInt64]).length := by rw [add_nat _ _ (by simp at hl ⊢; omega)]; simp [hk]
    have g1 : bget (s ++ c.toUInt64 :: p :: t') k = c.toUInt64 := bget_at s _ _ rfl hk
    have g2 : bget (s ++ c.toUInt64 :: p :: t') (k + 1) = p := bget_at (b := s ++ c.toUInt64 :: p :: t') (i := k + 1) (s ++ [c.toUInt64]) p t' (by simp) k1
    have rest := fun g => ih n (k + 2) (s ++ [c.toUInt64, p]) t' g h' (by rw [add_nat _ _ (by simp at hl ⊢; omega)]; simp [hk]) (by simpa using hl) (by simpa using hn)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at rest
    have e : (c.toUInt64 == 111) = decide (c = 111) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (u8c c 111)
    rw [lists, if_pos (by rw [lt64, size_at _ hl, hk]; simp), g1, g2, e, allLists]
    by_cases q : c = 111
    · subst q
      obtain ⟨p0, a0, j, sj, z⟩ := hp hF
      have len : a.length < len' x := by have := sj.le; unfold len'; omega
      have it := items_eq (x := x) (e := j) (len' x) a p g ⟨sj, z, a0⟩ len
      simp only [decide_true, if_true]
      cases pa : parseList a with
      | none => rw [pa] at it; simp only [Option.bind_none]; rw [if_pos (by simp [it])]; exact it
      | some x1 =>
        rw [pa] at it
        simp only [Option.bind_some]
        rw [if_neg (by rw [it.1]; decide), it.2]
        have := rest (g ++ enc x1)
        cases al : allLists l with
        | none => rw [al] at this; exact this
        | some x2 => rw [al] at this; simp only [Option.map_some]; exact ⟨this.1, by rw [this.2]; simp [enc]⟩
    · simp only [q, decide_false, Bool.false_eq_true, if_false]; exact rest g
theorem placeOf_eq {x F} (q : UInt8) (hq : q ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k r : UInt64) (s t : Buf), Listed x F l t → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    match valueOf q l with
    | none => placeOf n q.toUInt64 k r (s ++ t) = r
    | some a => placeOf n q.toUInt64 k r (s ++ t) ≠ 0 ∧ 0 ∉ a ∧ ∃ j, Seg x (placeOf n q.toUInt64 k r (s ++ t)) j a ∧ rd x j = 0 := by
  induction l with
  | nil =>
    intro n k r s t h hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; simp only [valueOf]; rw [placeOf, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]
  | cons o l ih =>
    intro n k r s t h hk hl hn
    obtain ⟨d, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, hp, h'⟩ := h
    have k1 : (k + 1).toNat = (s ++ [d.toUInt64]).length := by rw [add_nat _ _ (by simp at hl ⊢; omega)]; simp [hk]
    have g1 : bget (s ++ d.toUInt64 :: p :: t') k = d.toUInt64 := bget_at s _ _ rfl hk
    have g2 : bget (s ++ d.toUInt64 :: p :: t') (k + 1) = p := bget_at (b := s ++ d.toUInt64 :: p :: t') (i := k + 1) (s ++ [d.toUInt64]) p t' (by simp) k1
    have e : (d.toUInt64 == q.toUInt64) = decide (d = q) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (u8c d q)
    have rest := ih n (k + 2) (if (d.toUInt64 == q.toUInt64) = true then p else r) (s ++ [d.toUInt64, p]) t' h'
      (by rw [add_nat _ _ (by simp at hl ⊢; omega)]; simp [hk]) (by simpa using hl) (by simpa using hn)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at rest
    rw [placeOf, if_pos (by rw [lt64, size_at _ hl, hk]; simp), g1, g2, valueOf]
    cases hv : valueOf q l with
    | some a' => rw [hv] at rest; exact rest
    | none =>
      rw [hv] at rest
      simp only []
      rw [rest, e]
      by_cases c : d = q
      · subst c
        obtain ⟨p0, a0, j, sj, z⟩ := hp hq
        rw [if_pos rfl, if_pos (by simp)]
        exact ⟨fun w => by rw [w] at p0; simp at p0, a0, j, sj, z⟩
      · rw [if_neg c, if_neg (by simpa using c)]
/-- the bits that `scan` collects -/
def bits (a b ha hv bad : Bool) : UInt64 := (if a then 1 else 0) ||| (if b then 2 else 0) ||| (if ha then 4 else 0) ||| (if hv then 8 else 0) ||| (if bad then 16 else 0)
def namedIn (k : UInt8) (l : List (UInt8 × List UInt8)) : Bool := l.any fun x => (x.1 = 97 || x.1 = 118) && x.2 = [k]
def badIn (l : List (UInt8 × List UInt8)) : Bool := l.any fun o => (o.1 = 97 || o.1 = 118) && !oneTwo o.2
def letterIn (c : UInt8) (l : List (UInt8 × List UInt8)) : Bool := l.any fun o => o.1 = c
theorem letterIn_has (c : UInt8) (l) : letterIn c l = has c l := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨d, a⟩ := o
    rw [has_cons, ← ih]; simp only [letterIn, List.any_cons]
    rw [Bool.or_comm]; rfl
theorem scan_eq {x F} (h97 : (97 : UInt8) ∉ F) (h118 : (118 : UInt8) ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k : UInt64) (s t : Buf) (a b ha hv bad : Bool), Listed x F l t → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    scan n x k (bits a b ha hv bad) (s ++ t) = bits (a || namedIn 49 l) (b || namedIn 50 l) (ha || letterIn 97 l) (hv || letterIn 118 l) (bad || badIn l) := by
  induction l with
  | nil =>
    intro n k s t a b ha hv bad h hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; rw [scan, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]; simp [namedIn, badIn, letterIn]
  | cons o l ih =>
    intro n k s t a b ha hv bad h hk hl hn
    obtain ⟨c, v⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, hp, h'⟩ := h
    have k1 : (k + 1).toNat = (s ++ [c.toUInt64]).length := by rw [add_nat _ _ (by simp at hl ⊢; omega)]; simp [hk]
    have g1 : bget (s ++ c.toUInt64 :: p :: t') k = c.toUInt64 := bget_at s _ _ rfl hk
    have g2 : bget (s ++ c.toUInt64 :: p :: t') (k + 1) = p := bget_at (b := s ++ c.toUInt64 :: p :: t') (i := k + 1) (s ++ [c.toUInt64]) p t' (by simp) k1
    have rest := fun a b ha hv bad => ih n (k + 2) (s ++ [c.toUInt64, p]) t' a b ha hv bad h' (by rw [add_nat _ _ (by simp at hl ⊢; omega)]; simp [hk]) (by simpa using hl) (by simpa using hn)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at rest
    have e : ∀ d : UInt8, (c.toUInt64 == d.toUInt64) = decide (c = d) := fun d => by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (u8c c d)
    have e97 : (c.toUInt64 == 97) = decide (c = 97) := e 97
    have e118 : (c.toUInt64 == 118) = decide (c = 118) := e 118
    rw [scan, if_pos (by rw [lt64, size_at _ hl, hk]; simp)]
    simp only [g1, g2, e97, e118]
    by_cases q : c = 97 ∨ c = 118
    case neg =>
      rw [not_or] at q
      simp only [q.1, q.2, decide_false, Bool.or_false, Bool.false_eq_true, if_false]
      rw [rest]; simp [namedIn, badIn, letterIn, q.1, q.2]
    rw [if_pos (by simpa using q)]
    obtain ⟨p0, a0, j, sj, z⟩ : 0 < p.toNat ∧ 0 ∉ v ∧ ∃ j, Seg x p j v ∧ rd x j = 0 := by
      rcases q with q | q <;> subst q
      · exact hp h97
      · exact hp h118
    have value : (if (rd x (p + 1) != 0) = true then (16 : UInt64) else if (rd x p == 49) = true then 1 else if (rd x p == 50) = true then 2 else 16)
        = if v = [49] then 1 else if v = [50] then 2 else 16 := by
      have e8 : ∀ (u d : UInt8), (u.toUInt64 == d.toUInt64) = decide (u = d) := fun u d => by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; exact iff_of_eq (u8c u d)
      match v, sj, a0 with
      | [], sj, _ =>
        have : rd x p = 0 := by cases sj.nil_eq; exact z
        simp [this]
      | [w], sj, _ =>
        obtain ⟨_, w1, w2, _⟩ := sj.cons
        have z1 : rd x (p + 1) = 0 := by rw [show p + 1 = j from w2.nil_eq]; exact z
        have a : (w.toUInt64 == 49) = decide (w = 49) := e8 w 49
        have b : (w.toUInt64 == 50) = decide (w = 50) := e8 w 50
        rw [z1, w1, a, b]; simp
      | w :: y :: r, sj, a0 =>
        obtain ⟨_, _, w2, _⟩ := sj.cons
        have : y ≠ 0 := by simp at a0; exact Ne.symm a0.2.1
        rw [w2.cons.2.1, if_pos (by simp [zero8, this])]; simp
    have step : ∀ (f g : UInt64), bits a b ha hv bad ||| (if (rd x (p + 1) != 0) = true then (16 : UInt64) else if (rd x p == 49) = true then 1 else if (rd x p == 50) = true then 2 else 16) ||| (if decide (c = 97) = true then 4 else 8)
        = bits (a || decide (v = [49])) (b || decide (v = [50])) (ha || decide (c = 97)) (hv || decide (c = 118)) (bad || !oneTwo v) := by
      intro _ _
      rw [value]
      have both : ¬ (v = [49] ∧ v = [50]) := fun w => by rw [w.1] at w; simp at w
      have c2 : decide (c = 118) = !decide (c = 97) := by rcases q with q | q <;> subst q <;> rfl
      have t : oneTwo v = (decide (v = [49]) || decide (v = [50])) := rfl
      rw [c2, t]
      by_cases v1 : v = [49] <;> by_cases v2 : v = [50]
      · exact absurd ⟨v1, v2⟩ both
      all_goals (simp only [v1, v2, decide_true, decide_false, if_true, if_false]; generalize decide (c = 97) = k97; cases a <;> cases b <;> cases ha <;> cases hv <;> cases bad <;> cases k97 <;> rfl)
    rw [step 0 0, rest]
    have q' : (decide (c = 97) || decide (c = 118)) = true := by simpa using q
    simp only [namedIn, badIn, letterIn, List.any_cons, q', Bool.true_and, Bool.or_assoc]
theorem splitF_eq (c : Option UInt8) (l : List UInt8) : splitF c l = l.takeWhile (fun b => !sep? c b) :: match l.dropWhile (fun b => !sep? c b) with
    | [] => [] | _ :: t => splitF c (noBlanks c t) := by
  rw [splitF]; congr 1; split <;> rename_i h <;> rw [h]
theorem splitF_nil (c : Option UInt8) : ∀ m, (splitF c []).getD m [] = [] := by
  intro m; rw [splitF_eq]; cases m <;> rfl
theorem nth_eq {x} (c : Option UInt8) (j : UInt64) (n : Nat) : ∀ (r : List UInt8) (i m : UInt64), Seg x i j r → r.length ≤ n → 1 ≤ m.toNat →
    Seg x (nth n x (sepNum c) i j m) (fieldEnd (len' x) x (sepNum c) (nth n x (sepNum c) i j m) j) ((splitF c r).getD (m.toNat - 1) []) ∧ ∃ tl, Seg x (nth n x (sepNum c) i j m) j tl := by
  induction n with
  | zero =>
    intro r i m h hn _
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have e := h.nil_eq
    have z : Seg x j j [] := e ▸ h
    rw [nth, splitF_nil]
    exact ⟨(fieldEnd_eq c [] (len' x) x j j z (Nat.zero_le _)).1, [], z⟩
  | succ n ih =>
    intro r i m h hn hm
    rw [nth]
    obtain ⟨f1, f2⟩ := fieldEnd_eq c r (len' x) x i j h h.fuel
    by_cases q : m < 2
    · rw [if_pos q]; rw [lt64] at q; simp only [UInt64.reduceToNat] at q
      have : m.toNat - 1 = 0 := by omega
      rw [this, splitF_eq, List.getD_cons_zero]
      exact ⟨f1, r, h⟩
    rw [if_neg q]
    rw [lt64] at q; simp only [UInt64.reduceToNat] at q
    have m1 : (m - 1).toNat = m.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
    have gd : (splitF c r).getD (m.toNat - 1) [] = (match r.dropWhile (fun b => !sep? c b) with
        | [] => [] | _ :: t => splitF c (noBlanks c t)).getD (m.toNat - 2) [] := by
      obtain ⟨w, hw⟩ : ∃ w, m.toNat - 1 = w + 1 := ⟨m.toNat - 2, by omega⟩
      rw [splitF_eq, hw, List.getD_cons_succ, show m.toNat - 2 = w by omega]
    have len : (r.dropWhile (fun b => !sep? c b)).length ≤ r.length := (List.dropWhile_suffix _).length_le
    have head := List.head?_dropWhile_not (fun b => !sep? c b) r
    rw [gd]
    generalize r.dropWhile (fun b => !sep? c b) = d at f2 len head ⊢
    generalize fieldEnd (len' x) x (sepNum c) i j = e at f2 ⊢
    simp only []
    cases d with
    | nil =>
      rw [if_neg f2.nil]
      have z : Seg x j j [] := Seg.none f2.1 f2.le.2.1
      have := (fieldEnd_eq c [] (len' x) x j j z (Nat.zero_le _)).1
      exact ⟨by simpa using this, [], z⟩
    | cons b t =>
      obtain ⟨g1, g2, g3, g4⟩ := f2.cons
      have sb : sep? c b = true := by simpa using head
      rw [if_pos g1]
      have next : Seg x (following x (sepNum c) e j) j (noBlanks c t) := by
        rw [following, sepNum_256]
        cases hc : c with
        | none =>
          subst hc
          rw [if_pos (by rfl)]
          have := fieldStart_eq none (b :: t) (len' x) x e j f2 f2.fuel
          have e1 : noBlanks none (b :: t) = noBlanks none t := by simp [noBlanks, sb]
          rwa [e1] at this
        | some d =>
          rw [if_neg (by simp)]
          have : noBlanks (some d) t = t := by simp [noBlanks]
          rw [this]; exact g3
      have nl := noBlanks_le c t
      have := ih (noBlanks c t) _ (m - 1) next (by simp at len; omega) (by omega)
      rw [m1, show m.toNat - 1 - 1 = m.toNat - 2 by omega] at this
      exact this
theorem fields_getD (c : Option UInt8) (l : List UInt8) (k : Nat) : (fieldsOf c l).getD k [] = (splitF c (noBlanks c l)).getD k [] := by
  unfold fieldsOf; split
  · rename_i h; rw [h, splitF_nil]; rfl
  · rfl
theorem fieldAt_eq {x i j l} (c : Option UInt8) (h : Seg x i j l) (m : UInt64) (hm : 1 ≤ m.toNat) :
    Seg x (fieldAt x (sepNum c) i j m) (fieldEnd (len' x) x (sepNum c) (fieldAt x (sepNum c) i j m) j) (fieldOf c m.toNat l) := by
  have h1 := fieldStart_eq c l _ x i j h h.fuel
  have nl := noBlanks_le c l
  rw [fieldAt, fieldOf, fields_getD]
  have := h.le
  exact (nth_eq c j (len' x) (noBlanks c l) _ m h1 h1.fuel hm).1
def outF (sb : UInt8) (f : Nat) : Nat → List (List UInt8) → List UInt8
  | _, [] => []
  | m, a :: t => (if m = f then [] else sb :: a) ++ outF sb f (m + 1) t
theorem outF_erase (sb : UInt8) (f : Nat) (fs : List (List UInt8)) : ∀ m, outF sb f m fs = (if f < m then fs else fs.eraseIdx (f - m)).flatMap (sb :: ·) := by
  induction fs with
  | nil => intro m; simp [outF]
  | cons a t ih =>
    intro m
    rw [outF, ih]
    by_cases q : m = f
    · subst q; simp
    by_cases w : f < m
    · rw [if_neg q, if_pos w, if_pos (by omega)]; simp
    · rw [if_neg q, if_neg w, if_neg (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, f - m = d + 1 := ⟨f - m - 1, by omega⟩
      rw [hd, List.eraseIdx_cons_succ, show f - (m + 1) = d by omega]; simp
theorem others_eq {x} (c : Option UInt8) (sb : UInt8) (s j f : UInt64) (hs : s.toUInt8 = sb) (n : Nat) : ∀ (r : List UInt8) (i m : UInt64) (o : List UInt8), Seg x i j r → r.length < n → m.toNat + r.length < 2 ^ 63 →
    others n x (sepNum c) s i j m f o = o ++ outF sb f.toNat m.toNat (splitF c r) := by
  induction n with
  | zero => intro r i m o _ h; omega
  | succ n ih =>
    intro r i m o h hn hm
    rw [others]
    obtain ⟨f1, f2⟩ := fieldEnd_eq c r (len' x) x i j h h.fuel
    have len : (r.dropWhile (fun b => !sep? c b)).length ≤ r.length := (List.dropWhile_suffix _).length_le
    have head := List.head?_dropWhile_not (fun b => !sep? c b) r
    rw [splitF_eq, outF]
    generalize r.takeWhile (fun b => !sep? c b) = w at f1 ⊢
    generalize r.dropWhile (fun b => !sep? c b) = d at f2 len head ⊢
    generalize fieldEnd (len' x) x (sepNum c) i j = e at f1 f2 ⊢
    have eqm : (m == f) = decide (m.toNat = f.toNat) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, UInt64.toNat_inj]
    have o1 : (if (m == f) = true then o else copy (len' x) x i e (put o s)) = o ++ (if m.toNat = f.toNat then [] else sb :: w) := by
      rw [eqm]
      by_cases q : m.toNat = f.toNat
      · simp [q]
      · simp [q, copy_all f1, put, hs]
    simp only [o1]
    cases d with
    | nil => simp [if_neg f2.nil, outF]
    | cons b t =>
      obtain ⟨g1, g2, g3, g4⟩ := f2.cons
      have sb' : sep? c b = true := by simpa using head
      rw [if_pos g1]
      have next : Seg x (following x (sepNum c) e j) j (noBlanks c t) := by
        rw [following, sepNum_256]
        cases hc : c with
        | none =>
          subst hc
          rw [if_pos (by rfl)]
          have := fieldStart_eq none (b :: t) (len' x) x e j f2 f2.fuel
          have e1 : noBlanks none (b :: t) = noBlanks none t := by simp [noBlanks, sb']
          rwa [e1] at this
        | some d =>
          rw [if_neg (by simp)]
          have : noBlanks (some d) t = t := by simp [noBlanks]
          rw [this]; exact g3
      have nl := noBlanks_le c t
      simp only [List.length_cons] at len
      have m1 : (m + 1).toNat = m.toNat + 1 := by rw [add_nat _ _ (by simp; omega)]; rfl
      rw [ih (noBlanks c t) _ (m + 1) _ next (by omega) (by omega), m1]
      simp
theorem rest_eq {x i j l} (c : Option UInt8) (sb : UInt8) (s f : UInt64) (hs : s.toUInt8 = sb) (h : Seg x i j l) (hf : 1 ≤ f.toNat) (hl : l.length < len' x) (o : List UInt8) :
    rest x (sepNum c) s i j f o = o ++ ((fieldsOf c l).eraseIdx (f.toNat - 1)).flatMap (sb :: ·) := by
  have h1 := fieldStart_eq c l _ x i j h h.fuel
  have nl := noBlanks_le c l
  rw [rest]
  generalize fieldStart (len' x) x (sepNum c) i j = p at h1 ⊢
  unfold fieldsOf
  by_cases q : noBlanks c l = []
  · rw [q] at h1; rw [if_neg h1.nil, if_pos q]; simp
  · rw [if_pos (h1.pos q), if_neg q]
    have := h.le
    rw [others_eq c sb s j f hs _ _ p 1 o h1 (by omega) (by simp; omega), outF_erase]
    simp only [UInt64.reduceToNat]
    by_cases w : f.toNat < 1
    · omega
    · rw [if_neg w]
/-- what the buffer of the program holds -/
def gbuf (cf : Conf) (epos : UInt64) : Buf := [sepNum cf.c, cf.f1.toUInt64, cf.f2.toUInt64, epos, if cf.a1 then 1 else 0, if cf.a2 then 1 else 0, if cf.pairs then 1 else 0] ++ enc cf.o
def okItem (it : Nat × Nat) : Prop := it.1 < 3 ∧ it.2 < 2 ^ 63 ∧ (it.1 ≠ 0 → 1 ≤ it.2)
structure Says (x : List UInt8) (cf : Conf) (epos : UInt64) : Prop where
  f1 : 1 ≤ cf.f1 ∧ cf.f1 < 2 ^ 63
  f2 : 1 ≤ cf.f2 ∧ cf.f2 < 2 ^ 63
  e : (epos = 0 ∧ cf.e = []) ∨ (epos ≠ 0 ∧ Seg x epos (argEnd (len' x) x epos) cf.e)
  o : ∀ it ∈ cf.o, okItem it
  few : cf.o.length < 2 ^ 32
  fit : cf.o.length < len' x
theorem natNum (k : Nat) (h : k < 2 ^ 63) : (k.toUInt64).toNat = k := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
theorem outByte_eq (cf : Conf) (ep : UInt64) : (outSep (gbuf cf ep)).toUInt8 = outByte cf := by
  have g0 : bget (gbuf cf ep) 0 = sepNum cf.c := rfl
  rw [outSep, g0, sepNum_256, outByte]
  cases cf.c with
  | none => rfl
  | some d => simp [sepNum]
theorem shown_eq {x cf ep} (s : Says x cf ep) {p q v} (h : Seg x p q v) (o : List UInt8) : shown x p q ep o = o ++ if v = [] then cf.e else v := by
  rw [shown]
  by_cases w : v = []
  · subst w
    rw [if_neg h.nil, if_pos rfl]
    rcases s.e with ⟨a, b⟩ | ⟨a, b⟩
    · rw [if_pos (by simpa using a), b]; simp
    · rw [if_neg (by simpa using a), copy_all b]
  · rw [if_pos (h.pos w), copy_all h, if_neg w]
def itemValue (cf : Conf) (a b k : List UInt8) (it : Nat × Nat) : List UInt8 :=
  let v := if it.1 = 0 then k else if it.1 = 1 then fieldOf cf.c it.2 a else fieldOf cf.c it.2 b
  if v = [] then cf.e else v
theorem intercalate_cons (sb : UInt8) (v : List UInt8) (t : List (List UInt8)) : [sb].intercalate (v :: t) = v ++ t.flatMap (sb :: ·) := by
  induction t generalizing v with
  | nil => simp [List.intercalate]
  | cons w t ih =>
    have e : [sb].intercalate (v :: w :: t) = v ++ sb :: [sb].intercalate (w :: t) := by simp [List.intercalate, List.intersperse]
    rw [e, ih]; simp
theorem listed_eq {x cf ep} (s : Says x cf ep) {i j a k l b p q key} (ha : Seg x i j a) (hb : Seg x k l b) (hk : Seg x p q key) (its : List (Nat × Nat)) :
    ∀ (n : Nat) (pre : List (Nat × Nat)) (h : UInt64) (o : List UInt8), cf.o = pre ++ its → h.toNat = 7 + 2 * pre.length → its.length < n →
    listed n x h i j k l p q (gbuf cf ep) o = o ++ if pre = [] then [outByte cf].intercalate (its.map (itemValue cf a b key)) else its.flatMap (fun it => outByte cf :: itemValue cf a b key it) := by
  have few := s.few
  induction its with
  | nil =>
    intro n pre h o hp hh hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have len : (gbuf cf ep).length = 7 + 2 * cf.o.length := by
      have : ∀ l : List (Nat × Nat), (enc l).length = 2 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons y l ih => simp [enc] at ih ⊢; omega
      simp [gbuf, this]; omega
    have sz : (bsize (gbuf cf ep)).toNat = 7 + 2 * cf.o.length := by rw [size_at _ (by omega), len]
    have pl : cf.o.length = pre.length := by rw [hp]; simp
    rw [listed, if_neg (by rw [lt64, sz, hh]; omega)]
    split <;> simp [List.intercalate]
  | cons it its ih =>
    intro n pre h o hp hh hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have enc_len : ∀ l : List (Nat × Nat), (enc l).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons y l ih => simp [enc] at ih ⊢; omega
    have len : (gbuf cf ep).length = 7 + 2 * cf.o.length := by simp [gbuf, enc_len]; omega
    have sz : (bsize (gbuf cf ep)).toNat = 7 + 2 * cf.o.length := by rw [size_at _ (by omega), len]
    have ol : cf.o.length = pre.length + its.length + 1 := by rw [hp]; simp; omega
    have split : gbuf cf ep = ([sepNum cf.c, cf.f1.toUInt64, cf.f2.toUInt64, ep, if cf.a1 then 1 else 0, if cf.a2 then 1 else 0, if cf.pairs then 1 else 0] ++ enc pre)
        ++ it.1.toUInt64 :: it.2.toUInt64 :: enc its := by
      rw [gbuf, hp]; simp [enc]
    have h1 : (h + 1).toNat = 7 + 2 * pre.length + 1 := by rw [add_nat _ _ (by simp [hh]; omega), hh]; rfl
    have gw : bget (gbuf cf ep) h = it.1.toUInt64 := bget_at _ _ _ split (by rw [hh]; simp [enc_len]; omega)
    have gm : bget (gbuf cf ep) (h + 1) = it.2.toUInt64 := bget_at
      (([sepNum cf.c, cf.f1.toUInt64, cf.f2.toUInt64, ep, if cf.a1 then 1 else 0, if cf.a2 then 1 else 0, if cf.pairs then 1 else 0] ++ enc pre) ++ [it.1.toUInt64]) _ (enc its)
      (by rw [split]; simp) (by rw [h1]; simp [enc_len]; omega)
    have ok := s.o it (by rw [hp]; simp)
    obtain ⟨o1, o2, o3⟩ := ok
    have n1 : (it.1.toUInt64).toNat = it.1 := natNum _ (by omega)
    have n2 : (it.2.toUInt64).toNat = it.2 := natNum _ o2
    have w0 : (it.1.toUInt64 == 0) = decide (it.1 = 0) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, n1]; rfl
    have w1 : (it.1.toUInt64 == 1) = decide (it.1 = 1) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, n1]; rfl
    have g0 : bget (gbuf cf ep) 0 = sepNum cf.c := rfl
    have g3 : bget (gbuf cf ep) 3 = ep := rfl
    -- the value of the item
    have val : ∃ a' b' : UInt64, (if (it.1.toUInt64 == 0) = true then p else if (it.1.toUInt64 == 1) = true then fieldAt x (sepNum cf.c) i j it.2.toUInt64 else fieldAt x (sepNum cf.c) k l it.2.toUInt64) = a' ∧
        (if (it.1.toUInt64 == 0) = true then q else if (it.1.toUInt64 == 1) = true then fieldEnd (len' x) x (sepNum cf.c) a' j else fieldEnd (len' x) x (sepNum cf.c) a' l) = b' ∧
        Seg x a' b' (if it.1 = 0 then key else if it.1 = 1 then fieldOf cf.c it.2 a else fieldOf cf.c it.2 b) := by
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [w0, w1]
      by_cases z : it.1 = 0
      · simpa [z] using hk
      have m1 : 1 ≤ (it.2.toUInt64).toNat := by rw [n2]; exact o3 z
      by_cases z1 : it.1 = 1
      · have := fieldAt_eq cf.c ha _ m1
        rw [n2] at this; simpa [z, z1] using this
      · have := fieldAt_eq cf.c hb _ m1
        rw [n2] at this; simpa [z, z1] using this
    obtain ⟨a', b', va, vb, vs⟩ := val
    have h2 : (h + 2).toNat = 7 + 2 * (pre ++ [it]).length := by rw [add_nat _ _ (by simp [hh]; omega), hh]; simp; omega
    have h7 : (h == 7) = decide (pre = []) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hh, UInt64.reduceToNat]
      rw [← List.length_eq_zero_iff]; omega
    rw [listed, if_pos (by rw [lt64, sz, hh]; omega)]
    simp only [gw, gm, g0, g3, va, vb]
    rw [shown_eq s vs, ih n (pre ++ [it]) (h + 2) _ (by rw [hp]; simp) h2 (by simpa using hn), if_neg (show pre ++ [it] ≠ [] by simp), h7]
    simp only [decide_eq_true_eq, List.map_cons, List.flatMap_cons, itemValue]
    by_cases z : pre = []
    · rw [if_pos z, if_pos z, intercalate_cons]; simp [List.flatMap_map, itemValue]
    · rw [if_neg z, if_neg z]; simp [put, outByte_eq]
theorem row_eq {x cf ep} (s : Says x cf ep) {i j a k l b p q key} (ha : Seg x i j a) (hb : Seg x k l b) (hk : Seg x p q key) (la : a.length < len' x) (lb : b.length < len' x) (o : List UInt8) :
    row x i j k l p q (gbuf cf ep) o = o ++ outLine cf a b key := by
  have few := s.few
  have enc_len : ∀ l : List (Nat × Nat), (enc l).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons y l ih => simp [enc] at ih ⊢; omega
  have len : (gbuf cf ep).length = 7 + 2 * cf.o.length := by simp [gbuf, enc_len]; omega
  have sz : (bsize (gbuf cf ep)).toNat = 7 + 2 * cf.o.length := by rw [size_at _ (by omega), len]
  have c7 : (bsize (gbuf cf ep) == 7) = decide (cf.o = []) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, sz, UInt64.reduceToNat]
    rw [← List.length_eq_zero_iff]; omega
  have g0 : bget (gbuf cf ep) 0 = sepNum cf.c := rfl
  have g1 : bget (gbuf cf ep) 1 = cf.f1.toUInt64 := rfl
  have g2 : bget (gbuf cf ep) 2 = cf.f2.toUInt64 := rfl
  have n1 : (cf.f1.toUInt64).toNat = cf.f1 := natNum _ s.f1.2
  have n2 : (cf.f2.toUInt64).toNat = cf.f2 := natNum _ s.f2.2
  rw [row, outLine, c7]
  by_cases z : cf.o = []
  · simp only [z, decide_true, if_true, g0, g1, g2]
    rw [copy_all hk, rest_eq cf.c (outByte cf) _ _ (outByte_eq cf ep) ha (by rw [n1]; exact s.f1.1) la, rest_eq cf.c (outByte cf) _ _ (outByte_eq cf ep) hb (by rw [n2]; exact s.f2.1) lb, n1, n2]
    simp [put]
  · simp only [z, decide_false, Bool.false_eq_true, if_false]
    rw [listed_eq s ha hb hk cf.o (len' x) [] 7 o rfl rfl s.fit]
    simp only [if_true, put_eq]; rw [List.append_assoc]; rfl
/-- every line of a text is short enough -/
def Short (x r : List UInt8) : Prop := r.length < len' x
theorem line_parts {x i e l} (h : Seg x i e l) (hl : l ≠ []) (hs : Short x l) :
    ∃ a r, lines l = a :: lines r ∧ r.length < l.length ∧ Seg x i (lineEnd (len' x) x i e) a ∧ Seg x (nextLine (lineEnd (len' x) x i e) e) e r ∧ Short x a ∧ Short x r := by
  obtain ⟨a, r, g1, _, g3, g4, g5, g6⟩ := line_step h hl
  have : a.length ≤ l.length := by
    rcases g6 with ⟨rfl, _⟩ | q
    · exact Nat.le_refl _
    · rw [q]; simp
  unfold Short at hs ⊢
  exact ⟨a, r, g1, g3, g4, g5, by omega, by omega⟩
theorem nil_short {x : List UInt8} (h : Short x l) : ([] : List UInt8).length < len' x := by unfold Short at h; simp; omega
theorem gb {cf ep} : bget (gbuf cf ep) 0 = sepNum cf.c ∧ bget (gbuf cf ep) 1 = cf.f1.toUInt64 ∧ bget (gbuf cf ep) 2 = cf.f2.toUInt64 ∧
    bget (gbuf cf ep) 4 = (if cf.a1 then 1 else 0) ∧ bget (gbuf cf ep) 5 = (if cf.a2 then 1 else 0) ∧ bget (gbuf cf ep) 6 = (if cf.pairs then 1 else 0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- the join field of a line in the block -/
theorem key_at {x i j a} (c : Option UInt8) (h : Seg x i j a) (f : Nat) (hf : 1 ≤ f ∧ f < 2 ^ 63) :
    Seg x (fieldAt x (sepNum c) i j f.toUInt64) (fieldEnd (len' x) x (sepNum c) (fieldAt x (sepNum c) i j f.toUInt64) j) (fieldOf c f a) := by
  have n := natNum f hf.2
  have := fieldAt_eq c h f.toUInt64 (by rw [n]; exact hf.1)
  rwa [n] at this
theorem pairs_eq {x cf ep} (s : Says x cf ep) {i j a p q key} (ha : Seg x i j a) (hk : Seg x p q key) (la : Short x a) (f : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (k : UInt64) (o : List UInt8), Seg x k f l → l.length ≤ n → Short x l →
      pairs n x i j p q k f (gbuf cf ep) o = o ++ ((lines l).filter fun b => key = fieldOf cf.c cf.f2 b).flatMap (fun b => outLine cf a b key) := by
  induction l using byLines with
  | nil => intro n k o h _ _; cases n <;> simp [pairs, h.nil, lines_nil]
  | more l hl ih =>
    intro n k o h hn hs
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) hn))
    obtain ⟨b, l', g1, g3, g4, g5, sb, sl⟩ := line_parts h hl hs
    have kb := key_at cf.c g4 cf.f2 s.f2
    have ih := fun o => ih l' g3 n _ o g5 (by omega) sl
    rw [pairs, if_neg (by simp [h.pos hl])]
    simp only [g1]
    by_cases r : key = fieldOf cf.c cf.f2 b
    · rw [List.filter_cons, if_pos (show decide (key = fieldOf cf.c cf.f2 b) = true by simpa using r)]
      have sm : same (len' x) x p q (fieldAt x (bget (gbuf cf ep) 0) k (lineEnd (len' x) x k f) (bget (gbuf cf ep) 2)) (fieldEnd (len' x) x (bget (gbuf cf ep) 0) (fieldAt x (bget (gbuf cf ep) 0) k (lineEnd (len' x) x k f) (bget (gbuf cf ep) 2)) (lineEnd (len' x) x k f)) = 1 := by
        rw [gb.1, gb.2.2.1, same_seg hk kb, if_pos r]
      simp only [sm, beq_self_eq_true, if_true]
      rw [row_eq s ha g4 hk la sb, ih]; simp
    · rw [List.filter_cons, if_neg (show ¬ decide (key = fieldOf cf.c cf.f2 b) = true by simpa using r)]
      have sm : same (len' x) x p q (fieldAt x (bget (gbuf cf ep) 0) k (lineEnd (len' x) x k f) (bget (gbuf cf ep) 2)) (fieldEnd (len' x) x (bget (gbuf cf ep) 0) (fieldAt x (bget (gbuf cf ep) 0) k (lineEnd (len' x) x k f) (bget (gbuf cf ep) 2)) (lineEnd (len' x) x k f)) = 0 := by
        rw [gb.1, gb.2.2.1, same_seg hk kb, if_neg r]
      simp only [sm, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false]
      exact ih o
theorem found_eq {x} (c : Option UInt8) {p q key} (hk : Seg x p q key) (m : Nat) (hm : 1 ≤ m ∧ m < 2 ^ 63) (f : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (k : UInt64), Seg x k f l → l.length ≤ n →
      found n x (sepNum c) m.toUInt64 p q k f = if (lines l).filter (fun b => key = fieldOf c m b) = [] then 0 else 1 := by
  induction l using byLines with
  | nil => intro n k h _; cases n <;> simp [found, h.nil, lines_nil]
  | more l hl ih =>
    intro n k h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) hn))
    obtain ⟨b, l', g1, _, g3, g4, g5, _⟩ := line_step h hl
    have kb := key_at c g4 m hm
    rw [found, if_neg (by simp [h.pos hl])]
    simp only [g1]
    by_cases r : key = fieldOf c m b
    · rw [List.filter_cons, if_pos (show decide (key = fieldOf c m b) = true by simpa using r), same_seg hk kb, if_pos r]
      simp
    · rw [List.filter_cons, if_neg (show ¬ decide (key = fieldOf c m b) = true by simpa using r)]
      simp only [same_seg hk kb, if_neg r, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false]
      exact ih l' g3 n _ g5 (by omega)
/-- has the line `a` of one file no partner in the lines `t` of the other -/
def noPartner (c : Option UInt8) (m w : Nat) (t : List (List UInt8)) (a : List UInt8) : Bool := decide (t.filter (fun b => fieldOf c m a = fieldOf c w b) = [])
theorem lone_eq {x} (c : Option UInt8) {k f t} (ht : Seg x k f t) (m w : Nat) (hm : 1 ≤ m ∧ m < 2 ^ 63) (hw : 1 ≤ w ∧ w < 2 ^ 63) (e : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (i : UInt64), Seg x i e l → l.length ≤ n → Short x l → ∃ l', Seg x (lone n x (sepNum c) i e m.toUInt64 k f w.toUInt64) e l' ∧ l'.length ≤ l.length ∧ Short x l' ∧
      lines l' = (lines l).dropWhile fun a => !noPartner c m w (lines t) a := by
  induction l using byLines with
  | nil =>
    intro n i h _ hs
    have : lone n x (sepNum c) i e m.toUInt64 k f w.toUInt64 = i := by cases n <;> simp [lone, h.nil]
    exact ⟨[], by rw [this]; exact h, Nat.le_refl _, hs, by simp [lines_nil]⟩
  | more l hl ih =>
    intro n i h hn hs
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 hl) hn))
    obtain ⟨a, r, g1, g3, g4, g5, _, sr⟩ := line_parts h hl hs
    have ka := key_at c g4 m hm
    have fd := found_eq c ka w hw f t (len' x) k ht ht.fuel
    rw [lone, if_neg (by simp [h.pos hl])]
    simp only [fd, g1]
    by_cases q : (lines t).filter (fun b => fieldOf c m a = fieldOf c w b) = []
    · refine ⟨l, ?_, Nat.le_refl _, hs, ?_⟩
      · rw [if_pos (by simp [q])]; exact h
      · rw [g1, List.dropWhile_cons, if_neg (by simp [noPartner, q])]
    · obtain ⟨l', a1, a2, a4, a3⟩ := ih r g3 n _ g5 (by omega) sr
      refine ⟨l', ?_, by omega, a4, ?_⟩
      · rw [if_neg (by simp [q])]; exact a1
      · rw [List.dropWhile_cons, if_pos (by simp [noPartner, q])]; exact a3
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
theorem lone2_eq (cf : Conf) (s t : List (List UInt8)) : lone2 cf s t = if cf.a2 then t.filter (noPartner cf.c cf.f2 cf.f1 s) else [] := rfl
/-- the next line of file 2 that is written alone: there is none, or it is the first of those that are left -/
theorem next2 {x cf ep} (s : Says x cf ep) {a f e k l r} (hr : Seg x k e r) (sr : Short x r) (ha : Seg x a f l) :
    ∀ h, h = (if (bget (gbuf cf ep) 5 == 1) = true then lone (len' x) x (sepNum cf.c) k e (bget (gbuf cf ep) 2) a f (bget (gbuf cf ep) 1) else e) →
    ∃ r', Seg x h e r' ∧ r'.length ≤ r.length ∧ Short x r' ∧ lone2 cf (lines l) (lines r') = lone2 cf (lines l) (lines r) ∧
      ((r' = [] ∧ lone2 cf (lines l) (lines r) = []) ∨
       ∃ b r2, r' ≠ [] ∧ lines r' = b :: lines r2 ∧ r2.length < r'.length ∧ Short x b ∧ Short x r2 ∧ Seg x h (lineEnd (len' x) x h e) b ∧ Seg x (after x h e) e r2 ∧
         lone2 cf (lines l) (lines r) = b :: lone2 cf (lines l) (lines r2)) := by
  intro h hh
  rw [gb.2.2.2.2.1, gb.2.1, gb.2.2.1, bit] at hh
  simp only [lone2_eq]
  cases q : cf.a2
  · rw [q] at hh; simp only [Bool.false_eq_true, if_false] at hh ⊢
    subst hh
    have z : Seg x h h [] := Seg.none hr.1 hr.le.2.1
    exact ⟨[], z, Nat.zero_le _, by have := nil_short sr; simpa [Short] using this, trivial, .inl ⟨rfl, trivial⟩⟩
  · rw [q] at hh; simp only [if_true] at hh ⊢
    obtain ⟨r', h1, h2, h4, h3⟩ := lone_eq cf.c ha cf.f2 cf.f1 s.f2 s.f1 e r (len' x) k hr hr.fuel sr
    rw [← hh] at h1
    have fl : (lines r').filter (noPartner cf.c cf.f2 cf.f1 (lines l)) = (lines r).filter (noPartner cf.c cf.f2 cf.f1 (lines l)) := by
      rw [h3]; exact filter_dropped _ _
    refine ⟨r', h1, h2, h4, fl, ?_⟩
    by_cases w : r' = []
    · exact .inl ⟨w, by rw [← fl, w]; rfl⟩
    · obtain ⟨b, r2, g1, g3, g4, g5, sb, s2⟩ := line_parts h1 w h4
      have pb := dropped_head (noPartner cf.c cf.f2 cf.f1 (lines l)) (lines r) (h3.symm.trans g1)
      refine .inr ⟨b, r2, w, g1, g3, sb, s2, g4, g5, ?_⟩
      rw [← fl, g1, List.filter_cons, if_pos pb]
theorem sooner_eq {x cf ep} (s : Says x cf ep) {i e a h f b} (ha : Seg x i (lineEnd (len' x) x i e) a) (hb : Seg x h (lineEnd (len' x) x h f) b) :
    sooner x i e h f (gbuf cf ep) = if fieldOf cf.c cf.f2 b < fieldOf cf.c cf.f1 a then 1 else 0 := by
  have k1 := key_at cf.c ha cf.f1 s.f1
  have k2 := key_at cf.c hb cf.f2 s.f2
  simp only [sooner, gb.1, gb.2.1, gb.2.2.1, order_seg k2 k1]
  by_cases q : fieldOf cf.c cf.f2 b = fieldOf cf.c cf.f1 a
  · simp [q, List.lt_irrefl]
  · by_cases w : fieldOf cf.c cf.f2 b < fieldOf cf.c cf.f1 a <;> simp [q, w]
theorem go_eq {x cf ep} (sy : Says x cf ep) {a e L b f R} (hL : Seg x a e L) (hR : Seg x b f R) (sR : Short x R) (n : Nat) : ∀ (i k : UInt64) (l r o : List UInt8), Seg x i e l → Seg x k f r → Short x l → Short x r → l.length + r.length ≤ n →
    go n x a i e b k f (gbuf cf ep) o = o ++ (List.merge ((lines l).map (item1 cf (lines R))) ((lone2 cf (lines L) (lines r)).map (item2 cf)) fun u v => decide (¬ v.1 < u.1)).flatMap (·.2) := by
  induction n with
  | zero =>
    intro i k l r o h h' _ _ hn
    have h1 : l = [] := List.eq_nil_of_length_eq_zero (by omega); have h2 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2; simp [go, lone2, lines_nil]
  | succ n ih =>
    intro i k l r o h h' sl sr hn
    rw [go]
    simp only [gb.1]
    obtain ⟨r', n1, n2, n3, n4, cases2⟩ := next2 sy h' sr hL _ rfl
    generalize (if (bget (gbuf cf ep) 5 == 1) = true then lone (len' x) x (sepNum cf.c) k f (bget (gbuf cf ep) 2) a e (bget (gbuf cf ep) 1) else f) = hh at n1 cases2 ⊢
    -- the next line of file 2 alone, if it comes first
    have second : ∀ bb r2, r' ≠ [] → r2.length < r'.length → Short x bb → Short x r2 → Seg x hh (lineEnd (len' x) x hh f) bb → Seg x (after x hh f) f r2 →
        lone2 cf (lines L) (lines r) = bb :: lone2 cf (lines L) (lines r2) →
        (∀ o, row x hh hh hh (lineEnd (len' x) x hh f) (fieldAt x (sepNum cf.c) hh (lineEnd (len' x) x hh f) (bget (gbuf cf ep) 2))
            (fieldEnd (len' x) x (sepNum cf.c) (fieldAt x (sepNum cf.c) hh (lineEnd (len' x) x hh f) (bget (gbuf cf ep) 2)) (lineEnd (len' x) x hh f)) (gbuf cf ep) o
          = o ++ (item2 cf bb).2) := by
      intro bb r2 _ _ sb _ g _ _ o
      have kb := key_at cf.c g cf.f2 sy.f2
      have z : Seg x hh hh [] := Seg.none g.1 (by have := g.le; omega)
      rw [gb.2.2.1]
      exact row_eq sy z g kb (nil_short sb) sb o
    by_cases lz : l = []
    · subst lz
      have ie : ¬ i < e := h.nil
      rcases cases2 with ⟨rz, u⟩ | ⟨bb, r2, w1, w2, w3, w4, w5, w6, w7, w8⟩
      · subst rz
        rw [if_neg (by simp [n1.nil]), if_neg ie, u]; simp [lines_nil]
      · rw [if_pos (by simp [n1.pos w1, ie]), second bb r2 w1 w3 w4 w5 w6 w7 w8]
        rw [ih i _ [] r2 _ h w7 sl w5 (by simp at hn ⊢; omega), w8]
        simp [lines_nil]
    · obtain ⟨aa, l2, g1, g3, g4, g5, sa, s2⟩ := line_parts h lz sl
      have ie := h.pos lz
      have ka := key_at cf.c g4 cf.f1 sy.f1
      have z : Seg x (lineEnd (len' x) x i e) (lineEnd (len' x) x i e) [] := Seg.none g4.1 g4.le.2.1
      -- the line of file 1 with its pairs, and alone if it has none
      have first : ∀ o, (if (bget (gbuf cf ep) 4 == 1 && found (len' x) x (sepNum cf.c) (bget (gbuf cf ep) 2) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1))
              (fieldEnd (len' x) x (sepNum cf.c) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1)) (lineEnd (len' x) x i e)) b f == 0) = true then
            row x i (lineEnd (len' x) x i e) (lineEnd (len' x) x i e) (lineEnd (len' x) x i e) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1))
              (fieldEnd (len' x) x (sepNum cf.c) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1)) (lineEnd (len' x) x i e)) (gbuf cf ep)
              (if (bget (gbuf cf ep) 6 == 1) = true then pairs (len' x) x i (lineEnd (len' x) x i e) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1))
                (fieldEnd (len' x) x (sepNum cf.c) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1)) (lineEnd (len' x) x i e)) b f (gbuf cf ep) o else o)
          else (if (bget (gbuf cf ep) 6 == 1) = true then pairs (len' x) x i (lineEnd (len' x) x i e) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1))
                (fieldEnd (len' x) x (sepNum cf.c) (fieldAt x (sepNum cf.c) i (lineEnd (len' x) x i e) (bget (gbuf cf ep) 1)) (lineEnd (len' x) x i e)) b f (gbuf cf ep) o else o))
          = o ++ (item1 cf (lines R) aa).2 := by
        intro o
        have pr := fun o => pairs_eq sy g4 ka sa f R (len' x) b o hR hR.fuel sR
        have fd := found_eq cf.c ka cf.f2 sy.f2 f R (len' x) b hR hR.fuel
        have w := fun o => row_eq sy g4 z ka sa (nil_short sa) o
        simp only [gb.2.1, gb.2.2.1, gb.2.2.2.1, gb.2.2.2.2.2, bit, pr, fd, w, item1, block1]
        by_cases q : (lines R).filter (fun d => fieldOf cf.c cf.f1 aa = fieldOf cf.c cf.f2 d) = []
        · cases cf.a1 <;> cases cf.pairs <;> simp [q]
        · cases cf.a1 <;> cases cf.pairs <;> simp [q]
      have take1 : ∀ o, go n x a (nextLine (lineEnd (len' x) x i e) e) e b hh f (gbuf cf ep) o = o ++ (List.merge ((lines l2).map (item1 cf (lines R))) ((lone2 cf (lines L) (lines r)).map (item2 cf)) fun u v => decide (¬ v.1 < u.1)).flatMap (·.2) := by
        intro o
        rw [ih _ hh l2 r' o g5 n1 s2 n3 (by omega), n4]
      rcases cases2 with ⟨rz, u⟩ | ⟨bb, r2, w1, w2, w3, w4, w5, w6, w7, w8⟩
      · subst rz
        rw [if_neg (by simp [n1.nil]), if_pos ie, first, take1, g1, u]
        simp
      · have so := sooner_eq sy (e := e) (f := f) g4 w6
        have key1 : (item1 cf (lines R) aa).1 = fieldOf cf.c cf.f1 aa := rfl
        have key2 : (item2 cf bb).1 = fieldOf cf.c cf.f2 bb := rfl
        have rhs : (List.merge ((lines l).map (item1 cf (lines R))) ((lone2 cf (lines L) (lines r)).map (item2 cf)) fun u v => decide (¬ v.1 < u.1))
            = if fieldOf cf.c cf.f2 bb < fieldOf cf.c cf.f1 aa then item2 cf bb :: List.merge ((lines l).map (item1 cf (lines R))) ((lone2 cf (lines L) (lines r2)).map (item2 cf)) (fun u v => decide (¬ v.1 < u.1))
              else item1 cf (lines R) aa :: List.merge ((lines l2).map (item1 cf (lines R))) ((lone2 cf (lines L) (lines r)).map (item2 cf)) (fun u v => decide (¬ v.1 < u.1)) := by
          rw [w8, g1, List.map_cons, List.map_cons, List.cons_merge_cons]
          simp only [key1, key2, decide_eq_true_eq]
          by_cases c : fieldOf cf.c cf.f2 bb < fieldOf cf.c cf.f1 aa
          · rw [if_neg (by simpa using c), if_pos c]
          · rw [if_pos c, if_neg c]
        by_cases c : fieldOf cf.c cf.f2 bb < fieldOf cf.c cf.f1 aa
        · rw [if_pos (by simp [n1.pos w1, so, c]), second bb r2 w1 w3 w4 w5 w6 w7 w8, ih i _ l r2 _ h w7 sl w5 (by omega), rhs, if_pos c]
          simp
        · rw [if_neg (by simp [ie, so, c]), if_pos ie, first, take1, rhs, if_neg c]
          simp
/-- what `-o` can say: the items are fields of file 1 or 2, or the join field, and there are no more than bytes -/
theorem parseList_ok (n : Nat) : ∀ (v : List UInt8) (its), v.length < n → parseList v = some its → (∀ it ∈ its, okItem it) ∧ its.length ≤ v.length := by
  induction n with
  | zero => intro v its h; omega
  | succ n ih =>
    intro v its hn h
    have one : ∀ (x : Nat × Nat) (r : List UInt8) (its), okItem x → r.length < n →
        (match r with | [] => some [x] | s :: r' => if s = 44 ∨ s = 32 ∨ s = 9 then (parseList r').map (x :: ·) else none) = some its → (∀ it ∈ its, okItem it) ∧ its.length ≤ r.length + 1 := by
      intro x r its ok hr h
      cases r with
      | nil => simp at h; subst h; simpa using ok
      | cons s r' =>
        simp only [] at h
        split at h
        · obtain ⟨t, t1, t2⟩ := Option.map_eq_some_iff.1 h
          subst t2
          simp only [List.length_cons] at hr ⊢
          obtain ⟨a, b⟩ := ih r' t (by omega) t1
          refine ⟨fun it m => ?_, by simp; omega⟩
          simp only [List.mem_cons] at m
          rcases m with m | m
          · rw [m]; exact ok
          · exact a it m
        · simp at h
    cases v with
    | nil => rw [parseList] at h; simp at h
    | cons c r =>
      simp only [List.length_cons] at hn ⊢
      rw [parseList.eq_def] at h
      simp only [] at h
      by_cases z : c = 48
      · rw [if_pos z] at h
        have ok0 : okItem (0, 0) := ⟨by decide, by decide, fun w => absurd rfl w⟩
        have := one (0, 0) r its ok0 (by omega) (by cases r <;> exact h)
        exact this
      rw [if_neg z] at h
      cases r with
      | nil => simp at h
      | cons d r1 =>
        simp only [] at h
        split at h
        case isFalse => simp at h
        case isTrue good =>
          obtain ⟨nn, _, _, v0⟩ := good
          have cap : ∀ (l : List UInt8) (k : Nat), k ≤ 1099511627776 → numOf k l ≤ 1099511627776 := by
            intro l; induction l with
            | nil => intro k h; exact h
            | cons y l ih => intro k _; exact ih _ (Nat.min_le_right _ _)
          have nat : c.toNat = 49 ∨ c.toNat = 50 := by rcases nn with h | h <;> simp [h]
          have okx : okItem (c.toNat - 48, numOf 0 (r1.takeWhile isDigit)) :=
            ⟨by simp only []; omega, Nat.lt_of_le_of_lt (cap _ 0 (by omega)) (by decide), fun _ => Nat.pos_of_ne_zero v0⟩
          have l1 : (r1.dropWhile isDigit).length ≤ r1.length := (List.dropWhile_suffix _).length_le
          simp only [List.length_cons] at hn ⊢
          have := one _ (r1.dropWhile isDigit) its okx (by omega) (by
            split at h <;> rename_i q <;> rw [q] <;> exact h)
          exact ⟨this.1, by omega⟩
theorem allLists_ok (l : List (UInt8 × List UInt8)) : ∀ its, allLists l = some its → (∀ it ∈ its, okItem it) ∧ its.length ≤ (l.map fun o => o.2.length).sum := by
  induction l with
  | nil => intro its h; simp [allLists] at h; subst h; simp
  | cons o l ih =>
    intro its h
    obtain ⟨c, a⟩ := o
    rw [allLists] at h
    simp only [List.map_cons, List.sum_cons]
    split at h
    · obtain ⟨x, x1, x2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, y1, y2⟩ := Option.map_eq_some_iff.1 x2
      subst y2
      have p := parseList_ok (a.length + 1) a x (by omega) x1
      have q := ih y y1
      refine ⟨fun it m => ?_, by simp; omega⟩
      rcases List.mem_append.1 m with m | m
      · exact p.1 it m
      · exact q.1 it m
    · have := ih its h; exact ⟨this.1, by omega⟩
/-- the values are not longer than the arguments -/
theorem values_short (n : Nat) : ∀ (cs : List UInt8) (as : List (List UInt8)) l ops, cs.length + (words as).length < n → options [] [116, 97, 118, 101, 111, 49, 50] cs as = some (l, ops) →
    (l.map fun o => o.2.length).sum ≤ cs.length + (words as).length := by
  have hw : ∀ (a : List UInt8) as, (words (a :: as)).length = a.length + 1 + (words as).length := by intro a as; simp [words]; omega
  induction n with
  | zero => intro cs as l ops h; omega
  | succ n ih =>
    intro cs as l ops hn h
    have hadd : ∀ (o : UInt8 × List UInt8) r l ops, add o r = some (l, ops) → ∃ l', r = some (l', ops) ∧ l = o :: l' := by
      intro o r l ops h; rcases r with _ | ⟨l', ops'⟩
      · simp [add] at h
      · simp only [add, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨l', by rw [h.2], h.1.symm⟩
    cases cs with
    | cons c cs =>
      rw [options_cons, if_neg (show c ∉ ([] : List UInt8) from List.not_mem_nil)] at h
      split at h
      case isFalse => simp at h
      split at h
      · obtain ⟨l', h1, rfl⟩ := hadd _ _ _ _ h
        have := ih [] as l' ops (by simp at hn ⊢; omega) h1
        simp at this ⊢; omega
      · cases as with
        | nil => simp at h
        | cons a as =>
          obtain ⟨l', h1, rfl⟩ := hadd _ _ _ _ h
          rw [hw] at hn ⊢
          have := ih [] as l' ops (by simp at hn ⊢; omega) h1
          simp at this ⊢; omega
    | nil =>
      cases as with
      | nil => simp only [options, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp
      | cons a as =>
        have stop : ∀ ops', some (([] : List (UInt8 × List UInt8)), ops') = some (l, ops) → (l.map fun o => o.2.length).sum ≤ ([] : List UInt8).length + (words (a :: as)).length := by
          intro ops' h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp
        by_cases q : a = [45, 45]
        · subst q; rw [options] at h; exact stop _ h
        cases a with
        | nil => simp only [options, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp
        | cons c0 a =>
          by_cases c45 : c0 = 45
          · subst c45
            cases a with
            | nil => simp only [options, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp
            | cons c a =>
              have : options [] [116, 97, 118, 101, 111, 49, 50] [] ((45 :: c :: a) :: as) = options [] [116, 97, 118, 101, 111, 49, 50] (c :: a) as := by
                rw [options]
                all_goals (intros; simp_all)
              rw [this] at h
              rw [hw] at hn ⊢
              have := ih (c :: a) as l ops (by simp at hn ⊢; omega) h
              simp at this ⊢; omega
          · have : options [] [116, 97, 118, 101, 111, 49, 50] [] ((c0 :: a) :: as) = some ([], (c0 :: a) :: as) := by
              rw [options]
              · intro w; injection w with w _; exact c45 w
              · intro _ _ w; injection w with w _; exact c45 w
            rw [this] at h; exact stop _ h
theorem join_correct : Correct m spec 2 := by
  intro args fs inp hf h
  obtain ⟨f, g, rfl⟩ : ∃ f g, fs = [f, g] := by
    match fs, hf with | [f, g], _ => exact ⟨f, g, rfl⟩
  have hb := (block_at h).1
  obtain ⟨p1, p2⟩ := two_files (block_at h).2.1
  have flen := (block_at h).2.1.le
  have count := h.count
  generalize block args [f, g] inp = x at *
  have hg := readOpts_eq (e := argsEnd x) (len' x) args 1 bnew (by decide) hb h.zero (by
    have w : ∀ l : List (List UInt8), l.length ≤ (words l).length := by
      intro l; induction l with
      | nil => simp
      | cons b l ih => simp [words] at ih ⊢; omega
    have := w args; have := hb.le; simp only [UInt64.reduceToNat] at this; unfold len'; omega)
  have args_short : (words args).length < len' x := by have := hb.le; simp only [UInt64.reduceToNat] at this; unfold len'; omega
  have hx : x.length < 2 ^ 32 := p1.1
  have short : Short x f ∧ Short x g := by
    have l := flen
    have : f.length + g.length + 8 ≤ (List.flatMap (fun f => size4 f.length ++ f) [f, g] ++ inp).length := by simp [size4]; omega
    unfold Short len'; omega
  rw [m, spec]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  generalize readOpts (len' x) x 1 (argsEnd x) bnew = y at *
  match ho : options [] [116, 97, 118, 101, 111, 49, 50] [] args with
  | none =>
    rw [ho] at hg; have hg : y.ops = 0 := hg
    have : ¬ argsEnd x = 0 := fun q => by have := hb.le; rw [q] at this; simp at this
    rw [if_pos (by rw [hg]; simpa using Ne.symm this)]; rfl
  | some (l, o :: ops) =>
    rw [ho] at hg
    have : y.ops ≠ argsEnd x := fun q => by simpa using (ops_end hg.2.1).1 q
    rw [if_pos (by simpa using this)]; rfl
  | some (l, []) =>
    rw [ho] at hg
    obtain ⟨_, g2, _, t, t1, t2⟩ := hg
    have ge : y.ops = argsEnd x := g2.nil_eq
    have tb : y.b = t := by rw [t1]; rfl
    have vals := values_short (len' x) [] args l [] (by simpa using args_short) ho
    have cnt := options_count [] [116, 97, 118, 101, 111, 49, 50] [] args l [] ho
    have ln : l.length < len' x := by simp at cnt; omega
    have tlen : t.length < 2 ^ 60 := by have := listed_len l t t2; have : len' x < 2 ^ 32 := hx; omega
    have pl : ∀ (q : UInt8), match valueOf q l with
        | none => placeOf (len' x) q.toUInt64 0 0 t = 0
        | some a => placeOf (len' x) q.toUInt64 0 0 t ≠ 0 ∧ 0 ∉ a ∧ ∃ j, Seg x (placeOf (len' x) q.toUInt64 0 0 t) j a ∧ rd x j = 0 := by
      intro q
      have := placeOf_eq (F := []) q List.not_mem_nil l (len' x) 0 0 [] t t2 rfl (by simpa using tlen) ln
      simpa using this
    have sc := scan_eq (F := []) List.not_mem_nil List.not_mem_nil l (len' x) 0 [] t false false false false false t2 rfl (by simpa using tlen) ln
    simp only [List.nil_append, Bool.false_or, show bits false false false false false = 0 from rfl] at sc
    rw [if_neg (by simp [ge]), tb]
    simp only [only]
    -- the separator
    have p116 := pl 116
    simp only [show UInt8.toUInt64 116 = 116 from rfl] at p116
    have sep : if has 116 l ∧ (valueOf 116 l).bind one? = none
        then (if placeOf (len' x) 116 0 0 t == 0 then 256 else if rd x (placeOf (len' x) 116 0 0 t) == 0 || rd x (placeOf (len' x) 116 0 0 t + 1) != 0 then 0 else rd x (placeOf (len' x) 116 0 0 t) : UInt64) = 0
        else (if placeOf (len' x) 116 0 0 t == 0 then 256 else if rd x (placeOf (len' x) 116 0 0 t) == 0 || rd x (placeOf (len' x) 116 0 0 t + 1) != 0 then 0 else rd x (placeOf (len' x) 116 0 0 t) : UInt64)
          = sepNum ((valueOf 116 l).bind one?) ∧ sepNum ((valueOf 116 l).bind one?) ≠ 0 := by
      cases hv : valueOf 116 l with
      | none => rw [hv] at p116; simp only [] at p116; simp [has, hv, p116, sepNum]
      | some a =>
        rw [hv] at p116; obtain ⟨n0, a0, j, sj, z⟩ := p116
        have h1 : has 116 l = true := by simp [has, hv]
        simp only [h1, true_and, Option.bind_some, if_neg (show ¬ (placeOf (len' x) 116 0 0 t == 0) = true by simpa using n0)]
        generalize placeOf (len' x) 116 0 0 t = pp at sj ⊢
        match a, sj, a0 with
        | [], sj, _ =>
          have : rd x pp = 0 := by cases sj.nil_eq; exact z
          simp [one?, this]
        | [w], sj, a0 =>
          obtain ⟨_, w1, w2, _⟩ := sj.cons
          have z1 : rd x (pp + 1) = 0 := by rw [show pp + 1 = j from w2.nil_eq]; exact z
          have nz : ¬ w = 0 := by simp at a0; exact Ne.symm a0
          simp [one?, w1, z1, zero8, nz, sepNum]
        | w :: v :: r, sj, a0 =>
          obtain ⟨_, _, w2, _⟩ := sj.cons
          have : v ≠ 0 := by simp at a0; exact Ne.symm a0.2.1
          simp [one?, w2.cons.2.1, zero8, this]
    -- the two join fields
    have num1 : ∀ (q : UInt8), (fieldNumber x (placeOf (len' x) q.toUInt64 0 0 t)).toNat = (numberOr 1 (valueOf q l)).getD 2199023255552 := by
      intro q
      have p := pl q
      rw [fieldNumber]
      cases hv : valueOf q l with
      | none => rw [hv] at p; simp only [] at p; rw [if_pos (by simpa using p)]; rfl
      | some a =>
        rw [hv] at p; obtain ⟨n0, a0, j, sj, z⟩ := p
        rw [if_neg (by simpa using n0), num_eq a0 sj z]; rfl
    have nt := fun q => numberTo_eq (t := fieldNumber x (placeOf (len' x) q 0 0 t)) (M := 1099511627776) (d := 1) (a := valueOf q.toUInt8 l)
    have n49 := numberTo_eq (t := fieldNumber x (placeOf (len' x) 49 0 0 t)) (M := 1099511627776) (d := 1) (a := valueOf 49 l) (by decide) (num1 49)
    have n50 := numberTo_eq (t := fieldNumber x (placeOf (len' x) 50 0 0 t)) (M := 1099511627776) (d := 1) (a := valueOf 50 l) (by decide) (num1 50)
    simp only [show UInt64.toNat 1099511627776 = 2 ^ 40 from rfl] at n49 n50
    rw [sc]
    -- what is wrong with -a and -v
    have bitsq : ∀ a b ha hv bad : Bool, (bits a b ha hv bad &&& 16 != 0) = bad ∧ (bits a b ha hv bad &&& 12 == 12) = (ha && hv) ∧
        bits a b ha hv bad &&& 1 = (if a then 1 else 0) ∧ (bits a b ha hv bad >>> 1) &&& 1 = (if b then 1 else 0) ∧ (if bits a b ha hv bad &&& 8 == 0 then 1 else 0 : UInt64) = (if !hv then 1 else 0) := by
      intro a b ha hv bad; cases a <;> cases b <;> cases ha <;> cases hv <;> cases bad <;> decide
    obtain ⟨b16, b12, b1, b2, b8⟩ := bitsq (namedIn 49 l) (namedIn 50 l) (letterIn 97 l) (letterIn 118 l) (badIn l)
    rw [b16, b12, b1, b2, b8, letterIn_has, letterIn_has]
    have badsame : (l.any fun o => (o.1 = 97 || o.1 = 118) && !oneTwo o.2) = badIn l := rfl
    have named : (fun k => l.any fun y => (y.1 = 97 || y.1 = 118) && y.2 = [k]) = fun k => namedIn k l := rfl
    simp only [badsame]
    by_cases c1 : has 116 l ∧ (valueOf 116 l).bind one? = none
    · rw [if_pos c1] at sep ⊢
      rw [if_pos (by rw [sep]; rfl)]; rfl
    rw [if_neg c1] at sep ⊢
    obtain ⟨s1, s2⟩ := sep
    rw [s1]
    have s0 : (sepNum ((valueOf 116 l).bind one?) == 0) = false := by simpa using s2
    simp only [s0, Bool.false_or]
    by_cases c2 : badIn l = true ∨ (has 97 l = true ∧ has 118 l = true)
    · rw [if_pos (show (badIn l = true ∨ (has 97 l = true ∧ has 118 l = true)) from c2)]
      rw [if_pos (by rcases c2 with w | ⟨w1, w2⟩ <;> simp [*])]; rfl
    rw [if_neg c2]
    have c2' : badIn l = false ∧ (has 97 l && has 118 l) = false := by
      rw [not_or] at c2
      have both : ∀ a b : Bool, ¬(a = true ∧ b = true) → (a && b) = false := by decide
      exact ⟨Bool.eq_false_iff.2 c2.1, both _ _ c2.2⟩
    simp only [c2'.1, c2'.2, Bool.false_or]
    rcases n49 with ⟨n49, a1, a2, af⟩ | ⟨n49, af⟩
    case inr => rw [n49]; simp only [af, Bool.true_or, if_true]; rfl
    rcases n50 with ⟨n50, d1, d2, df⟩ | ⟨n50, df⟩
    case inr => rw [n49, n50]; simp only []; rw [if_pos (by simp only [Bool.or_assoc, df, Bool.or_true])]; rfl
    rw [n49, n50]
    simp only [af, df, Bool.false_or, Bool.false_eq_true, if_false]
    generalize fieldNumber x (placeOf (len' x) 49 0 0 t) = one at a1 a2 ⊢
    generalize fieldNumber x (placeOf (len' x) 50 0 0 t) = two at d1 d2 ⊢
    have p101 := pl 101
    simp only [show UInt8.toUInt64 101 = 101 from rfl] at p101
    have estr : (placeOf (len' x) 101 0 0 t = 0 ∧ (valueOf 101 l).getD [] = []) ∨
        (placeOf (len' x) 101 0 0 t ≠ 0 ∧ Seg x (placeOf (len' x) 101 0 0 t) (argEnd (len' x) x (placeOf (len' x) 101 0 0 t)) ((valueOf 101 l).getD [])) := by
      cases hv : valueOf 101 l with
      | none => rw [hv] at p101; exact .inl ⟨p101, rfl⟩
      | some a =>
        rw [hv] at p101; obtain ⟨n0, a0, j, sj, z⟩ := p101
        exact .inr ⟨n0, by rw [argEnd_eq a a0 (len' x) x _ j sj z sj.fuel]; exact sj⟩
    generalize placeOf (len' x) 101 0 0 t = epos at *
    have gl : (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew (sepNum ((valueOf 116 l).bind one?))) one) two) epos) (if namedIn 49 l = true then 1 else 0))
        (if namedIn 50 l = true then 1 else 0)) (if (!has 118 l) = true then 1 else 0))
        = gbuf ⟨(valueOf 116 l).bind one?, one.toNat, two.toNat, (valueOf 101 l).getD [], namedIn 49 l, namedIn 50 l, !has 118 l, []⟩ epos := by
      have n : ∀ u : UInt64, u.toNat.toUInt64 = u := fun u => by simp
      simp only [gbuf, n, enc, List.flatMap_nil, List.append_nil]; rfl
    rw [gl]
    have ls := lists_eq (x := x) (F := []) List.not_mem_nil l (len' x) 0 [] t (gbuf ⟨(valueOf 116 l).bind one?, one.toNat, two.toNat, (valueOf 101 l).getD [], namedIn 49 l, namedIn 50 l, !has 118 l, []⟩ epos) t2 rfl (by simpa using tlen) ln
    simp only [List.nil_append] at ls
    cases al : allLists l with
    | none =>
      rw [al] at ls
      rw [if_pos (by rw [ls]; rfl)]; rfl
    | some its =>
      rw [al] at ls
      obtain ⟨z1, z2⟩ := ls
      obtain ⟨ok, small⟩ := allLists_ok l its al
      simp only [List.length_nil, Nat.zero_add] at vals
      have cf2 : (lists (len' x) x 0 t (gbuf ⟨(valueOf 116 l).bind one?, one.toNat, two.toNat, (valueOf 101 l).getD [], namedIn 49 l, namedIn 50 l, !has 118 l, []⟩ epos)).b
          = gbuf ⟨(valueOf 116 l).bind one?, one.toNat, two.toNat, (valueOf 101 l).getD [], namedIn 49 l, namedIn 50 l, !has 118 l, its⟩ epos := by
        rw [z2]; simp [gbuf, enc]
      rw [if_neg (by rw [z1]; decide), cf2]
      have sy : Says x ⟨(valueOf 116 l).bind one?, one.toNat, two.toNat, (valueOf 101 l).getD [], namedIn 49 l, namedIn 50 l, !has 118 l, its⟩ epos := by
        have : len' x < 2 ^ 32 := hx
        exact ⟨⟨a1, by simp only []; omega⟩, ⟨d1, by simp only []; omega⟩, estr, ok, by simp only []; omega, by simp only []; omega⟩
      have go := go_eq sy p1 p2 short.2 (len' x) _ _ f g (put [] 0) p1 p2 short.1 short.2 (two_fit p1 p2)
      rw [go]
      simp only [output, put_eq, named]
      rfl
