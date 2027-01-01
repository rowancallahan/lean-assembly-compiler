-- uses: Text Order Skip Num Slice Sort AllOpts
/-! `-k` and `-t`: the part of a line that is a key. -/
def isLetter (b : UInt8) : Bool := b = 100 || b = 102 || b = 105 || b = 110 || b = 98 || b = 114
def noOpts : Opts := ⟨false, false, false, false, false, false⟩
def addLetter (o : Opts) (b : UInt8) : Opts := ⟨o.d || b = 100, o.f || b = 102, o.i || b = 105, o.n || b = 110, o.b || b = 98, o.r || b = 114⟩
def lettersOf (l : List UInt8) : Opts := l.foldl addLetter noOpts
def eitherOf (a b : Opts) : Opts := ⟨a.d || b.d, a.f || b.f, a.i || b.i, a.n || b.n, a.b || b.b, a.r || b.r⟩
/-- a number as its digits say it; 2^40 for all above -/
def numFrom (v : Nat) (l : List UInt8) : Nat := l.foldl (fun v b => if 2 ^ 40 < v * 10 + (b.toNat - 48) then 2 ^ 40 else v * 10 + (b.toNat - 48)) v
/-- a keydef as written: `f1[.c1][letters][,f2[.c2][letters]]` -/
structure Raw where
  f1 : Nat
  c1 : Nat
  f2 : Nat
  c2 : Nat
  m1 : Opts
  m2 : Opts
/-- an optional `.number` in front of `r`: the digits (`none`: no point) and the rest -/
def dotted (r : List UInt8) : Option (List UInt8) × List UInt8 :=
  if r.head? = some 46 then (some (r.tail.takeWhile isDigitByte), r.tail.dropWhile isDigitByte) else (none, r)
/-- the text of `-k`, if it is a keydef: numbers of fields and first bytes are at least 1 -/
def parseKey (v : List UInt8) : Option Raw :=
  let d1 := v.takeWhile isDigitByte
  let p1 := dotted (v.dropWhile isDigitByte)
  let m1 := p1.2.takeWhile isLetter
  let r := p1.2.dropWhile isLetter
  let two := r.head? = some 44
  let s := if two then r.tail else r
  let d2 := if two then s.takeWhile isDigitByte else []
  let p2 := if two then dotted (s.dropWhile isDigitByte) else (none, s)
  let m2 := if two then p2.2.takeWhile isLetter else []
  let rest := if two then p2.2.dropWhile isLetter else p2.2
  if d1 ≠ [] ∧ numFrom 0 d1 ≠ 0 ∧ (∀ c, p1.1 = some c → c ≠ [] ∧ numFrom 0 c ≠ 0) ∧ (two → d2 ≠ [] ∧ numFrom 0 d2 ≠ 0) ∧ (∀ c, p2.1 = some c → c ≠ []) ∧ rest = [] then
    some ⟨numFrom 0 d1, match p1.1 with | some c => numFrom 0 c | none => 1, if two then numFrom 0 d2 else 0,
      match p2.1 with | some c => numFrom 0 c | none => 0, lettersOf m1, lettersOf m2⟩
  else none
/-- a key with letters of its own takes no option of the whole line -/
def resolve (g : Opts) (k : Raw) : KeyDef :=
  let own := eitherOf k.m1 k.m2
  if own = noOpts then ⟨k.f1, k.c1, k.f2, k.c2, g.b, g.b, { g with b := false }⟩
  else ⟨k.f1, k.c1, k.f2, k.c2, k.m1.b, k.m2.b, { own with b := false }⟩
/-- the text from `i` up to the 0 byte at `e` -/
def Str (x : List UInt8) (i e : UInt64) (l : List UInt8) : Prop := Seg x i e l ∧ rd x e = 0 ∧ 0 ∉ l
theorem Str.nil {x i e} (h : Str x i e []) : rd x i = 0 := by rw [h.1.nil_eq]; exact h.2.1
theorem Str.cons {x i e b l} (h : Str x i e (b :: l)) : rd x i = b.toUInt64 ∧ b ≠ 0 ∧ Str x (i + 1) e l := by
  obtain ⟨_, h2, h3, _⟩ := h.1.cons
  have z := h.2.2; simp at z
  exact ⟨h2, Ne.symm z.1, h3, h.2.1, z.2⟩
theorem Str.head {x i e l} (h : Str x i e l) (c : UInt8) (hc : c ≠ 0) : rd x i = c.toUInt64 ↔ l.head? = some c := by
  cases l with
  | nil => rw [h.nil]; simp; exact fun q => hc (UInt8.toNat_inj.1 (by simpa using (congrArg UInt64.toNat q).symm))
  | cons b l => rw [h.cons.1]; simp [u8c]
/-- a loop over a string that stops at the first byte without `p` -/
theorem span_eq (p : UInt8 → Bool) (p0 : p 0 = false) (w : Nat → UInt64 → UInt64) (z : ∀ i, w 0 i = i) (x : List UInt8)
    (st : ∀ n i (b : UInt8), rd x i = b.toUInt64 → w (n + 1) i = if p b then w n (i + 1) else i) (l : List UInt8) :
    ∀ (n : Nat) (i e : UInt64), Str x i e l → l.length ≤ n → Seg x i (w n i) (l.takeWhile p) ∧ Str x (w n i) e (l.dropWhile p) := by
  induction l with
  | nil =>
    intro n i e h _
    have : w n i = i := by
      cases n with
      | zero => exact z _
      | succ n => rw [st n i 0 (by rw [h.nil]; rfl), p0]; rfl
    rw [this]; exact ⟨Seg.none h.1.le.2.2 (by have := h.1.le; omega), h⟩
  | cons b l ih =>
    intro n i e h hn
    obtain ⟨g1, _, g3⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [st n i b g1]
      by_cases q : p b
      · rw [if_pos q, List.takeWhile_cons_of_pos q, List.dropWhile_cons_of_pos q]
        obtain ⟨k1, k2⟩ := ih n _ e g3 (by simpa using hn)
        have one : Seg x i (i + 1) [b] := by
          obtain ⟨_, _, _, h4⟩ := h.1.cons
          obtain ⟨j, j1, j2⟩ := (show Seg x i e ([b] ++ l) from h.1).append
          have : j = i + 1 := UInt64.toNat_inj.1 (by have := j1.le; simp at this; omega)
          rwa [this] at j1
        exact ⟨one.join k1, k2⟩
      · rw [if_neg q, List.takeWhile_cons_of_neg q, List.dropWhile_cons_of_neg q]
        exact ⟨Seg.none h.1.le.2.2 (by have := h.1.le; omega), h⟩
theorem numberEnd_eq {x i e l} (h : Str x i e l) : Seg x i (numberEnd (len' x) x i) (l.takeWhile isDigitByte) ∧ Str x (numberEnd (len' x) x i) e (l.dropWhile isDigitByte) :=
  span_eq isDigitByte rfl (fun n i => numberEnd n x i) (fun _ => rfl) x (fun n i b g => by simp only [numberEnd]; rw [g, digitByte_eq]) l _ i e h h.1.fuel
theorem letterBit_zero : ∀ b : UInt8, (letterBit b.toUInt64 != 0) = isLetter b := allBytes (by decide)
theorem lettersEnd_eq {x i e l} (h : Str x i e l) : Seg x i (lettersEnd (len' x) x i) (l.takeWhile isLetter) ∧ Str x (lettersEnd (len' x) x i) e (l.dropWhile isLetter) :=
  span_eq isLetter rfl (fun n i => lettersEnd n x i) (fun _ => rfl) x (fun n i b g => by simp only [lettersEnd]; rw [g, letterBit_zero]) l _ i e h h.1.fuel
theorem add_code (o : Opts) : ∀ b : UInt8, isLetter b → code o ||| letterBit b.toUInt64 = code (addLetter o b) := by
  rcases o with ⟨d, f, i, n, bb, r⟩
  cases d <;> cases f <;> cases i <;> cases n <;> cases bb <;> cases r <;> exact allBytes (by decide +kernel)
theorem letters_eq (x : List UInt8) (l : List UInt8) : ∀ (n : Nat) (i e : UInt64) (o : Opts), Str x i e l → l.length ≤ n → letters n x i (code o) = code ((l.takeWhile isLetter).foldl addLetter o) := by
  induction l with
  | nil =>
    intro n i e o h _
    cases n with
    | zero => rfl
    | succ n => rw [letters, h.nil]; rfl
  | cons b l ih =>
    intro n i e o h hn
    obtain ⟨g1, _, g3⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [letters, g1, letterBit_zero]
      by_cases q : isLetter b
      · rw [if_pos q, add_code o b q, ih n _ e _ g3 (by simpa using hn), List.takeWhile_cons_of_pos q, List.foldl_cons]
      · rw [if_neg q, List.takeWhile_cons_of_neg q]; rfl
theorem numberFrom_eq (x : List UInt8) (l : List UInt8) : ∀ (n : Nat) (i e v : UInt64), Str x i e l → l.length ≤ n → v.toNat ≤ 2 ^ 40 →
    (numberFrom n x i v).toNat = numFrom v.toNat (l.takeWhile isDigitByte) ∧ numFrom v.toNat (l.takeWhile isDigitByte) ≤ 2 ^ 40 := by
  induction l with
  | nil =>
    intro n i e v h _ hv
    have : numberFrom n x i v = v := by
      cases n with
      | zero => rfl
      | succ n => rw [numberFrom, h.nil]; rfl
    rw [this]; exact ⟨rfl, hv⟩
  | cons b l ih =>
    intro n i e v h hn hv
    obtain ⟨g1, _, g3⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [numberFrom, g1, digitByte_eq]
      by_cases q : isDigitByte b
      · have b48 : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
          simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at q; simpa using q
        have s : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        have e1 : (v * 10 + (b.toUInt64 - 48)).toNat = v.toNat * 10 + (b.toNat - 48) := by
          rw [UInt64.toNat_add, UInt64.toNat_mul, s]; simp only [UInt64.reduceToNat]; omega
        have e2 : (if 1099511627776 < v * 10 + (b.toUInt64 - 48) then 1099511627776 else v * 10 + (b.toUInt64 - 48)).toNat
            = if 2 ^ 40 < v.toNat * 10 + (b.toNat - 48) then 2 ^ 40 else v.toNat * 10 + (b.toNat - 48) := by
          have c : (1099511627776 < v * 10 + (b.toUInt64 - 48)) ↔ 2 ^ 40 < v.toNat * 10 + (b.toNat - 48) := by rw [lt64, e1]; rfl
          by_cases w : 2 ^ 40 < v.toNat * 10 + (b.toNat - 48)
          · rw [if_pos (c.2 w), if_pos w]; rfl
          · rw [if_neg (fun r => w (c.1 r)), if_neg w, e1]
        have := ih n _ e _ g3 (by simpa using hn) (by rw [e2]; split <;> omega)
        rw [e2] at this
        rw [if_pos q, List.takeWhile_cons_of_pos q]; exact this
      · rw [if_neg q, List.takeWhile_cons_of_neg q]; exact ⟨rfl, hv⟩

def Says (k : Key) (r : Raw) : Prop := k.f1.toNat = r.f1 ∧ k.c1.toNat = r.c1 ∧ k.f2.toNat = r.f2 ∧ k.c2.toNat = r.c2 ∧ k.m1 = code r.m1 ∧ k.m2 = code r.m2
theorem code_noOpts : code noOpts = 0 := by decide
theorem dot_eq {x a e r} (h : Str x a e r) :
    (rd x a = 46 ∧ ∃ c, (dotted r).1 = some c ∧ (numberFrom (len' x) x (a + 1) 0).toNat = numFrom 0 c ∧ (numberEnd (len' x) x (a + 1) = a + 1 ↔ c = []) ∧ Str x (numberEnd (len' x) x (a + 1)) e (dotted r).2) ∨
    (rd x a ≠ 46 ∧ dotted r = (none, r)) := by
  have hd : rd x a = 46 ↔ r.head? = some 46 := h.head 46 (by decide)
  by_cases q : rd x a = 46
  · refine .inl ⟨q, ?_⟩
    have q' := hd.1 q
    cases r with
    | nil => simp at q'
    | cons b r =>
      obtain ⟨_, _, g⟩ := h.cons
      obtain ⟨n1, n2⟩ := numberEnd_eq g
      have v := numberFrom_eq x r (len' x) _ e 0 g g.1.fuel (by simp)
      refine ⟨r.takeWhile isDigitByte, by rw [dotted, if_pos q']; rfl, v.1, n1.empty_iff', ?_⟩
      rw [dotted, if_pos q']; exact n2
  · exact .inr ⟨q, by rw [dotted, if_neg (fun c => q (hd.2 c))]⟩
theorem letters_str {x i e l} (h : Str x i e l) : letters (len' x) x i 0 = code (lettersOf (l.takeWhile isLetter)) := by
  have := letters_eq x l (len' x) i e noOpts h h.1.fuel
  rwa [code_noOpts] at this
theorem keyAt_eq {x p e v} (h : Str x p e v) : match parseKey v with
    | some r => (keyAt x p).ok = 1 ∧ Says (keyAt x p) r
    | none => (keyAt x p).ok = 0 := by
  obtain ⟨n1, n2⟩ := numberEnd_eq h
  have f1 := (numberFrom_eq x v (len' x) p e 0 h h.1.fuel (by simp)).1
  have ap : numberEnd (len' x) x p = p ↔ v.takeWhile isDigitByte = [] := n1.empty_iff'
  rw [keyAt]
  unfold parseKey
  simp only []
  generalize numberEnd (len' x) x p = a at n1 n2 ap ⊢
  generalize v.dropWhile isDigitByte = r1 at n2 ⊢
  simp only [UInt64.toNat_zero] at f1
  have nz : ∀ (u : UInt64) (k : Nat), u.toNat = k → (u = 0 ↔ k = 0) := fun u k h => by rw [← h, ← UInt64.toNat_inj]; rfl
  have nz1 := nz _ _ f1
  -- the part behind the first number
  have first : ∃ (dot c1 b : UInt64), (if rd x a == 46 then (1 : UInt64) else 0) = dot ∧ (if dot == 1 then numberEnd (len' x) x (a + 1) else a) = b ∧
      (if dot == 1 then numberFrom (len' x) x (a + 1) 0 else 1) = c1 ∧ Str x b e (dotted r1).2 ∧
      c1.toNat = (match (dotted r1).1 with | some c => numFrom 0 c | none => 1) ∧
      ((dot = 0 ∨ b ≠ a + 1 ∧ c1 ≠ 0) ↔ ∀ c, (dotted r1).1 = some c → c ≠ [] ∧ numFrom 0 c ≠ 0) := by
    rcases dot_eq n2 with ⟨q, c, dc, cv, ce, cs⟩ | ⟨q, dn⟩
    · refine ⟨1, _, _, by rw [q]; rfl, rfl, rfl, by simpa using cs, by rw [dc]; simpa using cv, ?_⟩
      simp only [beq_self_eq_true, if_true, dc, Option.some.injEq, forall_eq', show ¬ (1 : UInt64) = 0 by decide, false_or, ne_eq, ce, nz _ _ cv]
    · refine ⟨0, 1, a, by rw [if_neg (by simpa using q)], by simp, by simp, by rw [dn]; exact n2, by rw [dn]; rfl, by simp [dn]⟩
  obtain ⟨dot, c1, b, e1, e2, e3, bs, c1v, good1⟩ := first
  simp only [e1, e2, e3]
  generalize dotted r1 = p1 at bs c1v good1 ⊢
  rw [letters_str bs]
  obtain ⟨_, qs⟩ := lettersEnd_eq bs
  generalize lettersEnd (len' x) x b = q at qs ⊢
  generalize p1.2.dropWhile isLetter = r at qs ⊢
  generalize p1.2.takeWhile isLetter = m1
  have comma : rd x q = 44 ↔ r.head? = some 44 := qs.head 44 (by decide)
  by_cases two : r.head? = some 44
  · have q44 := comma.2 two
    cases r with
    | nil => simp at two
    | cons z s =>
      obtain ⟨_, _, ss⟩ := qs.cons
      obtain ⟨d2n, d2s⟩ := numberEnd_eq ss
      have f2 := (numberFrom_eq x s (len' x) _ e 0 ss ss.1.fuel (by simp)).1
      have cq : numberEnd (len' x) x (q + 1) = q + 1 ↔ s.takeWhile isDigitByte = [] := d2n.empty_iff'
      simp only [UInt64.toNat_zero] at f2
      simp only [show (if rd x q == 44 then (1 : UInt64) else 0) = 1 by rw [q44]; rfl, two, if_true, beq_self_eq_true, Bool.true_and, List.tail_cons]
      generalize numberEnd (len' x) x (q + 1) = c at d2n d2s cq ⊢
      generalize s.dropWhile isDigitByte = r2 at d2s ⊢
      have nz2 := nz _ _ f2
      have second : ∃ (dot2 c2 d : UInt64), (if rd x c == 46 then (1 : UInt64) else 0) = dot2 ∧ (if dot2 == 1 then numberEnd (len' x) x (c + 1) else c) = d ∧
          (if dot2 == 1 then numberFrom (len' x) x (c + 1) 0 else 0) = c2 ∧ Str x d e (dotted r2).2 ∧
          c2.toNat = (match (dotted r2).1 with | some c => numFrom 0 c | none => 0) ∧
          ((dot2 = 0 ∨ d ≠ c + 1) ↔ ∀ y, (dotted r2).1 = some y → y ≠ []) := by
        rcases dot_eq d2s with ⟨w, y, dc, cv, ce, cs⟩ | ⟨w, dn⟩
        · refine ⟨1, _, _, by rw [w]; rfl, rfl, rfl, by simpa using cs, by rw [dc]; simpa using cv, ?_⟩
          simp only [beq_self_eq_true, if_true, dc, Option.some.injEq, forall_eq', show ¬ (1 : UInt64) = 0 by decide, false_or, ne_eq, ce]
        · refine ⟨0, 0, c, by rw [if_neg (by simpa using w)], by simp, by simp, by rw [dn]; exact d2s, by rw [dn]; rfl, by simp [dn]⟩
      obtain ⟨dot2, c2, d, g1, g2, g3, ds, c2v, good2⟩ := second
      simp only [g1, g2, g3]
      generalize dotted r2 = p2 at ds c2v good2 ⊢
      rw [letters_str ds]
      obtain ⟨_, zs⟩ := lettersEnd_eq ds
      generalize lettersEnd (len' x) x d = z at zs ⊢
      generalize p2.2.dropWhile isLetter = rest at zs ⊢
      generalize p2.2.takeWhile isLetter = m2
      have zz : rd x z = 0 ↔ rest = [] := by
        cases rest with
        | nil => simp [zs.nil]
        | cons y rest =>
          obtain ⟨y1, y2, _⟩ := zs.cons
          rw [y1]; simp; exact fun w => y2 (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat w))
      have cond : ((a != p && numberFrom (len' x) x p 0 != 0 && (dot == 0 || b != a + 1 && c1 != 0) && (false || c != q + 1 && numberFrom (len' x) x (q + 1) 0 != 0) && (dot2 == 0 || d != c + 1) && rd x z == 0) = true) ↔
          (v.takeWhile isDigitByte ≠ [] ∧ numFrom 0 (v.takeWhile isDigitByte) ≠ 0 ∧ (∀ c, p1.1 = some c → c ≠ [] ∧ numFrom 0 c ≠ 0) ∧ (True → s.takeWhile isDigitByte ≠ [] ∧ numFrom 0 (s.takeWhile isDigitByte) ≠ 0) ∧ (∀ c, p2.1 = some c → c ≠ []) ∧ rest = []) := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.false_eq_true, false_or, true_implies, ne_eq, ap, nz1, nz2, cq, zz]
        simp only [ne_eq] at good1 good2
        rw [good1, good2]
        simp only [and_assoc]
      have one : (1 : UInt64) == 0 ↔ False := by decide
      simp only [show ((1 : UInt64) == 0) = false from rfl]
      by_cases w : (a != p && numberFrom (len' x) x p 0 != 0 && (dot == 0 || b != a + 1 && c1 != 0) && (false || c != q + 1 && numberFrom (len' x) x (q + 1) 0 != 0) && (dot2 == 0 || d != c + 1) && rd x z == 0) = true
      · rw [if_pos (cond.1 w), if_pos w]
        exact ⟨rfl, f1, c1v, f2, c2v, rfl, rfl⟩
      · rw [if_neg (fun k => w (cond.2 k)), if_neg w]
  · have q44 : rd x q ≠ 44 := fun w => two (comma.1 w)
    simp only [show (if rd x q == 44 then (1 : UInt64) else 0) = 0 by rw [if_neg (by simpa using q44)], two, if_false,
      show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, Bool.false_and, beq_self_eq_true, Bool.true_or, Bool.and_true]
    have zz : rd x q = 0 ↔ r = [] := by
      cases r with
      | nil => simp [qs.nil]
      | cons y r =>
        obtain ⟨y1, y2, _⟩ := qs.cons
        rw [y1]; simp; exact fun w => y2 (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat w))
    have cond : ((a != p && numberFrom (len' x) x p 0 != 0 && (dot == 0 || b != a + 1 && c1 != 0) && rd x q == 0) = true) ↔
        (v.takeWhile isDigitByte ≠ [] ∧ numFrom 0 (v.takeWhile isDigitByte) ≠ 0 ∧ (∀ c, p1.1 = some c → c ≠ [] ∧ numFrom 0 c ≠ 0) ∧ (False → ([] : List UInt8) ≠ [] ∧ numFrom 0 [] ≠ 0) ∧ (∀ c, (none : Option (List UInt8)) = some c → c ≠ []) ∧ r = []) := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, false_implies, reduceCtorEq, true_and, ne_eq, ap, nz1, zz]
      simp only [ne_eq] at good1
      rw [good1]
      simp only [and_assoc, implies_true, true_and]
    by_cases w : (a != p && numberFrom (len' x) x p 0 != 0 && (dot == 0 || b != a + 1 && c1 != 0) && rd x q == 0) = true
    · rw [if_pos (cond.1 w), if_pos w]
      refine ⟨rfl, f1, c1v, rfl, rfl, rfl, ?_⟩
      exact code_noOpts.symm
    · rw [if_neg (fun k => w (cond.2 k)), if_neg w]
theorem u8beq (a b : UInt8) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  exact ⟨fun h => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat h), fun h => by rw [h]⟩
def tcode (t : Option UInt8) : UInt64 := match t with | none => 256 | some b => b.toUInt64
theorem blankByte_zero : ∀ c : UInt8, (blankByte c.toUInt64 == 0) = !isBlankByte c := allBytes (by decide)
theorem tcode_some (b : UInt8) : (b.toUInt64 == 256) = false := by
  have := b.toNat_lt; simp [← UInt64.toNat_inj]; omega
theorem pastField_eq (t : Option UInt8) {x i e l} (h : Seg x i e l) : Seg x (pastField x (tcode t) i e) e (pastFieldL t l) := by
  cases t with
  | none =>
    have p := pastBlanks_eq h
    have len : (l.dropWhile isBlankByte).length ≤ len' x := Nat.le_trans (List.dropWhile_suffix _).length_le h.fuel
    have := (walk_eq (fun c => !isBlankByte c) wordEnd (fun _ _ _ => rfl) (fun n x i e b g1 g2 => by rw [wordEnd, g2, blankByte_zero]; simp [g1])
      (fun n x i e g => by rw [wordEnd, if_neg (by simp [g])]) _ (len' x) x _ e p len).2
    rw [pastField, if_pos (by rfl)]; exact this
  | some b =>
    have := (walk_eq (fun c => c != b) (fun n x i e => byteAt n x b.toUInt64 i e) (fun _ _ _ => rfl) (fun n x i e c g1 g2 => by
        have w : (c.toUInt64 != b.toUInt64) = (c != b) := by simp only [bne, u8beq]
        simp only [byteAt]; rw [g2, w]; simp [g1])
      (fun n x i e g => by simp only [byteAt]; rw [if_neg (by simp [g])]) l (len' x) x i e h h.fuel).2
    rw [pastField, if_neg (by rw [tcode, tcode_some]; simp)]; exact this
theorem pastFieldsL_nil (t : Option UInt8) : ∀ k, pastFieldsL t k [] = [] := by
  have z : pastFieldL t [] = [] := by cases t <;> rfl
  intro k; induction k with
  | zero => rfl
  | succ k ih => rw [pastFieldsL, z]; simpa using ih
theorem pastFieldL_less (t : Option UInt8) (l : List UInt8) (h : l ≠ []) : (if t.isSome then (pastFieldL t l).tail else pastFieldL t l).length < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons c l =>
    cases t with
    | some b =>
      have := (List.dropWhile_suffix (p := fun x => x != b) (l := c :: l)).length_le
      simp only [pastFieldL, Option.isSome_some, if_true, List.length_tail, List.length_cons] at this ⊢; omega
    | none =>
      simp only [pastFieldL, Option.isSome_none, Bool.false_eq_true, if_false]
      by_cases q : isBlankByte c
      · rw [List.dropWhile_cons_of_pos q]
        refine Nat.lt_succ_of_le (Nat.le_trans (List.dropWhile_suffix _).length_le (List.dropWhile_suffix _).length_le)
      · rw [List.dropWhile_cons_of_neg q, List.dropWhile_cons_of_pos (p := fun x => !isBlankByte x) (by simpa using q)]
        exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le
theorem pastFields_eq (t : Option UInt8) (x : List UInt8) (e : UInt64) : ∀ (n : Nat) (i k : UInt64) (l : List UInt8), Seg x i e l → l.length ≤ n →
    Seg x (pastFields n x (tcode t) i e k) e (pastFieldsL t k.toNat l) := by
  intro n
  induction n with
  | zero => intro i k l h hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rw [pastFields, pastFieldsL_nil]; exact h
  | succ n ih =>
    intro i k l h hn
    rw [pastFields]
    by_cases k0 : k = 0
    · subst k0; simpa [pastFieldsL] using h
    by_cases l0 : l = []
    · subst l0; rw [if_pos (by simp [h.nil]), pastFieldsL_nil]; exact h
    have ie := h.pos l0
    rw [if_neg (by simp [k0, ie])]
    have kn : k.toNat ≠ 0 := fun q => k0 (UInt64.toNat_inj.1 q)
    have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
    have step : pastFieldsL t k.toNat l = pastFieldsL t (k - 1).toNat (if t.isSome then (pastFieldL t l).tail else pastFieldL t l) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero kn
      rw [k1, hm]; rfl
    rw [step]
    have less := pastFieldL_less t l l0
    have pf := pastField_eq t h
    simp only []
    generalize pastField x (tcode t) i e = j at pf ⊢
    refine ih _ _ _ ?_ (by omega)
    cases t with
    | none => rw [if_pos (by rfl)]; exact pf
    | some b =>
      simp only [Option.isSome_some, if_true]
      generalize pastFieldL (some b) l = r at pf ⊢
      rw [show (tcode (some b) == 256) = false from tcode_some b, Bool.false_or]
      cases r with
      | nil => rw [if_pos (by simp [pf.nil])]; exact pf
      | cons c r =>
        obtain ⟨g1, _, g3, _⟩ := pf.cons
        rw [if_neg (by simp [g1])]; exact g3
theorem less_one (c : UInt64) (k : Nat) (h : c.toNat = k) (k1 : 1 ≤ k) : (c - 1).toNat = k - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), h]; simp
theorem keyStart_eq (t : Option UInt8) (k : KeyDef) {x i e l} (f c s : UInt64) (h : Seg x i e l) (hf : f.toNat = k.f1) (hc : c.toNat = k.c1) (hs : (s != 0) = k.b1)
    (f1 : 1 ≤ k.f1) (c1 : 1 ≤ k.c1) : Seg x (keyStart x (tcode t) i e f c s) e (startOf t k l) := by
  have a := pastFields_eq t x e (len' x) i (f - 1) l h h.fuel
  rw [less_one f _ hf f1] at a
  rw [keyStart, startOf]
  simp only [hs]
  generalize pastFieldsL t (k.f1 - 1) l = r at a ⊢
  generalize pastFields (len' x) x (tcode t) i e (f - 1) = j at a ⊢
  cases k.b1
  · simp only [Bool.false_eq_true, if_false]
    have := (skipBytes_eq (c - 1) a).2
    rwa [less_one c _ hc c1] at this
  · simp only [if_true]
    have := (skipBytes_eq (c - 1) (pastBlanks_eq a)).2
    rwa [less_one c _ hc c1] at this
theorem keyStop_eq (t : Option UInt8) (k : KeyDef) {x i e l} (f c s : UInt64) (h : Seg x i e l) (hf : f.toNat = k.f2) (hc : c.toNat = k.c2) (hs : (s != 0) = k.b2) :
    Seg x (keyStop x (tcode t) i e f c s) e (behind t k l) := by
  have zero : ∀ (u : UInt64) (n : Nat), u.toNat = n → (u = 0 ↔ n = 0) := fun u n h => by rw [← h, ← UInt64.toNat_inj]; rfl
  rw [keyStop, behind]
  by_cases f0 : k.f2 = 0
  · rw [if_pos (by simpa using (zero f _ hf).2 f0), if_pos f0]
    exact Seg.none h.1 h.le.2.1
  rw [if_neg (by simpa using fun q => f0 ((zero f _ hf).1 q)), if_neg f0]
  have a := pastFields_eq t x e (len' x) i (f - 1) l h h.fuel
  rw [less_one f _ hf (by omega)] at a
  simp only [hs]
  generalize pastFieldsL t (k.f2 - 1) l = r at a ⊢
  generalize pastFields (len' x) x (tcode t) i e (f - 1) = j at a ⊢
  by_cases c0 : k.c2 = 0
  · rw [if_pos (by simpa using (zero c _ hc).2 c0), if_pos c0]; exact pastField_eq t a
  rw [if_neg (by simpa using fun q => c0 ((zero c _ hc).1 q)), if_neg c0]
  cases k.b2
  · simp only [Bool.false_eq_true, if_false]
    have := (skipBytes_eq c a).2; rwa [hc] at this
  · simp only [if_true]
    have := (skipBytes_eq c (pastBlanks_eq a)).2; rwa [hc] at this
/-- from the start of one end of the line to the start of another -/
theorem part_eq {x a b e s u} (h : Seg x a e s) (h' : Seg x b e u) : Seg x a (if b < a then a else b) (s.take (s.length - u.length)) := by
  have p := h.le; have q := h'.le
  by_cases c : b < a
  · rw [if_pos c]
    rw [lt64] at c
    rw [show s.length - u.length = 0 by omega]
    exact Seg.none h.1 (by omega)
  · rw [if_neg c]
    rw [lt64] at c
    obtain ⟨j, j1, _⟩ := Seg.append (by rw [List.take_append_drop]; exact h : Seg x a e (s.take (s.length - u.length) ++ s.drop (s.length - u.length)))
    have := j1.le; simp only [List.length_take] at this
    have : j = b := UInt64.toNat_inj.1 (by omega)
    rwa [this] at j1
theorem parseKey_pos {v r} (h : parseKey v = some r) : 1 ≤ r.f1 ∧ 1 ≤ r.c1 := by
  unfold parseKey at h
  simp only [] at h
  obtain ⟨⟨_, w2, w3, _⟩, h⟩ := Option.ite_none_right_eq_some.1 h
  injection h with h; subst h
  refine ⟨Nat.pos_of_ne_zero w2, ?_⟩
  simp only []
  split
  · rename_i c hc; exact Nat.pos_of_ne_zero (w3 c hc).2
  · exact Nat.le_refl 1
theorem and47 (g : Opts) : code g &&& 47 = code { g with b := false } := by
  rcases g with ⟨d, f, i, n, b, r⟩; cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> decide
theorem and16 (g : Opts) : (code g &&& 16 != 0) = g.b := by
  rcases g with ⟨d, f, i, n, b, r⟩; cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> decide
theorem and32 (g : Opts) : (code g &&& 32 != 0) = g.r := by
  rcases g with ⟨d, f, i, n, b, r⟩; cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> decide
theorem code_either (a b : Opts) : code a ||| code b = code (eitherOf a b) := by
  rcases a with ⟨d, f, i, n, bb, r⟩; rcases b with ⟨d', f', i', n', bb', r'⟩
  cases d <;> cases f <;> cases i <;> cases n <;> cases bb <;> cases r <;> cases d' <;> cases f' <;> cases i' <;> cases n' <;> cases bb' <;> cases r' <;> decide
theorem code_zero (a : Opts) : code a = 0 ↔ a = noOpts := by
  rcases a with ⟨d, f, i, n, b, r⟩; cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> decide
theorem turned_eq (g : Opts) (c : UInt64) : turned (code g) c = turn g.r c := by rw [turned, turn, and32]
theorem oneKey_eq (g : Opts) (t : Option UInt8) {x p ep v r i e a j d b} (h : Str x p ep v) (hr : parseKey v = some r) (ha : Seg x i e a) (hb : Seg x j d b)
    (hi : 0 < i.toNat) : oneKey x (code g) (tcode t) p i e j d = byKey t (resolve g r) a b := by
  have k := keyAt_eq h
  rw [hr] at k
  obtain ⟨_, k1, k2, k3, k4, k5, k6⟩ := k
  obtain ⟨pf, pc⟩ := parseKey_pos hr
  have main : ∀ (o : Opts) (s1 s2 : UInt64) (kd : KeyDef), kd.f1 = r.f1 → kd.c1 = r.c1 → kd.f2 = r.f2 → kd.c2 = r.c2 → (s1 != 0) = kd.b1 → (s2 != 0) = kd.b2 → kd.o = { o with b := false } →
      (turned (code o) (keyOrder x (code o &&& 47) (keyStart x (tcode t) i e (keyAt x p).f1 (keyAt x p).c1 s1)
        (if keyStop x (tcode t) i e (keyAt x p).f2 (keyAt x p).c2 s2 < keyStart x (tcode t) i e (keyAt x p).f1 (keyAt x p).c1 s1 then keyStart x (tcode t) i e (keyAt x p).f1 (keyAt x p).c1 s1 else keyStop x (tcode t) i e (keyAt x p).f2 (keyAt x p).c2 s2)
        (keyStart x (tcode t) j d (keyAt x p).f1 (keyAt x p).c1 s1)
        (if keyStop x (tcode t) j d (keyAt x p).f2 (keyAt x p).c2 s2 < keyStart x (tcode t) j d (keyAt x p).f1 (keyAt x p).c1 s1 then keyStart x (tcode t) j d (keyAt x p).f1 (keyAt x p).c1 s1 else keyStop x (tcode t) j d (keyAt x p).f2 (keyAt x p).c2 s2)))
      = byKey t kd a b := by
    intro o s1 s2 kd e1 e2 e3 e4 e5 e6 e7
    have sa := keyStart_eq t kd (keyAt x p).f1 (keyAt x p).c1 s1 ha (by rw [e1]; exact k1) (by rw [e2]; exact k2) e5 (by rw [e1]; exact pf) (by rw [e2]; exact pc)
    have sb := keyStart_eq t kd (keyAt x p).f1 (keyAt x p).c1 s1 hb (by rw [e1]; exact k1) (by rw [e2]; exact k2) e5 (by rw [e1]; exact pf) (by rw [e2]; exact pc)
    have ua := keyStop_eq t kd (keyAt x p).f2 (keyAt x p).c2 s2 ha (by rw [e3]; exact k3) (by rw [e4]; exact k4) e6
    have ub := keyStop_eq t kd (keyAt x p).f2 (keyAt x p).c2 s2 hb (by rw [e3]; exact k3) (by rw [e4]; exact k4) e6
    have pa := part_eq sa ua
    have pb := part_eq sb ub
    have pos : 0 < (keyStart x (tcode t) i e (keyAt x p).f1 (keyAt x p).c1 s1).toNat := by
      have p1 := sa.le; have p2 := ha.le
      have : (startOf t kd a).length ≤ a.length := by
        have pl : ∀ n l, (pastFieldsL t n l).length ≤ l.length := by
          intro n
          induction n with
          | zero => intro l; exact Nat.le_refl _
          | succ n ih =>
            intro l
            refine Nat.le_trans (ih _) ?_
            by_cases q : l = []
            · subst q; cases t <;> simp [pastFieldL]
            · exact Nat.le_of_lt (pastFieldL_less t l q)
        unfold startOf
        simp only [List.length_drop]
        refine Nat.le_trans (Nat.sub_le _ _) ?_
        split
        · exact Nat.le_trans (List.dropWhile_suffix _).length_le (pl _ _)
        · exact pl _ _
      omega
    rw [and47, keyOrder_eq _ pa pb pos, turned_eq, byKey, e7]
    rfl
  rw [oneKey]
  simp only [k5, k6, code_either, beq_iff_eq, code_zero]
  unfold resolve
  simp only []
  by_cases own : eitherOf r.m1 r.m2 = noOpts
  · simp only [if_pos own]
    exact main g _ _ ⟨r.f1, r.c1, r.f2, r.c2, g.b, g.b, { g with b := false }⟩ rfl rfl rfl rfl (and16 g) (and16 g) rfl
  · simp only [if_neg own]
    exact main (eitherOf r.m1 r.m2) _ _ ⟨r.f1, r.c1, r.f2, r.c2, r.m1.b, r.m2.b, { eitherOf r.m1 r.m2 with b := false }⟩ rfl rfl rfl rfl (and16 _) (and16 _) rfl
/-- the `-k` of the options, as keys -/
def keysOf (g : Opts) (l : List (UInt8 × List UInt8)) : List KeyDef := l.filterMap fun o => if o.1 = 107 then (parseKey o.2).map (resolve g) else none
/-- every `-k` is a keydef and every `-t` one byte -/
def goodOpts : List (UInt8 × List UInt8) → Bool
  | [] => true
  | (c, a) :: l => (if c = 107 then (parseKey a).isSome else if c = 116 then decide (a.length = 1) else true) && goodOpts l
/-- the byte of the last `-t` -/
def lastT : Option UInt8 → List (UInt8 × List UInt8) → Option UInt8
  | t, [] => t
  | t, (c, a) :: l => lastT (if c = 116 then a.head? else t) l
theorem str_of {x F c a o t} (h : Listed x F ((c, a) :: o) t) (hc : c ∉ F) : ∃ p t' ep, t = c.toUInt64 :: p :: t' ∧ 0 < p.toNat ∧ Str x p ep a ∧ Listed x F o t' := by
  obtain ⟨p, t', rfl, h1, h2⟩ := h
  obtain ⟨p0, a0, j, sj, z⟩ := h1 hc
  exact ⟨p, t', j, rfl, p0, ⟨sj, z, a0⟩, h2⟩
theorem next_pair {x F c a o t} (h : Listed x F ((c, a) :: o) t) : ∃ p t', t = c.toUInt64 :: p :: t' ∧ Listed x F o t' := by
  obtain ⟨p, t', rfl, _, h2⟩ := h; exact ⟨p, t', rfl, h2⟩
/-- a loop over the pairs -/
theorem pair_at (s t : Buf) (c p k : UInt64) (hk : k.toNat = s.length) (hl : (s ++ c :: p :: t).length < 2 ^ 60) :
    k < bsize (s ++ c :: p :: t) ∧ bget (s ++ c :: p :: t) k = c ∧ bget (s ++ c :: p :: t) (k + 1) = p ∧ (k + 2).toNat = (s ++ [c, p]).length ∧ (s ++ [c, p]) ++ t = s ++ c :: p :: t := by
  have l2 : s.length + 2 ≤ (s ++ c :: p :: t).length := by simp
  have k1 : (k + 1).toNat = (s ++ [c]).length := by rw [add_nat _ _ (by simp; omega)]; simp [hk]
  refine ⟨by rw [lt64, size_at _ hl, hk]; omega, bget_at s _ _ rfl hk, ?_, by rw [add_nat _ _ (by simp; omega)]; simp [hk], by simp⟩
  exact bget_at (b := s ++ c :: p :: t) (i := k + 1) (s ++ [c]) p t (by simp) k1
theorem allGood_eq {x F} (h116 : (116 : UInt8) ∉ F) (h107 : (107 : UInt8) ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k : UInt64) (s t : Buf), Listed x F l t → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    allGood n x k (s ++ t) = if goodOpts l then 1 else 0 := by
  induction l with
  | nil =>
    intro n k s t h hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; rw [allGood, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]; rfl
  | cons o l ih =>
    intro n k s t h hk hl hn
    obtain ⟨c, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, h'⟩ := next_pair h
    obtain ⟨g1, g2, g3, g4, g5⟩ := pair_at s t' c.toUInt64 p k hk hl
    have rest := ih n (k + 2) _ t' h' g4 (by rw [g5]; exact hl) (by simpa using hn)
    rw [g5] at rest
    rw [allGood, if_pos g1]
    simp only [g2, g3, rest, goodOpts]
    have c107 : (c.toUInt64 == 107) = (c == 107) := u8beq c 107
    have c116 : (c.toUInt64 == 116) = (c == 116) := u8beq c 116
    rw [c107, c116]
    by_cases q : c = 107
    · subst q
      obtain ⟨p', t'', ep, e, _, str, _⟩ := str_of h h107
      injection e with _ e; injection e with e _; subst e
      have key : ((keyAt x p).ok == 0) = !(parseKey a).isSome := by
        have k := keyAt_eq str
        revert k
        cases parseKey a with
        | none => intro k; rw [k]; rfl
        | some r => intro k; rw [k.1]; rfl
      rw [key]
      by_cases q : (parseKey a).isSome = true <;> simp [q]
    by_cases q2 : c = 116
    · subst q2
      obtain ⟨p', t'', ep, e, _, str, _⟩ := str_of h h116
      injection e with _ e; injection e with e _; subst e
      cases a with
      | nil => simp [str.nil]
      | cons b a =>
        obtain ⟨b1, b0, s2⟩ := str.cons
        have nz : ¬ b.toUInt64 = 0 := fun w => b0 (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat w))
        cases a with
        | nil => simp [b1, nz, s2.nil]
        | cons b' a =>
          obtain ⟨b2, b20, _⟩ := s2.cons
          have nz' : ¬ b'.toUInt64 = 0 := fun w => b20 (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat w))
          simp [b1, b2, nz']
    · simp [q, q2]
theorem separator_eq {x F} (h116 : (116 : UInt8) ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k : UInt64) (s t : Buf) (tv : Option UInt8), Listed x F l t → goodOpts l → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    separator n x k (tcode tv) (s ++ t) = tcode (lastT tv l) := by
  induction l with
  | nil =>
    intro n k s t tv h _ hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; rw [separator, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]; rfl
  | cons o l ih =>
    intro n k s t tv h good hk hl hn
    obtain ⟨c, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, h'⟩ := next_pair h
    obtain ⟨g1, g2, g3, g4, g5⟩ := pair_at s t' c.toUInt64 p k hk hl
    simp only [goodOpts, Bool.and_eq_true] at good
    have rest := fun tv => ih n (k + 2) _ t' tv h' good.2 g4 (by rw [g5]; exact hl) (by simpa using hn)
    rw [separator, if_pos g1]
    simp only [g2, g3, lastT]
    have c116 : (c.toUInt64 == 116) = (c == 116) := u8beq c 116
    rw [c116]
    by_cases q : c = 116
    · subst q
      obtain ⟨p', t'', ep, e, _, str, _⟩ := str_of h h116
      injection e with _ e; injection e with e _; subst e
      have one : a.length = 1 := by simpa using good.1
      match a, one with
      | [b], _ =>
        have := rest (some b)
        rw [g5] at this
        simpa [str.cons.1, tcode] using this
    · have := rest tv
      rw [g5] at this
      simpa [q] using this
theorem keysOrder_eq {x F} (h107 : (107 : UInt8) ∉ F) (g : Opts) (t : Option UInt8) {i e a j d b} (ha : Seg x i e a) (hb : Seg x j d b) (hi : 0 < i.toNat)
    (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k : UInt64) (s tl : Buf), Listed x F l tl → goodOpts l → k.toNat = s.length → (s ++ tl).length < 2 ^ 60 → l.length < n →
    keysOrder n x (code g) (tcode t) i e j d k (s ++ tl) = byKeys t (keysOf g l) a b := by
  induction l with
  | nil =>
    intro n k s tl h _ hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : tl = [] := h
    subst this; rw [keysOrder, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]; rfl
  | cons o l ih =>
    intro n k s tl h good hk hl hn
    obtain ⟨c, v⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, h'⟩ := next_pair h
    obtain ⟨g1, g2, g3, g4, g5⟩ := pair_at s t' c.toUInt64 p k hk hl
    simp only [goodOpts, Bool.and_eq_true] at good
    have rest := ih n (k + 2) _ t' h' good.2 g4 (by rw [g5]; exact hl) (by simpa using hn)
    rw [g5] at rest
    have c107 : (c.toUInt64 == 107) = (c == 107) := u8beq c 107
    rw [keysOrder, if_pos g1]
    simp only [g2, g3, rest, c107]
    by_cases q : c = 107
    · subst q
      obtain ⟨p', t'', ep, e, _, str, _⟩ := str_of h h107
      injection e with _ e; injection e with e _; subst e
      have some' : (parseKey v).isSome := by simpa using good.1
      obtain ⟨r, pr⟩ := Option.isSome_iff_exists.1 some'
      have ks : keysOf g ((107, v) :: l) = resolve g r :: keysOf g l := by simp [keysOf, pr]
      rw [oneKey_eq g t str pr ha hb hi, ks]
      simp only [beq_self_eq_true, if_true, byKeys, andThen, beq_iff_eq]
    · have ks : keysOf g ((c, v) :: l) = keysOf g l := by simp [keysOf, q]
      rw [ks, if_neg (by simpa using q)]
theorem keysOf_nil (g : Opts) (l : List (UInt8 × List UInt8)) (good : goodOpts l) : keysOf g l = [] ↔ has 107 l = false := by
  induction l with
  | nil => simp [keysOf]; rfl
  | cons o l ih =>
    obtain ⟨c, a⟩ := o
    simp only [goodOpts, Bool.and_eq_true] at good
    rw [has_cons]
    by_cases q : c = 107
    · subst q
      have some' : (parseKey a).isSome := by simpa using good.1
      obtain ⟨r, pr⟩ := Option.isSome_iff_exists.1 some'
      simp [keysOf, pr]
    · have ks : keysOf g ((c, a) :: l) = keysOf g l := by simp [keysOf, q]
      rw [ks, ih good.2]; simp [q]
theorem bytes_eq (a b : List UInt8) : bytes a b = if a = b then 1 else if a < b then 0 else 2 := cmp_bytes a b
theorem compared_eq {x F} (h107 : (107 : UInt8) ∉ F) (g : Opts) (t : Option UInt8) (l : List (UInt8 × List UInt8)) (tl : Buf) (listed : Listed x F l tl) (good : goodOpts l)
    (hl : tl.length < 2 ^ 60) (hn : l.length < len' x) {i e a j d b} (ha : Seg x i e a) (hb : Seg x j d b) (hi : 0 < i.toNat) :
    compared x (code g) (tcode t) i e j d tl = byAll ⟨g, keysOf g l, t⟩ a b := by
  have f := flagIn_eq 107 l (len' x) 0 [] tl listed rfl (by simpa using hl) hn
  simp only [List.nil_append, show UInt8.toUInt64 107 = 107 from rfl] at f
  rw [compared, f, byAll]
  simp only [keysOf_nil g l good]
  cases q : has 107 l
  · simp only [Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
    rw [keyOrder_eq g ha hb hi, turned_eq]
  · simp only [if_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, Bool.true_eq_false, if_false]
    have := keysOrder_eq h107 g t ha hb hi l (len' x) 0 [] tl listed good rfl (by simpa using hl) hn
    simpa using this
theorem follows {x F} (h107 : (107 : UInt8) ∉ F) (g : Opts) (t : Option UInt8) (l : List (UInt8 × List UInt8)) (tl : Buf) (listed : Listed x F l tl) (good : goodOpts l)
    (hl : tl.length < 2 ^ 60) (hn : l.length < len' x) : Follows x (code g) (tcode t) tl ⟨g, keysOf g l, t⟩ := by
  intro i j wi wj
  have s := lineAt_seg wi; have s' := lineAt_seg wj
  rw [lineLe]
  simp only [compared_eq h107 g t l tl listed good hl hn s s' wi.2.2, order_seg s s', ← bytes_eq, turned_eq]
  generalize lineAt x i = a; generalize lineAt x j = b
  have two : ∀ c : UInt64, ((if (c == 2) = true then (0 : UInt64) else 1) == 1) = (c != 2) := by
    intro c; by_cases q : c = 2
    · subst q; rfl
    · rw [if_neg (by simpa using q)]; simp [bne, q]
  rw [two, lineOrder, total, andThen]
  simp only [beq_iff_eq]
