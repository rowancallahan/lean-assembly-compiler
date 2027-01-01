-- uses: Text Order Slice
/-! The proof of lib/Sort.lean. -/
/-- how lines are compared: `-d -f -i -n -b -r` -/
structure Opts where
  d : Bool
  f : Bool
  i : Bool
  n : Bool
  b : Bool
  r : Bool
deriving DecidableEq
def code (o : Opts) : UInt64 := (if o.d then 1 else 0) + (if o.f then 2 else 0) + (if o.i then 4 else 0) + (if o.n then 8 else 0) + (if o.b then 16 else 0) + (if o.r then 32 else 0)
def isBlankByte (c : UInt8) : Bool := c == 32 || c == 9
def isDigitByte (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def isAlnumByte (c : UInt8) : Bool := isDigitByte c || 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122
/-- `-d` keeps blanks, letters and digits only; `-i` the printable bytes only -/
def dropped (o : Opts) (c : UInt8) : Bool := o.d && !(isBlankByte c || isAlnumByte c) || o.i && !(32 ≤ c && c ≤ 126)
/-- `-f`: a small letter counts as the capital one -/
def capital (o : Opts) (c : UInt8) : UInt8 := if o.f && 97 ≤ c && c ≤ 122 then c - 32 else c
def textKey (o : Opts) (l : List UInt8) : List UInt8 := (l.filter fun c => !dropped o c).map (capital o)
/-- the number a line starts with: its sign (0 below zero, 1 zero, 2 above), the digits before the point without leading
zeros and those behind it without trailing zeros -/
def numberOf (l : List UInt8) : Nat × List UInt8 × List UInt8 :=
  let p := l.dropWhile isBlankByte
  let minus := p.head? == some 45
  let q := (if minus then p.tail else p).dropWhile (· == 48)
  let int := q.takeWhile isDigitByte
  let rest := q.dropWhile isDigitByte
  let frac := if rest.head? == some 46 then ((rest.tail.takeWhile isDigitByte).reverse.dropWhile (· == 48)).reverse else []
  (if int = [] ∧ frac = [] then 1 else if minus then 0 else 2, int, frac)
/-- a list of numbers whose order is that of the values: above zero a longer whole part is more, then digit by digit; below
zero all is the other way round -/
def numberKey : Nat × List UInt8 × List UInt8 → List Nat
  | (0, int, frac) => [0, 2 ^ 40 - int.length] ++ int.map (fun c => 255 - c.toNat) ++ frac.map (fun c => 255 - c.toNat) ++ [256]
  | (1, _, _) => [1]
  | (_, int, frac) => [2, int.length] ++ int.map (·.toNat) ++ frac.map (·.toNat)
/-- what of a line is compared first: its number with `-n`, else its text as `-b -d -f -i` leave it -/
def keyOf (o : Opts) (l : List UInt8) : List Nat :=
  if o.n then numberKey (numberOf l) else (textKey o (if o.b then l.dropWhile isBlankByte else l)).map (·.toNat)
/-- 0 before, 1 equal, 2 after -/
def cmp (a b : List Nat) : UInt64 := if a = b then 1 else if a < b then 0 else 2
/-- a comparison with the three answers 0, 1 and 2 that is a total preorder -/
structure Cmp3 (f : List UInt8 → List UInt8 → UInt64) : Prop where
  val : ∀ a b, f a b = 0 ∨ f a b = 1 ∨ f a b = 2
  flip : ∀ a b, f b a = 2 - f a b
  trans : ∀ a b c, f a b ≠ 2 → f b c ≠ 2 → f a c ≠ 2 ∧ (f a b = 0 ∨ f b c = 0 → f a c = 0)
def turn (r : Bool) (c : UInt64) : UInt64 := if r then 2 - c else c
theorem Cmp3.turned {f} (h : Cmp3 f) (r : Bool) : Cmp3 fun a b => turn r (f a b) := by
  cases r
  · exact h
  have t : ∀ a b, turn true (f a b) = f b a := fun a b => (h.flip a b).symm
  simp only [t]
  refine ⟨fun a b => h.val b a, fun a b => h.flip b a, fun a b c h1 h2 => ?_⟩
  obtain ⟨k1, k2⟩ := h.trans c b a h2 h1
  exact ⟨k1, fun q => k2 q.symm⟩
/-- by the first; by the second among equals -/
def andThen (f g : List UInt8 → List UInt8 → UInt64) (a b : List UInt8) : UInt64 := if f a b = 1 then g a b else f a b
theorem Cmp3.andThen {f g} (h : Cmp3 f) (k : Cmp3 g) : Cmp3 (andThen f g) := by
  have one : ∀ a b, f a b = 1 → f b a = 1 := fun a b q => by rw [h.flip a b, q]; rfl
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b c h1 h2 => ?_⟩
  · unfold _root_.andThen; split
    · exact k.val a b
    · exact h.val a b
  · unfold _root_.andThen
    by_cases q : f a b = 1
    · rw [if_pos q, if_pos (one a b q)]; exact k.flip a b
    · have q' : ¬ f b a = 1 := fun r => q (one b a r)
      rw [if_neg q, if_neg q']; exact h.flip a b
  · unfold _root_.andThen at h1 h2 ⊢
    have fab : f a b ≠ 2 := by
      intro q; rw [q] at h1; exact h1 (by simp)
    have fbc : f b c ≠ 2 := by
      intro q; rw [q] at h2; exact h2 (by simp)
    obtain ⟨t1, t2⟩ := h.trans a b c fab fbc
    by_cases z : f a b = 0 ∨ f b c = 0
    · have ac := t2 z
      rw [ac]; exact ⟨by simp, fun _ => rfl⟩
    have p : f a b = 1 := by
      rcases h.val a b with q | q | q
      · exact absurd (.inl q) z
      · exact q
      · exact absurd q fab
    have q : f b c = 1 := by
      rcases h.val b c with r | r | r
      · exact absurd (.inr r) z
      · exact r
      · exact absurd r fbc
    have ac : f a c = 1 := by
      obtain ⟨u1, _⟩ := h.trans c b a (by rw [one _ _ q]; simp) (by rw [one _ _ p]; simp)
      rcases h.val a c with r | r | r
      · exact absurd (by rw [h.flip a c, r]; rfl) u1
      · exact r
      · exact absurd r t1
    rw [if_pos p] at h1 ⊢
    rw [if_pos q] at h2 ⊢
    simp only [if_pos ac, if_pos p, if_pos q]
    exact k.trans a b c h1 h2
/-- by a list of numbers that is made from each -/
theorem Cmp3.by (k : List UInt8 → List Nat) : Cmp3 fun a b => cmp (k a) (k b) := by
  have eq : ∀ x y : List Nat, cmp x y = 2 ↔ y < x := by
    intro x y; unfold cmp
    by_cases q : x = y
    · subst q; simp [List.lt_irrefl]
    rw [if_neg q]
    by_cases r : x < y
    · rw [if_pos r]; simp; exact List.le_of_lt r
    · rw [if_neg r]; simp
      exact Classical.byContradiction fun c => q (List.le_antisymm c (List.not_lt.1 r))
  have lt : ∀ x y : List Nat, cmp x y = 0 ↔ x < y := by
    intro x y; unfold cmp
    by_cases q : x = y
    · subst q; simp [List.lt_irrefl]
    rw [if_neg q]
    by_cases r : x < y
    · simp [r]
    · simp [r]
  have val : ∀ x y : List Nat, cmp x y = 0 ∨ cmp x y = 1 ∨ cmp x y = 2 := by
    intro x y; unfold cmp; split
    · exact .inr (.inl rfl)
    · split
      · exact .inl rfl
      · exact .inr (.inr rfl)
  refine ⟨fun a b => val _ _, fun a b => ?_, fun a b c h1 h2 => ?_⟩
  · by_cases q : k a = k b
    · simp [cmp, q]
    by_cases r : k a < k b
    · have : cmp (k a) (k b) = 0 := (lt _ _).2 r
      rw [this]; exact (eq _ _).2 r
    · have s : k b < k a := Classical.byContradiction fun c => q (List.le_antisymm (List.not_lt.1 c) (List.not_lt.1 r))
      have : cmp (k a) (k b) = 2 := (eq _ _).2 s
      rw [this]; exact (lt _ _).2 s
  · rw [Ne, eq] at h1 h2
    have ab : k a ≤ k b := List.not_lt.1 h1
    have bc : k b ≤ k c := List.not_lt.1 h2
    refine ⟨by rw [Ne, eq]; exact List.not_lt.2 (List.le_trans ab bc), fun z => ?_⟩
    rw [lt] at *
    rcases z with z | z
    · exact Classical.byContradiction fun c' => List.not_lt.2 (List.le_trans bc (List.not_lt.1 c')) z
    · exact Classical.byContradiction fun c' => List.not_lt.2 (List.le_trans (List.not_lt.1 c') ab) ((lt _ _).1 z)
/-- a keydef as it is used: the fields and bytes where the key starts and ends (`f2` = 0: the end of the line), whether
blanks are passed over at each end, and how the part is compared -/
structure KeyDef where
  f1 : Nat
  c1 : Nat
  f2 : Nat
  c2 : Nat
  b1 : Bool
  b2 : Bool
  o : Opts
/-- past the field that starts `l`; `t`: the byte between fields -/
def pastFieldL (t : Option UInt8) (l : List UInt8) : List UInt8 := match t with
  | none => (l.dropWhile isBlankByte).dropWhile fun c => !isBlankByte c
  | some t => l.dropWhile (· != t)
/-- past `k` fields -/
def pastFieldsL (t : Option UInt8) : Nat → List UInt8 → List UInt8
  | 0, l => l
  | k + 1, l => pastFieldsL t k (if t.isSome then (pastFieldL t l).tail else pastFieldL t l)
def startOf (t : Option UInt8) (k : KeyDef) (l : List UInt8) : List UInt8 :=
  let a := pastFieldsL t (k.f1 - 1) l
  (if k.b1 then a.dropWhile isBlankByte else a).drop (k.c1 - 1)
/-- what stands behind the key -/
def behind (t : Option UInt8) (k : KeyDef) (l : List UInt8) : List UInt8 :=
  if k.f2 = 0 then [] else
  let a := pastFieldsL t (k.f2 - 1) l
  if k.c2 = 0 then pastFieldL t a else (if k.b2 then a.dropWhile isBlankByte else a).drop k.c2
/-- the part of the line that is the key -/
def keyPart (t : Option UInt8) (k : KeyDef) (l : List UInt8) : List UInt8 :=
  let s := startOf t k l
  s.take (s.length - (behind t k l).length)
def byKey (t : Option UInt8) (k : KeyDef) (a b : List UInt8) : UInt64 := turn k.o.r (cmp (keyOf k.o (keyPart t k a)) (keyOf k.o (keyPart t k b)))
def byKeys (t : Option UInt8) : List KeyDef → List UInt8 → List UInt8 → UInt64
  | [] => fun _ _ => 1
  | k :: ks => andThen (byKey t k) (byKeys t ks)
/-- what the options say about the order: the global ones, the `-k` in their order and the byte of `-t` -/
structure Conf where
  o : Opts
  keys : List KeyDef
  t : Option UInt8
/-- by the keys, or without `-k` by the whole line -/
def byAll (c : Conf) : List UInt8 → List UInt8 → UInt64 :=
  if c.keys = [] then fun a b => turn c.o.r (cmp (keyOf c.o a) (keyOf c.o b)) else byKeys c.t c.keys
theorem byKey_good (t k) : Cmp3 (byKey t k) := (Cmp3.by fun l => keyOf k.o (keyPart t k l)).turned _
theorem byKeys_good (t) (ks : List KeyDef) : Cmp3 (byKeys t ks) := by
  induction ks with
  | nil => exact ⟨fun _ _ => .inr (.inl rfl), fun _ _ => (by decide : (1 : UInt64) = 2 - 1), fun _ _ _ _ _ => ⟨by simp [byKeys], fun h => by rcases h with h | h <;> simp [byKeys] at h⟩⟩
  | cons k ks ih => exact (byKey_good t k).andThen ih
theorem byAll_good (c : Conf) : Cmp3 (byAll c) := by
  unfold byAll; split
  · exact (Cmp3.by _).turned _
  · exact byKeys_good _ _
/-- the bytes themselves -/
def bytes (a b : List UInt8) : UInt64 := cmp (a.map (·.toNat)) (b.map (·.toNat))
/-- by the keys, then by all bytes -/
def total (c : Conf) : List UInt8 → List UInt8 → UInt64 := andThen (byAll c) fun a b => turn c.o.r (bytes a b)
theorem total_good (c : Conf) : Cmp3 (total c) := (byAll_good c).andThen ((Cmp3.by _).turned _)
def lineOrder (c : Conf) (a b : List UInt8) : Bool := total c a b != 2
theorem order_trans (c : Conf) (a b d : List UInt8) : lineOrder c a b → lineOrder c b d → lineOrder c a d := by
  simp only [lineOrder, bne_iff_ne]; exact fun h1 h2 => ((total_good c).trans a b d h1 h2).1
theorem order_total (c : Conf) (a b : List UInt8) : (lineOrder c a b || lineOrder c b a) = true := by
  have g := total_good c
  simp only [lineOrder, Bool.or_eq_true, bne_iff_ne]
  rcases g.val a b with q | q | q
  · exact .inl (by rw [q]; simp)
  · exact .inl (by rw [q]; simp)
  · exact .inr (by rw [g.flip a b, q]; decide)
theorem order_anti (c : Conf) (a b : List UInt8) : lineOrder c a b → lineOrder c b a → a = b := by
  have g := total_good c
  simp only [lineOrder, bne_iff_ne]
  intro h1 h2
  have e : total c a b = 1 := by
    rcases g.val a b with q | q | q
    · exact absurd (by rw [g.flip a b, q]; rfl) h2
    · exact q
    · exact absurd q h1
  unfold total andThen at e
  split at e
  · have : bytes a b = 1 := by
      have v : bytes a b = 0 ∨ bytes a b = 1 ∨ bytes a b = 2 := (Cmp3.by fun l : List UInt8 => l.map UInt8.toNat).val a b
      change turn c.o.r (bytes a b) = 1 at e
      rcases v with q | q | q <;> rw [q] at e ⊢ <;> cases h : c.o.r <;> simp [h, turn] at e ⊢
    unfold bytes cmp at this
    split at this
    · rename_i q
      have inj : ∀ a b : List UInt8, a.map (·.toNat) = b.map (·.toNat) → a = b := by
        intro a
        induction a with
        | nil => intro b h; cases b <;> simp at h ⊢
        | cons x a ih =>
          intro b h; cases b with
          | nil => simp at h
          | cons y b =>
            simp only [List.map_cons, List.cons.injEq] at h
            rw [UInt8.toNat_inj.1 h.1, ih b h.2]
      exact inj _ _ q
    · split at this <;> simp at this
  · rename_i q; exact absurd e q
def lineAt (x : List UInt8) (i : UInt64) : List UInt8 := (x.drop i.toNat).takeWhile (· != 10)
/-- i is a place in the text -/
def Within (x : List UInt8) (i : UInt64) : Prop := x.length < 2 ^ 32 ∧ i.toNat < x.length ∧ 0 < i.toNat
theorem line_first (l a b : List UInt8) (ha : 10 ∉ a) (h : (l = a ∧ b = []) ∨ l = a ++ 10 :: b) : l.takeWhile (· != 10) = a := by
  have : ∀ c, (a ++ c).takeWhile (· != 10) = a ++ c.takeWhile (· != 10) := fun c => List.takeWhile_append_of_pos (by intro d hd; simp; intro q; subst q; exact ha hd)
  rcases h with ⟨rfl, _⟩ | rfl
  · have := this []; simpa using this
  · rw [this]; simp
theorem toEnd {x i} (h : Within x i) : Seg x i (len x) (x.drop i.toNat) := by
  have := len_nat x (by have := h.1; omega); have h2 := h.2.1
  exact ⟨h.1, by rw [this]; simp, by rw [this]; simp; omega, by omega⟩
theorem lineAt_seg {x i} (h : Within x i) : Seg x i (lineEnd (len' x) x i (len x)) (lineAt x i) := by
  have h1 := toEnd h
  obtain ⟨a, b, _, h2, _, h4, _, h6⟩ := line_step h1 (by have := h.2.1; intro q; have := List.drop_eq_nil_iff.1 q; omega)
  rw [lineAt, line_first _ a b h2 h6]; exact h4
theorem cmp_cons (a b : Nat) (s t : List Nat) : cmp (a :: s) (b :: t) = if a < b then 0 else if b < a then 2 else cmp s t := by
  simp only [cmp, List.cons.injEq, List.cons_lt_cons_iff]
  by_cases h1 : a < b
  · have : a ≠ b := by omega
    simp [h1, this]
  · by_cases h2 : b < a
    · have : a ≠ b := by omega
      simp [h1, h2, this]
    · have : a = b := by omega
      simp [this]
theorem cmp_self (a : List Nat) : cmp a a = 1 := by simp [cmp]
/-- two parts of the same length in front: they decide, if they differ -/
theorem cmp_append (a b s t : List Nat) (h : a.length = b.length) : cmp (a ++ s) (b ++ t) = if cmp a b = 1 then cmp s t else cmp a b := by
  induction a generalizing b with
  | nil => cases b <;> simp at h ⊢; simp [cmp_self]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.cons_append, cmp_cons]
      by_cases h1 : x < y
      · simp [h1]
      · by_cases h2 : y < x
        · simp [h1, h2]
        · simp only [h1, h2, if_false]; exact ih b (by simpa using h)
/-- digits counted down from 255 are in the other order -/
theorem cmp_down (a b : List UInt8) (h : a.length = b.length) : cmp (a.map fun c => 255 - c.toNat) (b.map fun c => 255 - c.toNat) = cmp (b.map (·.toNat)) (a.map (·.toNat)) := by
  induction a generalizing b with
  | nil => cases b <;> simp at h ⊢
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      have := x.toNat_lt; have := y.toNat_lt
      simp only [List.map_cons, cmp_cons, ih b (by simpa using h), show (255 - x.toNat < 255 - y.toNat) = (y.toNat < x.toNat) from propext (by omega), show (255 - y.toNat < 255 - x.toNat) = (x.toNat < y.toNat) from propext (by omega)]
/-- the same for the digits behind the point, which may be more or less: an end counts as above every digit -/
theorem cmp_down_end (a b : List UInt8) : cmp (a.map (fun c => 255 - c.toNat) ++ [256]) (b.map (fun c => 255 - c.toNat) ++ [256]) = cmp (b.map (·.toNat)) (a.map (·.toNat)) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have := y.toNat_lt
      simp only [List.map_nil, List.map_cons, List.nil_append, List.cons_append, cmp_cons]
      rw [if_neg (by omega), if_pos (by omega)]; rfl
  | cons x a ih =>
    have := x.toNat_lt
    cases b with
    | nil =>
      simp only [List.map_nil, List.map_cons, List.nil_append, List.cons_append, cmp_cons]
      rw [if_pos (by omega)]; rfl
    | cons y b =>
      have := y.toNat_lt
      simp only [List.map_cons, List.cons_append, cmp_cons, ih b, show (255 - x.toNat < 255 - y.toNat) = (y.toNat < x.toNat) from propext (by omega), show (255 - y.toNat < 255 - x.toNat) = (x.toNat < y.toNat) from propext (by omega)]
/-- bytes in their order, and their numbers -/
theorem cmp_bytes (a b : List UInt8) : cmp (a.map (·.toNat)) (b.map (·.toNat)) = if a = b then 1 else if a < b then 0 else 2 := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmp]
  | cons x a ih =>
    cases b with
    | nil => simp [cmp]
    | cons y b =>
      simp only [List.map_cons, cmp_cons, ih, List.cons.injEq, List.cons_lt_cons_iff, UInt8.lt_iff_toNat_lt]
      by_cases h1 : x.toNat < y.toNat
      · have : x ≠ y := fun q => by subst q; omega
        simp [h1, this]
      · by_cases h2 : y.toNat < x.toNat
        · have : x ≠ y := fun q => by subst q; omega
          simp [h1, h2, this]
        · have : x = y := UInt8.toNat_inj.1 (by omega)
          subst this; simp
/-- a loop that walks over the bytes with `p` leaves those behind -/
theorem walk_eq (p : UInt8 → Bool) (w : Nat → List UInt8 → UInt64 → UInt64 → UInt64) (z : ∀ x i e, w 0 x i e = i)
    (st : ∀ n x i e (b : UInt8), i < e → rd x i = b.toUInt64 → w (n + 1) x i e = if p b then w n x (i + 1) e else i) (nil : ∀ n x i e, ¬ i < e → w (n + 1) x i e = i)
    (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e l → l.length ≤ n → Seg x i (w n x i e) (l.takeWhile p) ∧ Seg x (w n x i e) e (l.dropWhile p) := by
  induction l with
  | nil =>
    intro n x i e h _
    have : w n x i e = i := by
      cases n with
      | zero => exact z _ _ _
      | succ n => exact nil _ _ _ _ h.nil
    rw [this]; exact ⟨Seg.none h.le.2.2 (by have := h.le; omega), h⟩
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨g1, g2, g3, g4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [st n x i e b g1 g2]
      by_cases q : p b
      · rw [if_pos q, List.takeWhile_cons_of_pos q, List.dropWhile_cons_of_pos q]
        obtain ⟨k1, k2⟩ := ih n x _ e g3 (by simpa using hn)
        have one : Seg x i (i + 1) [b] := by
          obtain ⟨j, j1, j2⟩ := (show Seg x i e ([b] ++ l) from h).append
          have : j = i + 1 := UInt64.toNat_inj.1 (by have := j1.le; simp at this; omega)
          rwa [this] at j1
        exact ⟨one.join k1, k2⟩
      · rw [if_neg q, List.takeWhile_cons_of_neg q, List.dropWhile_cons_of_neg q]
        exact ⟨Seg.none h.le.2.2 (by have := h.le; omega), h⟩
theorem blankByte_eq : ∀ c : UInt8, (blankByte c.toUInt64 == 1) = isBlankByte c := allBytes (by decide)
theorem digitByte_eq : ∀ c : UInt8, (decide (48 ≤ c.toUInt64) && decide (c.toUInt64 ≤ 57)) = isDigitByte c := allBytes (by decide)
theorem ignored_eq (o : Opts) : ∀ c : UInt8, (ignored (code o) c.toUInt64 == 1) = dropped o c := by
  intro c
  rcases o with ⟨d, f, i, n, b, r⟩
  revert c
  cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> exact allBytes (by decide +kernel)
theorem folded_eq (o : Opts) : ∀ c : UInt8, folded (code o) c.toUInt64 = (capital o c).toUInt64 := by
  intro c
  rcases o with ⟨d, f, i, n, b, r⟩
  revert c
  cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> exact allBytes (by decide +kernel)
theorem pastBlanks_eq {x i e l} (h : Seg x i e l) : Seg x (pastBlanks (len' x) x i e) e (l.dropWhile isBlankByte) :=
  (walk_eq isBlankByte pastBlanks (fun _ _ _ => rfl) (fun n x i e b g1 g2 => by rw [pastBlanks, g2, blankByte_eq]; simp [g1]) (fun n x i e g => by rw [pastBlanks, if_neg (by simp [g])]) l _ x i e h h.fuel).2
theorem pastIgnored_eq (o : Opts) {x i e l} (n : Nat) (h : Seg x i e l) (hn : l.length ≤ n) : Seg x (pastIgnored n x i e (code o)) e (l.dropWhile (dropped o)) :=
  (walk_eq (dropped o) (fun n x i e => pastIgnored n x i e (code o)) (fun _ _ _ => rfl) (fun n x i e b g1 g2 => by simp only [pastIgnored]; rw [g2, ignored_eq]; simp [g1])
    (fun n x i e g => by simp only [pastIgnored]; rw [if_neg (by simp [g])]) l n x i e h hn).2
theorem textKey_drop (o : Opts) (l : List UInt8) : textKey o (l.dropWhile (dropped o)) = textKey o l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases q : dropped o b
    · rw [List.dropWhile_cons_of_pos q, ih]; simp [textKey, q]
    · rw [List.dropWhile_cons_of_neg q]
theorem textOrder_eq (o : Opts) (x : List UInt8) (e d : UInt64) : ∀ (n : Nat) (i j : UInt64) (a b : List UInt8), Seg x i e a → Seg x j d b → a.length < n →
    textOrder n x i e j d (code o) = cmp ((textKey o a).map (·.toNat)) ((textKey o b).map (·.toNat)) := by
  intro n
  induction n with
  | zero => intro i j a b _ _ h; omega
  | succ n ih =>
    intro i j a b ha hb hn
    have h1 := pastIgnored_eq o (len' x) ha ha.fuel
    have h2 := pastIgnored_eq o (len' x) hb hb.fuel
    rw [textOrder, ← textKey_drop o a, ← textKey_drop o b]
    have l1 : (a.dropWhile (dropped o)).length ≤ a.length := (List.dropWhile_suffix _).length_le
    have l2 : (b.dropWhile (dropped o)).length ≤ b.length := (List.dropWhile_suffix _).length_le
    have d1 := List.head?_dropWhile_not (dropped o) a
    have d2 := List.head?_dropWhile_not (dropped o) b
    generalize a.dropWhile (dropped o) = a' at h1 l1 d1 ⊢
    generalize b.dropWhile (dropped o) = b' at h2 l2 d2 ⊢
    generalize pastIgnored (len' x) x i e (code o) = i' at h1 ⊢
    generalize pastIgnored (len' x) x j d (code o) = j' at h2 ⊢
    cases a' with
    | nil =>
      have n1 := h1.nil
      cases b' with
      | nil => simp [n1, h2.nil, textKey, cmp]
      | cons c b' =>
        have kc : dropped o c = false := by simpa using d2
        simp [n1, h2.cons.1, textKey, kc, cmp]
    | cons c a' =>
      have kc : dropped o c = false := by simpa using d1
      obtain ⟨g1, g2, g3, _⟩ := h1.cons
      cases b' with
      | nil => simp [g1, h2.nil, textKey, kc, cmp]
      | cons c2 b' =>
        have kc2 : dropped o c2 = false := by simpa using d2
        obtain ⟨k1, k2, k3, _⟩ := h2.cons
        have ka : textKey o (c :: a') = capital o c :: textKey o a' := by simp [textKey, kc]
        have kb : textKey o (c2 :: b') = capital o c2 :: textKey o b' := by simp [textKey, kc2]
        simp only [List.length_cons] at l1 l2
        rw [if_pos (by simp [g1, k1]), g2, k2, folded_eq, folded_eq, ka, kb, ih _ _ a' b' g3 k3 (by omega)]
        simp only [List.map_cons, cmp_cons, lt8, UInt8.lt_iff_toNat_lt]
theorem trimmed_eq (x : List UInt8) (f : UInt64) (l : List UInt8) : ∀ (n : Nat) (g : UInt64), Seg x f g l → l.length ≤ n → Seg x f (trimmed n x f g) ((l.reverse.dropWhile (· == 48)).reverse) := by
  intro n
  induction n generalizing l with
  | zero => intro g h hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; exact h
  | succ n ih =>
    intro g h hn
    rcases List.eq_nil_or_concat l with rfl | ⟨l', b, rfl⟩
    · rw [trimmed, if_neg (by rw [h.nil_eq]; simp [lt64])]; exact h
    rw [List.concat_eq_append] at h hn ⊢
    obtain ⟨g1, g2, g3⟩ := h.snoc
    have e : (b.toUInt64 = 48) = (b = 48) := u8c b 48
    rw [trimmed, g2, List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases q : b = 48
    · rw [if_pos (by simp [g1, q]), List.dropWhile_cons_of_pos (p := fun c => c == 48) (by simp [q])]
      exact ih l' _ g3 (by simpa using hn)
    · rw [if_neg (by simp [e, q]), List.dropWhile_cons_of_neg (p := fun c => c == 48) (by simpa using q)]
      simpa using h
/-- what `numberAt` says about the text `l` -/
theorem numberAt_eq {x i e l} (h : Seg x i e l) : (numberAt x i e).s.toNat = (numberOf l).1 ∧
    Seg x (numberAt x i e).i (numberAt x i e).a (numberOf l).2.1 ∧ Seg x (numberAt x i e).f (numberAt x i e).g (numberOf l).2.2 := by
  have zeros : ∀ {x i e l}, Seg x i e l → Seg x (zerosEnd (len' x) x i e) e (l.dropWhile (· == 48)) := by
    intro x i e l h
    exact (walk_eq (· == 48) zerosEnd (fun _ _ _ => rfl) (fun n x i e b g1 g2 => by
      have e48 : (b.toUInt64 = 48) = (b = 48) := u8c b 48
      rw [zerosEnd, g2]; simp [g1, e48]) (fun n x i e g => by rw [zerosEnd, if_neg (by simp [g])]) l _ x i e h h.fuel).2
  have digs : ∀ {x i e l}, Seg x i e l → Seg x i (digitsEnd (len' x) x i e) (l.takeWhile isDigitByte) ∧ Seg x (digitsEnd (len' x) x i e) e (l.dropWhile isDigitByte) := by
    intro x i e l h
    exact walk_eq isDigitByte digitsEnd (fun _ _ _ => rfl) (fun n x i e b g1 g2 => by rw [digitsEnd, g2, Bool.and_assoc, digitByte_eq]; simp [g1]) (fun n x i e g => by rw [digitsEnd, if_neg (by simp [g])]) l _ x i e h h.fuel
  have hp := pastBlanks_eq h
  unfold numberAt numberOf
  simp only []
  generalize l.dropWhile isBlankByte = p at hp ⊢
  generalize pastBlanks (len' x) x i e = pi at hp ⊢
  -- the sign
  have sign : ∃ m : UInt64, (if (decide (pi < e) && rd x pi == 45) = true then 1 else 0) = m ∧ m = (if p.head? == some 45 then 1 else 0) ∧
      Seg x (pi + m) e (if p.head? == some 45 then p.tail else p) := by
    cases p with
    | nil => exact ⟨0, by simp [hp.nil], rfl, by simpa using hp⟩
    | cons c p =>
      obtain ⟨k1, k2, k3, _⟩ := hp.cons
      have e45 : (c.toUInt64 = 45) = (c = 45) := u8c c 45
      by_cases q : c = 45
      · exact ⟨1, by simp [k1, k2, q], by simp [q], by simpa [q] using k3⟩
      · exact ⟨0, by simp [k1, k2, e45, q], by simp [q], by simpa [q] using hp⟩
  obtain ⟨m, m1, m2, m3⟩ := sign
  rw [m1]
  generalize (if p.head? == some 45 then p.tail else p) = r at m3 ⊢
  have hq := zeros m3
  generalize r.dropWhile (· == 48) = q at hq ⊢
  generalize zerosEnd (len' x) x (pi + m) e = qi at hq ⊢
  obtain ⟨ha, hr⟩ := digs hq
  have nd := List.head?_dropWhile_not isDigitByte q
  generalize q.takeWhile isDigitByte = int at ha ⊢
  generalize q.dropWhile isDigitByte = rest at hr nd ⊢
  generalize digitsEnd (len' x) x qi e = a at ha hr ⊢
  -- the point
  have point : ∃ f : UInt64, (if (decide (a < e) && rd x a == 46) = true then a + 1 else a) = f ∧
      Seg x f (trimmed (len' x) x f (digitsEnd (len' x) x f e)) (if rest.head? == some 46 then ((rest.tail.takeWhile isDigitByte).reverse.dropWhile (· == 48)).reverse else []) := by
    cases rest with
    | nil =>
      refine ⟨a, by simp [hr.nil], ?_⟩
      have d := digs hr
      have t := trimmed_eq x a _ (len' x) _ d.1 d.1.fuel
      simpa using t
    | cons c rest =>
      obtain ⟨k1, k2, k3, _⟩ := hr.cons
      have e46 : (c.toUInt64 = 46) = (c = 46) := u8c c 46
      by_cases w : c = 46
      · refine ⟨a + 1, by simp [k1, k2, w], ?_⟩
        have d := digs k3
        have t := trimmed_eq x (a + 1) _ (len' x) _ d.1 d.1.fuel
        simpa [w] using t
      · refine ⟨a, by simp [k1, k2, e46, w], ?_⟩
        have e0 : Seg x a a [] := Seg.none hr.le.2.2 (by have := hr.le; omega)
        have dc : isDigitByte c = false := by simpa using nd
        have dz : digitsEnd (len' x) x a e = a := by
          have := (digs hr).1
          rw [List.takeWhile_cons_of_neg (by simp [dc])] at this
          exact this.nil_eq.symm
        have t : trimmed (len' x) x a a = a := by
          cases len' x with
          | zero => rfl
          | succ n => rw [trimmed, if_neg (by simp [lt64])]
        rw [dz, t]; simpa [w] using e0
  obtain ⟨f, f1, f2⟩ := point
  rw [f1]
  generalize (if rest.head? == some 46 then ((rest.tail.takeWhile isDigitByte).reverse.dropWhile (· == 48)).reverse else []) = frac at f2 ⊢
  generalize trimmed (len' x) x f (digitsEnd (len' x) x f e) = g at f2 ⊢
  refine ⟨?_, ha, f2⟩
  have z1 : (a == qi) = decide (int = []) := by
    have := ha.empty_iff'
    rw [Bool.eq_iff_iff]; simp [this]
  have z2 : (g == f) = decide (frac = []) := by
    have := f2.empty_iff'
    rw [Bool.eq_iff_iff]; simp [this]
  rw [z1, z2, m2]
  by_cases c1 : int = [] <;> by_cases c2 : frac = [] <;> cases p.head? == some 45 <;> simp [c1, c2]
/-- the two loops that compare numbers -/
theorem sizeOrder_eq {x : List UInt8} {i a f g j b h k : UInt64} {I F J G : List UInt8} (h1 : Seg x i a I) (h2 : Seg x f g F) (h3 : Seg x j b J) (h4 : Seg x h k G) (hI : I.length < 2 ^ 32) (hJ : J.length < 2 ^ 32) :
    sizeOrder x i a f g j b h k = if I.length < J.length then 0 else if J.length < I.length then 2 else
      (if cmp (I.map (·.toNat)) (J.map (·.toNat)) = 1 then cmp (F.map (·.toNat)) (G.map (·.toNat)) else cmp (I.map (·.toNat)) (J.map (·.toNat))) := by
  have s1 := h1.size; have s3 := h3.size
  have l1 : (a - i < b - j) ↔ I.length < J.length := by rw [lt64, s1, s3]
  have l2 : (b - j < a - i) ↔ J.length < I.length := by rw [lt64, s1, s3]
  have o1 : order (len' x) x i a j b = cmp (I.map (·.toNat)) (J.map (·.toNat)) := by rw [order_seg h1 h3, cmp_bytes]
  have o2 : order (len' x) x f g h k = cmp (F.map (·.toNat)) (G.map (·.toNat)) := by rw [order_seg h2 h4, cmp_bytes]
  simp only [sizeOrder, l1, l2, o1, o2, beq_iff_eq]
theorem cmp_numbers (p q : Nat × List UInt8 × List UInt8) (hp : p.1 < 3) (hq : q.1 < 3) (lp : p.2.1.length < 2 ^ 32) (lq : q.2.1.length < 2 ^ 32) :
    cmp (numberKey p) (numberKey q) = if p.1 < q.1 then 0 else if q.1 < p.1 then 2 else if p.1 = 1 then 1 else
      let size := fun (I F J G : List UInt8) => if I.length < J.length then (0 : UInt64) else if J.length < I.length then 2 else
        (if cmp (I.map (·.toNat)) (J.map (·.toNat)) = 1 then cmp (F.map (·.toNat)) (G.map (·.toNat)) else cmp (I.map (·.toNat)) (J.map (·.toNat)))
      if p.1 = 2 then size p.2.1 p.2.2 q.2.1 q.2.2 else size q.2.1 q.2.2 p.2.1 p.2.2 := by
  obtain ⟨s, I, F⟩ := p
  obtain ⟨t, J, G⟩ := q
  simp only [] at hp hq lp lq ⊢
  match s, t, hp, hq with
  | 0, 0, _, _ =>
    simp only [numberKey, Nat.lt_irrefl, if_false, show ¬ (0 = 1) by decide, show ¬ (0 = 2) by decide, List.cons_append, List.nil_append, cmp_cons]
    by_cases c1 : J.length < I.length
    · rw [if_pos (show 2 ^ 40 - I.length < 2 ^ 40 - J.length by omega), if_pos c1]
    by_cases c2 : I.length < J.length
    · rw [if_neg (by omega), if_pos (show 2 ^ 40 - J.length < 2 ^ 40 - I.length by omega), if_neg c1, if_pos c2]
    have e : I.length = J.length := by omega
    rw [if_neg (by omega), if_neg (by omega), if_neg c1, if_neg c2, List.append_assoc, List.append_assoc, cmp_append _ _ _ _ (by simpa using e), cmp_down I J e, cmp_down_end]
  | 1, 1, _, _ => simp [numberKey, cmp_self]
  | 2, 2, _, _ =>
    simp only [numberKey, Nat.lt_irrefl, if_false, if_true, show ¬ (2 = 1) by decide, List.cons_append, List.nil_append, cmp_cons]
    by_cases c1 : I.length < J.length
    · rw [if_pos c1, if_pos c1]
    by_cases c2 : J.length < I.length
    · rw [if_neg c1, if_pos c2, if_neg c1, if_pos c2]
    have e : I.length = J.length := by omega
    rw [if_neg c1, if_neg c2, if_neg c1, if_neg c2, cmp_append _ _ _ _ (by simpa using e)]
  | 0, 1, _, _ => simp [numberKey, cmp_cons]
  | 0, 2, _, _ => simp [numberKey, cmp_cons]
  | 1, 0, _, _ => simp [numberKey, cmp_cons]
  | 1, 2, _, _ => simp [numberKey, cmp_cons]
  | 2, 0, _, _ => simp [numberKey, cmp_cons]
  | 2, 1, _, _ => simp [numberKey, cmp_cons]
theorem numberOf_small (l : List UInt8) : (numberOf l).1 < 3 ∧ (numberOf l).2.1.length ≤ l.length := by
  constructor
  · have three : ∀ (a b : Prop) [Decidable a] [Decidable b], (if a then 1 else if b then 0 else 2 : Nat) < 3 := by
      intro a b _ _; split
      · omega
      · split <;> omega
    exact three _ _
  · unfold numberOf; simp only []
    refine Nat.le_trans (List.takeWhile_sublist _).length_le (Nat.le_trans (List.dropWhile_suffix _).length_le ?_)
    have : (l.dropWhile isBlankByte).length ≤ l.length := (List.dropWhile_suffix _).length_le
    split
    · simp; omega
    · exact this
theorem keyOrder_eq (o : Opts) {x i e j d a b} (h : Seg x i e a) (h' : Seg x j d b) (hi : 0 < i.toNat) : keyOrder x (code o) i e j d = cmp (keyOf o a) (keyOf o b) := by
  have bit8 : (code o &&& 8 != 0) = o.n := by rcases o with ⟨d, f, i, n, b, r⟩; cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> decide
  have bit16 : (code o &&& 16 != 0) = o.b := by rcases o with ⟨d, f, i, n, b, r⟩; cases d <;> cases f <;> cases i <;> cases n <;> cases b <;> cases r <;> decide
  rw [keyOrder, keyOf, keyOf]
  simp only [bit8, bit16]
  cases o.n with
  | true =>
    simp only [if_true]
    obtain ⟨p1, p2, p3⟩ := numberAt_eq h
    obtain ⟨q1, q2, q3⟩ := numberAt_eq h'
    have sa := numberOf_small a; have sb := numberOf_small b
    have la : (numberOf a).2.1.length < 2 ^ 32 := by have := h.le; omega
    have lb : (numberOf b).2.1.length < 2 ^ 32 := by have := h'.le; omega
    rw [cmp_numbers _ _ sa.1 sb.1 la lb, numberOrder]
    simp only []
    rw [sizeOrder_eq p2 p3 q2 q3 la lb, sizeOrder_eq q2 q3 p2 p3 lb la]
    have c1 : ((numberAt x i e).s < (numberAt x j d).s) ↔ (numberOf a).1 < (numberOf b).1 := by rw [lt64, p1, q1]
    have c2 : ((numberAt x j d).s < (numberAt x i e).s) ↔ (numberOf b).1 < (numberOf a).1 := by rw [lt64, p1, q1]
    have c3 : ((numberAt x i e).s = 1) ↔ (numberOf a).1 = 1 := by rw [← UInt64.toNat_inj, p1]; rfl
    have c4 : ((numberAt x i e).s = 2) ↔ (numberOf a).1 = 2 := by rw [← UInt64.toNat_inj, p1]; rfl
    simp only [c1, c2, c3, c4, beq_iff_eq]
  | false =>
    simp only [Bool.false_eq_true, if_false]
    cases o.b with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      exact textOrder_eq o x e d _ _ _ a b h h' (by have := h.le; unfold len'; omega)
    | true =>
      simp only [if_true]
      have p := pastBlanks_eq h; have q := pastBlanks_eq h'
      have := (List.dropWhile_suffix (p := isBlankByte) (l := a)).length_le
      exact textOrder_eq o x e d _ _ _ _ _ p q (by have := h.le; unfold len'; omega)
/-- `o`, `t` and `g` of the program say `c` -/
def Follows (x : List UInt8) (o t : UInt64) (g : Buf) (c : Conf) : Prop :=
  ∀ i j, Within x i → Within x j → (lineLe x o t (len x) i j g == 1) = lineOrder c (lineAt x i) (lineAt x j)
theorem merge_eq {o t g c} (x : List UInt8) (follows : Follows x o t g c) (n : Nat) : ∀ (p pe q qe : UInt64) (b : Buf) (P Q : List UInt64), Slice b p pe P → Slice b q qe Q → (∀ i ∈ P, Within x i) → (∀ i ∈ Q, Within x i) →
    P.length + Q.length ≤ n → b.length + P.length + Q.length < 2 ^ 60 →
    ∃ M, merge n x o t (len x) p pe q qe g b = b ++ M ∧ (∀ i ∈ M, Within x i) ∧ M.map (lineAt x) = (P.map (lineAt x)).merge (Q.map (lineAt x)) (lineOrder c) := by
  induction n with
  | zero =>
    intro p pe q qe b P Q _ _ _ _ hn _
    have h1 : P = [] := List.eq_nil_of_length_eq_zero (by omega); have h2 : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; exact ⟨[], by simp [merge], by simp, by simp [List.merge]⟩
  | succ n ih =>
    intro p pe q qe b P Q hP hQ wP wQ hn hb
    rw [merge]
    have grow : ∀ v : UInt64, b.length + 1 < 2 ^ 60 → (b ++ [v]).length < 2 ^ 60 := fun v h => by simpa using h
    cases P with
    | nil =>
      cases Q with
      | nil => exact ⟨[], by simp [hP.nil.1, hQ.nil.1], by simp, by simp [List.merge]⟩
      | cons j Q =>
        obtain ⟨g1, g2, g3⟩ := hQ.cons
        simp only [List.length_cons, List.length_nil] at hn hb
        obtain ⟨M, m1, m2, m3⟩ := ih p pe (q + 1) qe (b ++ [j]) [] Q (hP.push _ (grow j (by omega))) (g3.push _ (grow j (by omega))) (by simp) (fun i hi => wQ i (by simp [hi])) (by simp; omega) (by simp; omega)
        refine ⟨j :: M, ?_, ?_, ?_⟩
        · rw [if_neg (by simp [hP.nil.1]), if_pos g1, bpush, g2, m1]; simp
        · intro i hi; rcases List.mem_cons.1 hi with rfl | hi
          · exact wQ _ (by simp)
          · exact m2 i hi
        · simp [m3, List.merge]
    | cons i P =>
      obtain ⟨f1, f2, f3⟩ := hP.cons
      simp only [List.length_cons] at hn hb
      cases Q with
      | nil =>
        simp only [List.length_nil] at hn hb
        obtain ⟨M, m1, m2, m3⟩ := ih (p + 1) pe q qe (b ++ [i]) P [] (f3.push _ (grow i (by omega))) (hQ.push _ (grow i (by omega))) (fun j hj => wP j (by simp [hj])) (by simp) (by simp; omega) (by simp; omega)
        refine ⟨i :: M, ?_, ?_, ?_⟩
        · rw [if_pos (by simp [f1, hQ.nil.1]), bpush, f2, m1]; simp
        · intro j hj; rcases List.mem_cons.1 hj with rfl | hj
          · exact wP _ (by simp)
          · exact m2 j hj
        · cases P <;> simp [m3, List.merge]
      | cons j Q =>
        obtain ⟨g1, g2, g3⟩ := hQ.cons
        simp only [List.length_cons] at hn hb
        have hle := follows i j (wP i (by simp)) (wQ j (by simp))
        by_cases h : lineOrder c (lineAt x i) (lineAt x j)
        · obtain ⟨M, m1, m2, m3⟩ := ih (p + 1) pe q qe (b ++ [i]) P (j :: Q) (f3.push _ (grow i (by omega))) (hQ.push _ (grow i (by omega))) (fun k hk => wP k (by simp [hk])) wQ (by simp; omega) (by simp; omega)
          refine ⟨i :: M, ?_, ?_, ?_⟩
          · rw [if_pos (by rw [f2, g2, hle, h]; simp [f1]), bpush, f2, m1]; simp
          · intro k hk; rcases List.mem_cons.1 hk with rfl | hk
            · exact wP _ (by simp)
            · exact m2 k hk
          · simp only [List.map_cons, m3]; rw [List.merge, if_pos h]
        · obtain ⟨M, m1, m2, m3⟩ := ih p pe (q + 1) qe (b ++ [j]) (i :: P) Q (hP.push _ (grow j (by omega))) (g3.push _ (grow j (by omega))) wP (fun k hk => wQ k (by simp [hk])) (by simp; omega) (by simp; omega)
          refine ⟨j :: M, ?_, ?_, ?_⟩
          · rw [if_neg (by rw [f2, g2, hle]; simp [g1, h]), if_pos g1, bpush, g2, m1]; simp
          · intro k hk; rcases List.mem_cons.1 hk with rfl | hk
            · exact wQ _ (by simp)
            · exact m2 k hk
          · simp only [List.map_cons, m3]; rw [List.merge, if_neg h]
/-- the lines `S` are sorted, and they are the lines `l` -/
def SortedAs (c : Conf) (S l : List (List UInt8)) : Prop := S.Perm l ∧ S.Pairwise fun a b => lineOrder c a b
theorem SortedAs.eq {c S l} (h : SortedAs c S l) : S = l.mergeSort (lineOrder c) :=
  List.Perm.eq_of_pairwise (le := fun a b => lineOrder c a b = true) (fun a b _ _ => order_anti c a b) h.2 (List.pairwise_mergeSort (order_trans c) (order_total c) l) (h.1.trans (List.mergeSort_perm l _).symm)
theorem sorted_eq {o t g c} (x : List UInt8) (follows : Follows x o t g c) (n : Nat) : ∀ (i k e : UInt64) (b : Buf) (L : List UInt64), Slice b i e L → k.toNat = L.length → (∀ i ∈ L, Within x i) → L.length * 2 ≤ 2 ^ n → L.length ≤ len' x → b.length + L.length * n < 2 ^ 60 →
    ∃ C S, sorted n x o t (len x) i k g b = b ++ C ++ S ∧ S.length = L.length ∧ C.length + S.length ≤ L.length * n ∧ (∀ i ∈ S, Within x i) ∧ SortedAs c (S.map (lineAt x)) (L.map (lineAt x)) := by
  induction n with
  | zero => intro i k e b L _ _ _ hn _ _; have : L = [] := List.eq_nil_of_length_eq_zero (by rw [Nat.pow_zero] at hn; omega); subst this; exact ⟨[], [], by simp [sorted], rfl, by simp, by simp, .refl _, by simp⟩
  | succ n ih =>
    intro i k e b L hL hk wL hn hx hb
    rw [Nat.mul_succ] at hb
    rw [sorted]
    by_cases h2 : k < 2
    · rw [if_pos h2]; rw [lt64] at h2; simp at h2
      match L, hL, hk with
      | [], _, hk => have : k = 0 := UInt64.toNat_inj.1 hk; exact ⟨[], [], by simp [this], rfl, by simp, by simp, .refl _, by simp⟩
      | [a], hL, hk => have : ¬ k = 0 := fun q => by subst q; simp at hk
                       exact ⟨[], [a], by simp [this, bpush, hL.cons.2.1], rfl, by simp, wL, .refl _, by simp⟩
      | _ :: _ :: _, _, hk => simp at hk; omega
    · rw [if_neg h2]; rw [lt64] at h2; simp at h2
      have hh : (k / 2).toNat = L.length / 2 := by rw [UInt64.toNat_div, hk]; rfl
      have hkh : (k - k / 2).toNat = L.length - L.length / 2 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
      have hll := hL.len
      have hih : (i + k / 2).toNat = i.toNat + L.length / 2 := by rw [UInt64.toNat_add, hh]; omega
      have ht : (L.take (L.length / 2)).length = L.length / 2 := by simp; omega
      have hd : (L.drop (L.length / 2)).length = L.length - L.length / 2 := by simp
      have hL' : Slice b i e (L.take (L.length / 2) ++ L.drop (L.length / 2)) := by rw [List.take_append_drop]; exact hL
      obtain ⟨p1, p2⟩ := hL'.append (k := i + k / 2) (by rw [hih, ht])
      have hm1 : L.length / 2 * n ≤ L.length * n := Nat.mul_le_mul_right n (Nat.div_le_self _ _)
      have hm2 : L.length / 2 * n + (L.length - L.length / 2) * n = L.length * n := by rw [← Nat.add_mul]; congr 1; omega
      have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      obtain ⟨z, hz⟩ : ∃ z, 2 ^ n = 2 * z := by
        cases n with
        | zero => simp at hn; omega
        | succ n => exact ⟨2 ^ n, by rw [Nat.pow_succ]; omega⟩
      obtain ⟨C1, S1, a1, a2, a3, a4, a5⟩ := ih i (k / 2) _ b _ p1 (by rw [hh, ht]) (fun i hi => wL i (List.mem_of_mem_take hi)) (by rw [ht]; omega) (by rw [ht]; omega) (by rw [ht]; omega)
      rw [ht] at a2 a3
      have hb1 : (b ++ C1 ++ S1).length < 2 ^ 60 := by simp; omega
      have p2' : Slice (b ++ C1 ++ S1) (i + k / 2) e (L.drop (L.length / 2)) := by rw [List.append_assoc]; exact p2.push _ (by simp; omega)
      obtain ⟨C2, S2, c1, c2, c3, c4, c5⟩ := ih (i + k / 2) (k - k / 2) _ (b ++ C1 ++ S1) _ p2' (by rw [hkh, hd]) (fun i hi => wL i (List.mem_of_mem_drop hi)) (by rw [hd]; omega) (by rw [hd]; omega) (by rw [hd]; simp; omega)
      rw [hd] at c2 c3
      have hb2 : (b ++ C1 ++ S1 ++ C2 ++ S2).length < 2 ^ 60 := by simp; omega
      simp only [a1, c1]
      have s1 := Slice.last (b := b ++ C1) (l := S1) (k := k / 2) hb1 (by omega)
      have s1' : Slice (b ++ C1 ++ S1 ++ C2 ++ S2) (bsize (b ++ C1 ++ S1) - k / 2) (bsize (b ++ C1 ++ S1)) S1 := by
        have := s1.push (C2 ++ S2) (by simpa [List.append_assoc] using hb2); simpa [List.append_assoc] using this
      have e1 : bsize (b ++ C1 ++ S1) - k / 2 + k / 2 = bsize (b ++ C1 ++ S1) := by simp
      have s2 := Slice.last (b := b ++ C1 ++ S1 ++ C2) (l := S2) (k := k - k / 2) hb2 (by omega)
      obtain ⟨M, m1, m2, m3⟩ := merge_eq x follows (len' x) _ _ _ _ _ S1 S2 s1' s2 a4 c4 (by omega) (by simp; omega)
      refine ⟨C1 ++ S1 ++ C2 ++ S2, M, ?_, ?_, ?_, m2, ?_, ?_⟩
      · rw [e1, m1]; simp [List.append_assoc]
      · have := congrArg List.length m3; rw [List.length_merge] at this; simp at this; omega
      · have := congrArg List.length m3; rw [List.length_merge] at this; simp at this; rw [Nat.mul_succ]; simp; omega
      · rw [m3]
        refine (List.merge_perm_append _).trans ?_
        conv => rhs; rw [← List.take_append_drop (L.length / 2) L, List.map_append]
        exact a5.1.append c5.1
      · rw [m3]; exact List.pairwise_merge (order_trans c) (order_total c) _ _ a5.2 c5.2
theorem starts_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (b : Buf), 0 < i.toNat → Seg x i (len x) l → l.length ≤ n → ∃ L, starts n x i (len x) b = b ++ L ∧ (∀ i ∈ L, Within x i) ∧ L.map (lineAt x) = lines l := by
  induction l using byLines with
  | nil => intro n x i b _ h _; exact ⟨[], by cases n <;> simp [starts, h.nil], by simp, by simp [lines_nil]⟩
  | more l hl ih =>
    intro n x i b hi h hn
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨a, t, h1, ha, h3, h4, h5, h6⟩ := line_step h hl
      have hle := h.le; have h5l := h5.le; have hp := h.pos hl; rw [lt64] at hp
      have hw : Within x i := ⟨h.1, by omega, hi⟩
      have hle4 := h4.le
      obtain ⟨L, l1, l2, l3⟩ := ih t h3 n x _ (bpush b i) (by omega) h5 (by omega)
      refine ⟨i :: L, ?_, ?_, ?_⟩
      · rw [starts, if_pos (h.pos hl), l1, bpush]; simp
      · intro j hj; rcases List.mem_cons.1 hj with rfl | hj
        · exact hw
        · exact l2 j hj
      · rw [List.map_cons, l3, h1, lineAt, (toEnd hw).unique h, line_first l a t ha h6]
