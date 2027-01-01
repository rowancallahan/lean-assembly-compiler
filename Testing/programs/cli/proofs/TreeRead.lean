-- uses: WordLoop
/-! ## The tree (lib/AwkParse.lean)
### Where the reader is: `At ws i l`: from the number i on the words `l` stand, the last ones of `ws` -/
def At (ws : List Word) (i : UInt64) (l : List Word) : Prop := ∃ j, i.toNat = 3 * j ∧ j ≤ ws.length ∧ l = ws.drop j
def Short (w : Buf) : Prop := w.length < 2 ^ 32
theorem At.word {names h w ws i x l} (W : Words names h w ws) (sh : Short w) (a : At ws i (x :: l)) : IsWord names h (bget w i) (bget w (i + 1)) (bget w (i + 2)) x ∧ At ws (i + 3) l := by
  obtain ⟨j, h1, h2, h3⟩ := a
  have lt : j < ws.length := by apply Nat.lt_of_not_le; intro q; rw [List.drop_of_length_le q] at h3; cases h3
  have wl := W.1; unfold Short at sh
  rw [List.drop_eq_getElem_cons lt, List.cons.injEq] at h3
  have a1 : (i + 1).toNat = 3 * j + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), h1]; rfl
  have a2 : (i + 2).toNat = 3 * j + 2 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), h1]; rfl
  have a3 : (i + 3).toNat = 3 * (j + 1) := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), h1]; simp only [UInt64.reduceToNat]; omega
  have g : ∀ u : UInt64, bget w u = w.getD u.toNat 0 := fun _ => rfl
  refine ⟨?_, j + 1, a3, by omega, h3.2⟩
  rw [g, g, g, h1, a1, a2, h3.1]; exact W.2 j lt
theorem beyond (w : Buf) (i : UInt64) (h : w.length ≤ i.toNat) : bget w i = 0 := by
  show w.getD i.toNat 0 = 0; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
theorem At.end {names h w ws i} (W : Words names h w ws) (sh : Short w) (a : At ws i []) : bget w i = 0 ∧ bget w (i + 3) = 0 ∧ bget w (i + 6) = 0 := by
  obtain ⟨j, h1, h2, h3⟩ := a
  have : ws.length ≤ j := by have := congrArg List.length h3; simp at this; omega
  have wl := W.1; unfold Short at sh
  refine ⟨beyond _ _ (by omega), beyond _ _ ?_, beyond _ _ ?_⟩ <;> (rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; omega)
/-- the word at i is the sign or word `s` of the language, with the number k -/
theorem At.isOp {names h w ws i l} (W : Words names h w ws) (sh : Short w) (a : At ws i l) (s : String) (k : UInt64) (hk : (s, k) ∈ opCodes) : (bget w i == k) = decide (l.head? = some (.op s)) := by
  have k16 := (opCodes_ok _ hk).1
  have small : ∀ d : UInt64, d.toNat < 16 → (d == k) = false := by intro d hd; rw [beq_eq_false_iff_ne]; rintro rfl; simp only at k16; omega
  cases l with
  | nil => rw [(a.end W sh).1, small 0 (by decide)]; rfl
  | cons x l =>
    have p := (a.word W sh).1
    cases x with
    | num => rw [p.1, small 1 (by decide)]; rfl
    | str => rw [p.1, small 2 (by decide)]; rfl
    | ere => rw [p.1, small 5 (by decide)]; rfl
    | name => rw [p.1, small 3 (by decide)]; rfl
    | fn => rw [p.1, small 4 (by decide)]; rfl
    | op g =>
      have := (opCodes_ok _ p).2 _ hk
      simp only at this
      rw [Bool.eq_iff_iff, beq_iff_eq, this]; simp
theorem At.next {names h w ws i l} (W : Words names h w ws) (sh : Short w) (a : At ws i l) (s : String) (k : UInt64) (hk : (s, k) ∈ opCodes) : (bget w (i + 3) == k) = decide (l.tail.head? = some (.op s)) := by
  cases l with
  | nil => rw [(a.end W sh).2.1, ← (a.end W sh).1, a.isOp W sh s k hk]; rfl
  | cons x l => exact (a.word W sh).2.isOp W sh s k hk
/-- the names of the kinds of words -/
inductive WKind (names : List Bytes) (h w : Buf) (ws : List Word) (i : UInt64) : List Word → Prop
  | none : bget w i = 0 → bget w (i + 3) = 0 → WKind names h w ws i []
  | num (n l) : bget w i = 1 → IsNum (bget w (i + 1)) n → At ws (i + 3) l → WKind names h w ws i (.num n :: l)
  | str (s l) : bget w i = 2 → Str h (bget w (i + 1)) (bget w (i + 2)) s → At ws (i + 3) l → WKind names h w ws i (.str s :: l)
  | ere (s p l) : bget w i = 5 → Str h (bget w (i + 1)) (bget w (i + 2)) s → awkPattern s = some p → At ws (i + 3) l → WKind names h w ws i (.ere s :: l)
  | name (x l) : bget w i = 3 → names[(bget w (i + 1)).toNat]? = some x → At ws (i + 3) l → WKind names h w ws i (.name x :: l)
  | fn (f l) : bget w i = 4 → fnCodes[(bget w (i + 1)).toNat]? = some f → (bget w (i + 1)).toNat < 11 → At ws (i + 3) l → WKind names h w ws i (.fn f :: l)
  | op (s l) : (s, bget w i) ∈ opCodes → At ws (i + 3) l → WKind names h w ws i (.op s :: l)
theorem At.kind {names h w ws i l} (W : Words names h w ws) (sh : Short w) (a : At ws i l) : WKind names h w ws i l := by
  cases l with
  | nil => exact .none (a.end W sh).1 (a.end W sh).2.1
  | cons x l =>
    obtain ⟨p, q⟩ := a.word W sh
    cases x with
    | num => exact .num _ _ p.1 p.2 q
    | str => exact .str _ _ p.1 p.2 q
    | ere => obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 p.2.2; exact .ere _ y _ p.1 p.2.1 hy q
    | name => exact .name _ _ p.1 p.2 q
    | fn => exact .fn _ _ p.1 p.2.1 p.2.2 q
    | op => exact .op _ _ p q
theorem noNl_eq {names h w ws} (W : Words names h w ws) (sh : Short w) (n : Nat) : ∀ i l, At ws i l → l.length < n → At ws (noNl n i w) (newlines l) := by
  induction n with
  | zero => intro i l _ q; omega
  | succ n ih =>
    intro i l a q
    rw [noNl, a.isOp W sh "\n" 16 (by decide)]
    by_cases c : l.head? = some (.op "\n")
    · rw [if_pos (by simpa using c)]
      cases l with
      | nil => cases c
      | cons x l => simp at c; subst c; rw [newlines]; exact ih _ _ (a.word W sh).2 (by simp at q; omega)
    · rw [if_neg (by simpa using c)]
      have : newlines l = l := by rw [newlines.eq_def]; split; · simp at c
                                  rfl
      rw [this]; exact a
theorem skipNl_eq {names h w ws i l} (W : Words names h w ws) (sh : Short w) (a : At ws i l) : At ws (skipNl i w) (newlines l) := by
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [skipNl, hn]; refine noNl_eq W sh n i l a ?_
  obtain ⟨j, h1, h2, h3⟩ := a; have := W.1; unfold Short at sh; rw [h3, List.length_drop]; omega
/-! ### Which numbers of the buffer are which tree -/
def Node (T : Buf) (k c a b d : UInt64) : Prop := k.toNat + 4 ≤ T.length ∧ bget T k = c ∧ bget T (k + 1) = a ∧ bget T (k + 2) = b ∧ bget T (k + 3) = d
def Cmp.code : Cmp → UInt64
  | .lt => 0
  | .le => 1
  | .eq => 2
  | .ne => 3
  | .ge => 4
  | .gt => 5
def assignCode' : Option Op → UInt64
  | none => 0
  | some o => o.code + 1
mutual
/-- the node k is the value -/
def IsE (names : List Bytes) (h T : Buf) : Expr → UInt64 → Prop
  | .num n, k => ∃ a b d, Node T k 1 a b d ∧ IsNum a n
  | .str s, k => ∃ a b d, Node T k 2 a b d ∧ Str h a b s
  | .name x, k => ∃ a b d, Node T k 3 a b d ∧ names[a.toNat]? = some x
  | .field e, k => ∃ a b d, Node T k 4 a b d ∧ IsE names h T e a
  | .assign o x e, k => ∃ a b, Node T k 5 a b (assignCode' o) ∧ IsE names h T x a ∧ IsE names h T e b
  | .incr pre by' x, k => ∃ a d, Node T k 6 a (if pre then 1 else 0) d ∧ IsE names h T x a ∧ IsNum d by'
  | .cond c a b, k => ∃ i j m, Node T k 7 i j m ∧ IsE names h T c i ∧ IsE names h T a j ∧ IsE names h T b m
  | .or a b, k => ∃ i j d, Node T k 8 i j d ∧ IsE names h T a i ∧ IsE names h T b j
  | .and a b, k => ∃ i j d, Node T k 9 i j d ∧ IsE names h T a i ∧ IsE names h T b j
  | .not a, k => ∃ i j d, Node T k 10 i j d ∧ IsE names h T a i
  | .cmp o a b, k => ∃ i j, Node T k 11 i j o.code ∧ IsE names h T a i ∧ IsE names h T b j
  | .cat a b, k => ∃ i j d, Node T k 12 i j d ∧ IsE names h T a i ∧ IsE names h T b j
  | .calc' o a b, k => ∃ i j, Node T k 13 i j o.code ∧ IsE names h T a i ∧ IsE names h T b j
  | .neg a, k => ∃ i j d, Node T k 14 i j d ∧ IsE names h T a i
  | .pos a, k => ∃ i j d, Node T k 15 i j d ∧ IsE names h T a i
  | .paren a, k => ∃ i j d, Node T k 16 i j d ∧ IsE names h T a i
  | .call f l, k => ∃ i j d, Node T k 17 i j d ∧ fnCodes[i.toNat]? = some f ∧ i.toNat < 11 ∧ arity f l.length ∧ IsL names h T l j
  | .ere p, k => ∃ a b d s, Node T k 18 a b d ∧ Str h a b s ∧ awkPattern s = some p
  | .index x l, k => ∃ a b d, Node T k 22 a b d ∧ names[a.toNat]? = some x ∧ IsL names h T l b ∧ l ≠ []
  | .isIn l x, k => ∃ a b d, Node T k 23 a b d ∧ names[a.toNat]? = some x ∧ IsL names h T l b ∧ l ≠ []
  | .fits no a b, k => ∃ i j, Node T k 19 i j (if no then 1 else 0) ∧ IsE names h T a i ∧ IsE names h T b j
/-- the list of values from k on -/
def IsL (names : List Bytes) (h T : Buf) : List Expr → UInt64 → Prop
  | [], k => ∃ a b d, Node T k 21 a b d
  | e :: l, k => ∃ a b d, Node T k 20 a b d ∧ d.toNat = l.length + 1 ∧ IsE names h T e a ∧ IsL names h T l b
end
theorem Node.grow {T T' : Buf} {k c a b d} (g : T <+: T') (hT : T'.length < 2 ^ 32) (p : Node T k c a b d) : Node T' k c a b d := by
  obtain ⟨r, rfl⟩ := g
  obtain ⟨h1, h2, h3, h4, h5⟩ := p
  have e : ∀ u : UInt64, u.toNat < T.length → bget (T ++ r) u = bget T u := by intro u hu; show (T ++ r).getD _ _ = _; rw [getD_append, if_pos hu]; rfl
  simp only [List.length_append] at hT
  have a1 : (k + 1).toNat = k.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have a2 : (k + 2).toNat = k.toNat + 2 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have a3 : (k + 3).toNat = k.toNat + 3 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  exact ⟨by simp; omega, by rw [e _ (by omega), h2], by rw [e _ (by omega), h3], by rw [e _ (by omega), h4], by rw [e _ (by omega), h5]⟩
mutual
theorem IsE.grow {names h} {T T' : Buf} (g : T <+: T') (hT : T'.length < 2 ^ 32) : ∀ (e : Expr) (k : UInt64), IsE names h T e k → IsE names h T' e k
  | .num _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p.grow g hT, q⟩
  | .str _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p.grow g hT, q⟩
  | .name _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p.grow g hT, q⟩
  | .field e, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p.grow g hT, IsE.grow g hT e _ q⟩
  | .assign _ x e, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, p, q, r⟩ := p; exact ⟨a, b, p.grow g hT, IsE.grow g hT x _ q, IsE.grow g hT e _ r⟩
  | .incr _ _ x, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, p, q, r⟩ := p; exact ⟨a, b, p.grow g hT, IsE.grow g hT x _ q, r⟩
  | .cond c a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r, s⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT c _ q, IsE.grow g hT a _ r, IsE.grow g hT b _ s⟩
  | .or a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT a _ q, IsE.grow g hT b _ r⟩
  | .and a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT a _ q, IsE.grow g hT b _ r⟩
  | .not a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT a _ q⟩
  | .cmp _ a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, p, q, r⟩ := p; exact ⟨i, j, p.grow g hT, IsE.grow g hT a _ q, IsE.grow g hT b _ r⟩
  | .cat a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT a _ q, IsE.grow g hT b _ r⟩
  | .calc' _ a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, p, q, r⟩ := p; exact ⟨i, j, p.grow g hT, IsE.grow g hT a _ q, IsE.grow g hT b _ r⟩
  | .neg a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT a _ q⟩
  | .pos a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT a _ q⟩
  | .paren a, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q⟩ := p; exact ⟨i, j, m, p.grow g hT, IsE.grow g hT a _ q⟩
  | .call _ l, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, m, p, q, r, ar, s⟩ := p; exact ⟨i, j, m, p.grow g hT, q, r, ar, IsL.grow g hT l _ s⟩
  | .ere _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, s, p, q⟩ := p; exact ⟨a, b, d, s, p.grow g hT, q⟩
  | .index _ l, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p.grow g hT, q, IsL.grow g hT l _ r, s⟩
  | .isIn l _, _, p => by rw [IsE] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p.grow g hT, q, IsL.grow g hT l _ r, s⟩
  | .fits _ a b, _, p => by rw [IsE] at p ⊢; obtain ⟨i, j, p, q, r⟩ := p; exact ⟨i, j, p.grow g hT, IsE.grow g hT a _ q, IsE.grow g hT b _ r⟩
theorem IsL.grow {names h} {T T' : Buf} (g : T <+: T') (hT : T'.length < 2 ^ 32) : ∀ (l : List Expr) (k : UInt64), IsL names h T l k → IsL names h T' l k
  | [], _, p => by rw [IsL] at p ⊢; obtain ⟨a, b, d, p⟩ := p; exact ⟨a, b, d, p.grow g hT⟩
  | e :: l, _, p => by rw [IsL] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p.grow g hT, q, IsE.grow g hT e _ r, IsL.grow g hT l _ s⟩
end
theorem isPlace_eq {names h T e k} (p : IsE names h T e k) : (isPlace T k == 1) = isLeft e := by
  have no : ∀ c : UInt64, (∃ a b d, Node T k c a b d) → c ≠ 3 ∧ c ≠ 22 → c ≠ 4 → (isPlace T k == 1) = false := by
    rintro c ⟨a, b, d, _, h2, _⟩ ⟨h3, h5⟩ h4; rw [isPlace, h2]; simp [h3, h4, h5]
  cases e <;> rw [IsE] at p
  case num => obtain ⟨a, b, d, p, _⟩ := p; exact no 1 ⟨a, b, d, p⟩ (by decide) (by decide)
  case str => obtain ⟨a, b, d, p, _⟩ := p; exact no 2 ⟨a, b, d, p⟩ (by decide) (by decide)
  case ere => obtain ⟨a, b, d, s, p, _⟩ := p; exact no 18 ⟨a, b, d, p⟩ (by decide) (by decide)
  case name => obtain ⟨a, b, d, p, _⟩ := p; rw [isPlace, p.2.1]; rfl
  case index => obtain ⟨a, b, d, p, _⟩ := p; rw [isPlace, p.2.1]; rfl
  case field => obtain ⟨a, b, d, p, _⟩ := p; rw [isPlace, p.2.1]; rfl
  case assign => obtain ⟨a, b, p, _⟩ := p; exact no 5 ⟨a, b, _, p⟩ (by decide) (by decide)
  case incr => obtain ⟨a, b, p, _⟩ := p; exact no 6 ⟨a, _, b, p⟩ (by decide) (by decide)
  case cond => obtain ⟨a, b, d, p, _⟩ := p; exact no 7 ⟨a, b, d, p⟩ (by decide) (by decide)
  case or => obtain ⟨a, b, d, p, _⟩ := p; exact no 8 ⟨a, b, d, p⟩ (by decide) (by decide)
  case and => obtain ⟨a, b, d, p, _⟩ := p; exact no 9 ⟨a, b, d, p⟩ (by decide) (by decide)
  case not => obtain ⟨a, b, d, p, _⟩ := p; exact no 10 ⟨a, b, d, p⟩ (by decide) (by decide)
  case isIn => obtain ⟨a, b, d, p, _⟩ := p; exact no 23 ⟨a, b, d, p⟩ (by decide) (by decide)
  case fits => obtain ⟨a, b, p, _⟩ := p; exact no 19 ⟨a, b, _, p⟩ (by decide) (by decide)
  case cmp => obtain ⟨a, b, p, _⟩ := p; exact no 11 ⟨a, b, _, p⟩ (by decide) (by decide)
  case cat => obtain ⟨a, b, d, p, _⟩ := p; exact no 12 ⟨a, b, d, p⟩ (by decide) (by decide)
  case calc' => obtain ⟨a, b, p, _⟩ := p; exact no 13 ⟨a, b, _, p⟩ (by decide) (by decide)
  case neg => obtain ⟨a, b, d, p, _⟩ := p; exact no 14 ⟨a, b, d, p⟩ (by decide) (by decide)
  case pos => obtain ⟨a, b, d, p, _⟩ := p; exact no 15 ⟨a, b, d, p⟩ (by decide) (by decide)
  case paren => obtain ⟨a, b, d, p, _⟩ := p; exact no 16 ⟨a, b, d, p⟩ (by decide) (by decide)
  case call => obtain ⟨a, b, d, p, _⟩ := p; exact no 17 ⟨a, b, d, p⟩ (by decide) (by decide)
/-! ### What a piece of the parser answers: 0 the specification refuses it too, 1 the tree is there, 3 no room -/
def roomT (t : Buf) : Prop := t.length ≤ 2000004
structure Parsed (ws : List Word) (Rel : Buf → α → UInt64 → Prop) (t : Buf) (o : Option (α × List Word)) (r : Tree) : Prop where
  grow : t <+: r.t
  room : roomT r.t
  small : r.ok = 0 ∨ r.ok = 1 ∨ r.ok = 3
  refused : r.ok = 0 → o = none
  fine : r.ok = 1 → ∃ x l, o = some (x, l) ∧ Rel r.t x r.k ∧ At ws r.i l
theorem Parsed.after {ws Rel t t' o r} (p : Parsed (α := α) ws Rel t' o r) (g : t <+: t') : Parsed ws Rel t o r := ⟨g.trans p.grow, p.room, p.small, p.refused, p.fine⟩
/-- it stopped, and so does what comes after it -/
theorem Parsed.stop {ws Rel t o r Rel' o'} (p : Parsed (α := α) ws Rel t o r) (h : (r.ok != 1) = true) (q : o = none → o' = none) : Parsed (α := β) ws Rel' t o' r :=
  ⟨p.grow, p.room, p.small, fun z => q (p.refused z), fun z => by rw [z] at h; exact absurd h (by decide)⟩
theorem Parsed.fail {ws Rel t} (h : roomT t) : Parsed (α := α) ws Rel t none (noTree t) := ⟨List.prefix_refl _, h, .inl rfl, fun _ => rfl, fun z => absurd (show (0 : UInt64) = 1 from z) (by decide)⟩
theorem node_eq (t : Buf) (i c a b d : UInt64) (h : roomT t) : t <+: (node t i c a b d).t ∧ roomT (node t i c a b d).t ∧ ((node t i c a b d).ok = 3 ∨ (node t i c a b d).ok = 1 ∧ (node t i c a b d).i = i ∧ Node (node t i c a b d).t (node t i c a b d).k c a b d ∧ t.length + 4 ≤ (node t i c a b d).t.length) := by
  unfold roomT at *
  have sz := size_at t (by omega)
  rw [node]
  by_cases q : 2000000 < bsize t
  · rw [if_pos q]; exact ⟨List.prefix_refl _, h, .inl rfl⟩
  · rw [if_neg q]; rw [lt64, sz] at q; simp only [UInt64.reduceToNat] at q
    have e : bpush (bpush (bpush (bpush t c) a) b) d = t ++ [c, a, b, d] := by simp [bpush_eq]
    refine ⟨by simp only [e]; exact List.prefix_append _ _, by simp only [e]; simp; omega, .inr ⟨rfl, rfl, ?_, by simp only [e]; simp⟩⟩
    simp only [e]
    have g : ∀ (u : UInt64) (m : Nat), u.toNat = t.length + m → bget (t ++ [c, a, b, d]) u = ([c, a, b, d] : Buf).getD m 0 := by
      intro u m hu; show (t ++ _).getD _ _ = _; rw [getD_append, if_neg (by omega), hu, Nat.add_sub_cancel_left]
    exact ⟨by simp; omega, g _ 0 (by rw [sz]; rfl), g _ 1 (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), sz]; rfl), g _ 2 (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), sz]; rfl), g _ 3 (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), sz]; rfl)⟩
/-- the answer is one new node -/
theorem Parsed.node {ws Rel t i l c a b d} {x : α} (h : roomT t) (ha : At ws i l) (hr : ∀ T k, t <+: T → T.length < 2 ^ 32 → t.length + 4 ≤ T.length → Node T k c a b d → Rel T x k) : Parsed ws Rel t (some (x, l)) (node t i c a b d) := by
  obtain ⟨g1, g2, g3⟩ := node_eq t i c a b d h
  refine ⟨g1, g2, ?_, fun z => ?_, fun z => ?_⟩
  · rcases g3 with r | r; exact .inr (.inr r); exact .inr (.inl r.1)
  · rcases g3 with r | r
    · rw [r] at z; cases z
    · rw [r.1] at z; cases z
  · rcases g3 with r | r
    · rw [r] at z; cases z
    · exact ⟨x, l, rfl, hr _ _ g1 (by have := g2; unfold roomT at this; omega) r.2.2.2 r.2.2.1, by rw [r.2.1]; exact ha⟩
