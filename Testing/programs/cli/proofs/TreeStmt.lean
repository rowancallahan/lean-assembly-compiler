-- uses: TreeValue
/-! ### Statements: which numbers are which statement -/
mutual
def IsS (names : List Bytes) (h T : Buf) : Stmt → UInt64 → Prop
  | .print es, k => ∃ a b d, Node T k 30 a b d ∧ IsL names h T es a
  | .expr e, k => ∃ a b d, Node T k 31 a b d ∧ IsE names h T e a
  | .block l, k => IsB names h T l k
  | .ite c x y, k => ∃ a b d, Node T k 34 a b d ∧ IsE names h T c a ∧ IsS names h T x b ∧ IsS names h T y d
  | .loop c x y, k => ∃ a b d, Node T k 35 a b d ∧ IsE names h T c a ∧ IsS names h T x b ∧ IsS names h T y d
  | .doWhile x c, k => ∃ a b d, Node T k 36 a b d ∧ IsS names h T x a ∧ IsE names h T c b
  | .brk, k => ∃ a b d, Node T k 37 a b d
  | .cont, k => ∃ a b d, Node T k 38 a b d
  | .next, k => ∃ a b d, Node T k 39 a b d
  | .exit none, k => ∃ a b d, Node T k 40 a b d
  | .exit (some e), k => ∃ a b d, Node T k 41 a b d ∧ IsE names h T e a
  | .printf es, k => ∃ a b d, Node T k 42 a b d ∧ IsL names h T es a ∧ es ≠ []
  | .forIn x y b, k => ∃ i j d, Node T k 44 i j d ∧ names[i.toNat]? = some x ∧ names[j.toNat]? = some y ∧ IsS names h T b d
  | .delete x none, k => ∃ a b d, Node T k 43 a b d ∧ names[a.toNat]? = some x ∧ IsL names h T [] b
  | .delete x (some l), k => ∃ a b d, Node T k 43 a b d ∧ names[a.toNat]? = some x ∧ IsL names h T l b ∧ l ≠ []
def IsB (names : List Bytes) (h T : Buf) : List Stmt → UInt64 → Prop
  | [], k => ∃ a b d, Node T k 33 a b d
  | x :: l, k => ∃ a b d, Node T k 32 a b d ∧ IsS names h T x a ∧ IsB names h T l b
end
mutual
theorem IsS.grow {names h} {T T' : Buf} (g : T <+: T') (hT : T'.length < 2 ^ 32) : ∀ (s : Stmt) (k : UInt64), IsS names h T s k → IsS names h T' s k
  | .print es, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p.grow g hT, q.grow g hT⟩
  | .expr e, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p.grow g hT, q.grow g hT⟩
  | .block l, k, p => by rw [IsS] at p ⊢; exact IsB.grow g hT l k p
  | .ite c x y, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p.grow g hT, q.grow g hT, IsS.grow g hT x _ r, IsS.grow g hT y _ s⟩
  | .loop c x y, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r, s⟩ := p; exact ⟨a, b, d, p.grow g hT, q.grow g hT, IsS.grow g hT x _ r, IsS.grow g hT y _ s⟩
  | .doWhile x c, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r⟩ := p; exact ⟨a, b, d, p.grow g hT, IsS.grow g hT x _ q, r.grow g hT⟩
  | .brk, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p⟩ := p; exact ⟨a, b, d, p.grow g hT⟩
  | .cont, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p⟩ := p; exact ⟨a, b, d, p.grow g hT⟩
  | .next, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p⟩ := p; exact ⟨a, b, d, p.grow g hT⟩
  | .exit none, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p⟩ := p; exact ⟨a, b, d, p.grow g hT⟩
  | .exit (some e), _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q⟩ := p; exact ⟨a, b, d, p.grow g hT, q.grow g hT⟩
  | .printf es, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r⟩ := p; exact ⟨a, b, d, p.grow g hT, q.grow g hT, r⟩
  | .forIn _ _ s, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r, z⟩ := p; exact ⟨a, b, d, p.grow g hT, q, r, IsS.grow g hT s _ z⟩
  | .delete _ none, _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r⟩ := p; exact ⟨a, b, d, p.grow g hT, q, r.grow g hT⟩
  | .delete _ (some _), _, p => by rw [IsS] at p ⊢; obtain ⟨a, b, d, p, q, r, z⟩ := p; exact ⟨a, b, d, p.grow g hT, q, r.grow g hT, z⟩
theorem IsB.grow {names h} {T T' : Buf} (g : T <+: T') (hT : T'.length < 2 ^ 32) : ∀ (l : List Stmt) (k : UInt64), IsB names h T l k → IsB names h T' l k
  | [], _, p => by rw [IsB] at p ⊢; obtain ⟨a, b, d, p⟩ := p; exact ⟨a, b, d, p.grow g hT⟩
  | x :: l, _, p => by rw [IsB] at p ⊢; obtain ⟨a, b, d, p, q, r⟩ := p; exact ⟨a, b, d, p.grow g hT, IsS.grow g hT x _ q, IsB.grow g hT l _ r⟩
end
/-- the answer is what `r` says, for another specification -/
theorem Parsed.of {ws R t o r R'} {o' : Option (β × List Word)} (p : Parsed (α := α) ws R t o r) (no : o = none → o' = none) (yes : ∀ x l, o = some (x, l) → R r.t x r.k → ∃ y, o' = some (y, l) ∧ R' r.t y r.k) : Parsed ws R' t o' r :=
  ⟨p.grow, p.room, p.small, fun z => no (p.refused z), fun z => by obtain ⟨x, l, h1, h2, h3⟩ := p.fine z; obtain ⟨y, h4, h5⟩ := yes x l h1 h2; exact ⟨y, l, h4, h5, h3⟩⟩
theorem Parsed.full {ws R t o r R' o'} (p : Parsed (α := α) ws R t o r) (h : r.ok = 3) : Parsed (α := β) ws R' t o' r := ⟨p.grow, p.room, .inr (.inr h), fun z => absurd (h.symm.trans z) (by decide), fun z => absurd (h.symm.trans z) (by decide)⟩
theorem stops_ok : ∀ p ∈ opCodes, (p.2 == 53 || p.2 == 16) = decide (p.1 = ";" ∨ p.1 = "\n") ∧ (p.2 == 48) = decide (p.1 = "}") := by decide
section
variable {names : List Bytes} {h w : Buf} {ws : List Word} (W : Words names h w ws) (sh : Short w)
include W sh
/-- `stopAt` is `endStmt`: 0, or one more than where the next statement begins -/
theorem stopAt_eq {i l} (al : At ws i l) : match endStmt l with
    | none => stopAt i w = 0
    | some l' => stopAt i w ≠ 0 ∧ At ws (stopAt i w - 1) l' := by
  have big : i.toNat + 7 < 2 ^ 64 := by obtain ⟨j, h1, h2, _⟩ := al; have := W.1; unfold Short at sh; omega
  have i4 : i + 4 - 1 = i + 3 := by rw [show i + 4 = i + 3 + 1 by rw [UInt64.add_assoc]; rfl]; simp
  have n4 : i + 4 ≠ 0 := by intro q; have := congrArg UInt64.toNat q; rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)] at this; simp at this
  have n1 : i + 1 ≠ 0 := by intro q; have := congrArg UInt64.toNat q; rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)] at this; simp at this
  rw [stopAt]
  cases al.kind W sh with
  | none c => rw [c]; rfl
  | num _ _ c => rw [c]; rfl
  | str _ _ c => rw [c]; rfl
  | ere _ _ _ c => rw [c]; rfl
  | name _ _ c => rw [c]; rfl
  | fn _ _ c => rw [c]; rfl
  | op s l c nx =>
    obtain ⟨s1, s2⟩ := stops_ok _ c
    dsimp only at s1 s2; rw [s1, s2]
    by_cases a1 : s = ";"
    · subst a1; rw [if_pos (by simp)]; exact ⟨n4, by rw [i4]; exact nx⟩
    by_cases a2 : s = "\n"
    · subst a2; rw [if_pos (by simp)]; exact ⟨n4, by rw [i4]; exact nx⟩
    by_cases a3 : s = "}"
    · subst a3; rw [if_neg (by simp), if_pos (by simp)]; exact ⟨n1, by rw [show i + 1 - 1 = i by simp]; exact al⟩
    · rw [if_neg (by simp [a1, a2]), if_neg (by simp [a3])]
      have : endStmt (.op s :: l) = none := by rw [endStmt.eq_def]; split <;> simp_all
      rw [this]
theorem ended1_eq {t r} {o : Option (Stmt × List Word)} (p : Parsed ws (IsS names h) t o r) : Parsed ws (IsS names h) t (o.bind fun (s, l) => ended' s l) (ended1 r w) := by
  rw [ended1]
  refine Parsed.step p (fun e => by rw [e]; rfl) fun s l e hs hl rm => ?_
  have k := stopAt_eq W sh hl
  rw [e]; simp only [Option.bind_some, ended']
  cases he : endStmt l with
  | none => rw [he] at k; rw [show stopAt r.i w = 0 from k, if_pos (by decide)]; exact Parsed.fail rm
  | some l' => rw [he] at k; obtain ⟨k1, k2⟩ := k; rw [if_neg (by simpa using k1)]; exact Parsed.same rm hs k2
theorem word_at {i l} (al : At ws i l) (s : String) (c : UInt64) (hc : (s, c) ∈ opCodes) : match after' s l with
    | some l' => (bget w i == c) = true ∧ At ws (i + 3) l'
    | none => (bget w i == c) = false := by
  rw [al.isOp W sh s c hc, after']
  by_cases q : l.head? = some (.op s)
  · obtain ⟨l, rfl⟩ := headOp q; rw [if_pos q]; exact ⟨by simp, (al.word W sh).2⟩
  · rw [if_neg q]; simpa using q
theorem closed_eq {α} {R : Buf → α → UInt64 → Prop} {t r} {o : Option (α × List Word)} (p : Parsed ws R t o r) (s : String) (c : UInt64) (hc : (s, c) ∈ opCodes) : Parsed ws R t (thenWord s o) (closed r c w) := by
  rw [closed, thenWord]
  refine Parsed.step p (fun e => by rw [e]; rfl) fun x l e hx hl rm => ?_
  have k := word_at W sh hl s c hc
  rw [e]; simp only [Option.bind_some]
  cases ha : after' s l with
  | some l' => rw [ha] at k; obtain ⟨k1, k2⟩ := k; rw [if_pos k1]; exact Parsed.same rm hx k2
  | none => rw [ha] at k; rw [show (bget w r.i == c) = false from k, if_neg (by decide)]; exact Parsed.fail rm
theorem value0 (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsE names h) t (exprAt n true true 0 l) (valueAt n 0 1 1 0 0 i w t) := (value_eq W sh n).1 true true 0 0 i l t (by omega) rfl al rm
theorem parens_eq (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsE names h) t (inParens n l) (parens n i w t) := by
  have k := word_at W sh al "(" 49 (by decide)
  rw [parens, bne, inParens]
  cases ha : after' "(" l with
  | some l' => rw [ha] at k; rw [k.1, if_neg (by decide)]; exact closed_eq W sh (value0 W sh n k.2 rm) ")" 50 (by decide)
  | none => rw [ha] at k; rw [show (bget w i == 49) = false from k, if_pos (by decide)]; exact Parsed.fail rm
theorem printAt_eq (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsL names h) t (printArgs n l) (printAt n i w t) := by
  have k := stopAt_eq W sh al
  rw [printAt, printArgs]
  cases he : endStmt l with
  | some l' =>
    rw [he] at k; rw [if_pos (show (some l').isSome = true from rfl), if_pos (by simpa using k.1)]
    exact Parsed.node rm al fun T k g hT _ nd => by rw [IsL]; exact ⟨_, _, _, nd⟩
  | none =>
    rw [he] at k; rw [show stopAt i w = 0 from k, if_neg (show ¬ (none : Option (List Word)).isSome = true by decide), if_neg (show ¬ ((0 : UInt64) != 0) = true by decide)]
    have plain : ∀ t, roomT t → Parsed ws (IsL names h) t (argsAt n false l) (valueAt n 2 0 0 0 0 i w t) := fun t rm => ((value_eq W sh n).2.2 false i l t al rm).of (fun e => e) (fun x l e hx => ⟨x, e, hx.1⟩)
    have k := word_at W sh al "(" 49 (by decide)
    rw [bne]
    cases ha : after' "(" l with
    | none => rw [ha] at k; rw [show (bget w i == 49) = false from k, if_pos (by decide)]; exact plain t rm
    | some l2 =>
      rw [ha] at k; rw [k.1, if_neg (by decide)]; simp only [Option.bind_some]
      have p : Parsed ws (IsArgs names h) t _ (valueAt n 2 1 0 0 0 (i + 3) w t) := (value_eq W sh n).2.2 true _ l2 t k.2 rm
      generalize valueAt n 2 1 0 0 0 (i + 3) w t = r at p ⊢
      by_cases r3 : r.ok = 3
      · rw [if_neg (by rw [r3]; simp), if_pos (by simp [r3])]; exact p.full r3
      have r3' : ¬ (r.ok == 3) = true := by simpa using r3
      rcases p.small with r0 | r1 | r3
      · rw [p.refused r0, show (r.ok == 1) = false by rw [r0]; rfl]; simp only [Bool.false_and, Bool.false_eq_true, if_false]; rw [if_neg r3']
        exact (plain r.t p.room).after p.grow
      · obtain ⟨es, l1, e, hs, hl⟩ := p.fine r1
        obtain ⟨cn, _⟩ := hs.count
        have c1 : (bget r.t (r.k + 3) != 1) = !decide (es.length = 1) := by
          rw [bne]; congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, cn]; rfl
        have k := word_at W sh hl ")" 50 (by decide)
        rw [r1, c1, e, thenWord]; simp only [Option.bind_some]
        cases ha : after' ")" l1 with
        | none =>
          rw [ha] at k; rw [show (bget w r.i == 50) = false from k]; simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false]
          rw [if_neg (by decide)]; exact (plain r.t p.room).after p.grow
        | some l' =>
          rw [ha] at k
          have oin := k.2.isOp W sh "in" 24 (by decide)
          rw [k.1, show (bget w (r.i + 3) != 24) = !decide (l'.head? = some (.op "in")) by rw [bne, oin]]; dsimp only [Option.map_some]
          by_cases one : es.length = 1 ∨ l'.head? = some (.op "in")
          · rw [if_pos one, if_neg (by rcases one with z | z <;> simp [z]), if_neg (by decide)]; exact (plain r.t p.room).after p.grow
          · rw [if_neg one, if_pos (by simp only [not_or] at one; simp [one.1, one.2])]
            exact (Parsed.same p.room hs.1 k.2).after p.grow
      · exact absurd r3 ‹_›
theorem delete_eq (n : Nat) {i x l t} (c : names[(bget w (i + 1)).toNat]? = some x) (nx : At ws (i + 3) l) (rm : roomT t) : Parsed ws (IsS names h) t (simpleAt n (.op "delete" :: .name x :: l)) (deleteAt n i w t) := by
  have ob := nx.isOp W sh "[" 51 (by decide)
  rw [deleteAt]; dsimp only; rw [bne, ob]
  by_cases q : l.head? = some (.op "[")
  · obtain ⟨l, rfl⟩ := headOp q
    have nx2 := (nx.word W sh).2
    rw [show i + 3 + 3 = i + 6 by rw [UInt64.add_assoc]; rfl] at nx2
    rw [if_neg (by simp)]
    have sp : simpleAt n (.op "delete" :: .name x :: .op "[" :: l) = match argsAt n true l with
        | some (i, .op "]" :: l) => some (.delete x (some i), l)
        | _ => none := rfl
    have p : Parsed ws (IsArgs names h) t _ (valueAt n 2 1 0 0 0 (i + 6) w t) := (value_eq W sh n).2.2 true _ l t nx2 rm
    refine Parsed.step p (fun e => by rw [sp, e]) fun es l1 e hs hl rm1 => ?_
    rw [bne, hl.isOp W sh "]" 52 (by decide)]
    by_cases q : l1.head? = some (.op "]")
    · obtain ⟨l1, rfl⟩ := headOp q
      have sp2 : simpleAt n (.op "delete" :: .name x :: .op "[" :: l) = some (.delete x (some es), l1) := by rw [sp, e]; rfl
      rw [sp2, if_neg (by simp)]
      exact Parsed.node rm1 (hl.word W sh).2 fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, c, hs.1.grow g hT, hs.2.1⟩
    · rw [if_pos (by simp [q])]
      have : simpleAt n (.op "delete" :: .name x :: .op "[" :: l) = none := by rw [sp, e]; split <;> simp_all
      rw [this]; exact Parsed.fail rm1
  · rw [if_pos (by simp [q])]
    have sp : simpleAt n (.op "delete" :: .name x :: l) = some (.delete x none, l) := by
      have := fun l' (e : l = .op "[" :: l') => q (by rw [e]; rfl)
      rw [simpleAt.eq_def]; split <;> simp_all
    rw [sp]
    have p : Parsed ws (IsL names h) t (some ([], l)) (node t (i + 3) 21 0 0 0) := Parsed.node rm nx fun T k g hT _ nd => by rw [IsL]; exact ⟨_, _, _, nd⟩
    refine Parsed.step p (fun e => by cases e) fun y l1 e hy _ rm1 => ?_
    cases e
    exact Parsed.node rm1 nx fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, c, hy.grow g hT⟩
theorem simple_eq (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsS names h) t (simpleAt n l) (simpleS n i w t) := by
  have k := al.isOp W sh "print" 30 (by decide)
  have k' := al.isOp W sh "printf" 31 (by decide)
  have kd := al.isOp W sh "delete" 29 (by decide)
  rw [simpleS, k, k', kd]
  by_cases del : ∃ x l2, l = .op "delete" :: .name x :: l2
  · obtain ⟨x, l, rfl⟩ := del
    have nx := (al.word W sh).2
    obtain ⟨⟨c3, c4⟩, n2⟩ := nx.word W sh
    rw [c3, if_pos (by simp)]; exact delete_eq W sh n c4 n2 rm
  rw [if_neg (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; rintro ⟨a, b⟩
    obtain ⟨l, rfl⟩ := headOp a
    have nx := (al.word W sh).2
    cases nx.kind W sh with
    | name x l2 => exact del ⟨_, _, rfl⟩
    | none d => rw [d] at b; exact absurd b (by decide)
    | num _ _ d => rw [d] at b; exact absurd b (by decide)
    | str _ _ d => rw [d] at b; exact absurd b (by decide)
    | ere _ _ _ d => rw [d] at b; exact absurd b (by decide)
    | fn _ _ d => rw [d] at b; exact absurd b (by decide)
    | op _ _ d => have k16 := (opCodes_ok _ d).1; simp only at k16; rw [b] at k16; exact absurd k16 (by decide))]
  by_cases q : l.head? = some (.op "print")
  · obtain ⟨l, rfl⟩ := headOp q
    rw [if_pos (by simp), show decide ((Word.op "print" :: l).head? = some (.op "printf")) = false by simp]
    simp only [Bool.false_eq_true, if_false, show ((30 : UInt64) == 42) = false from rfl, Bool.false_and]
    have : simpleAt n (.op "print" :: l) = (printArgs n l).map fun (es, l) => (.print es, l) := rfl
    rw [this]
    refine Parsed.step (printAt_eq W sh n (al.word W sh).2 rm) (fun e => by rw [e]; rfl) fun es l1 e hs hl rm1 => ?_
    rw [e]; exact Parsed.node rm1 hl fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, hs.grow g hT⟩
  by_cases q' : l.head? = some (.op "printf")
  · obtain ⟨l, rfl⟩ := headOp q'
    rw [if_pos (by simp), show decide ((Word.op "printf" :: l).head? = some (.op "printf")) = true by simp]
    simp only [if_true, show ((42 : UInt64) == 42) = true from rfl, Bool.true_and]
    have : simpleAt n (.op "printf" :: l) = (printArgs n l).bind fun (es, l) => if es.isEmpty then none else some (.printf es, l) := rfl
    rw [this]
    refine Parsed.step (printAt_eq W sh n (al.word W sh).2 rm) (fun e => by rw [e]; rfl) fun es l1 e hs hl rm1 => ?_
    rw [e]; dsimp only [Option.bind_some]
    cases es with
    | nil =>
      have e21 := hs; rw [IsL] at e21; obtain ⟨_, _, _, nd⟩ := e21
      rw [if_pos (show (bget _ _ == 21) = true by rw [nd.2.1]; rfl)]; exact Parsed.fail rm1
    | cons x es =>
      have e20 := hs; rw [IsL] at e20; obtain ⟨_, _, _, nd, _⟩ := e20
      rw [if_neg (show ¬ (bget _ _ == 21) = true by rw [nd.2.1]; decide), if_neg (by simp)]
      exact Parsed.node rm1 hl fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, hs.grow g hT, by simp⟩
  · rw [if_neg (by simp [q, q'])]
    have : simpleAt n l = (exprAt n true true 0 l).map fun (e, l) => (.expr e, l) := by
      have := fun x l2 (e : l = .op "delete" :: .name x :: l2) => del ⟨x, l2, e⟩
      rw [simpleAt.eq_def]; split <;> simp_all
    rw [this]
    refine Parsed.step (value0 W sh n al rm) (fun e => by rw [e]; rfl) fun x l1 e hx hl rm1 => ?_
    rw [e]; exact Parsed.node rm1 hl fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, hx.grow g hT⟩
theorem none_eq {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsS names h) t (some (.block [], l)) (node t i 33 0 0 0) := Parsed.node rm al fun T k g hT _ nd => by rw [IsS, IsB]; exact ⟨_, _, _, nd⟩
theorem first_part_eq (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsS names h) t (firstOf n l) (firstPart n i w t) := by
  have k := word_at W sh al ";" 53 (by decide)
  rw [firstPart, firstOf]
  cases ha : after' ";" l with
  | some l' => rw [ha] at k; rw [k.1, if_pos rfl]; exact none_eq W sh k.2 rm
  | none => rw [ha] at k; rw [show (bget w i == 53) = false from k, if_neg (by decide)]; exact closed_eq W sh (simple_eq W sh n al rm) ";" 53 (by decide)
theorem step_eq (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsS names h) t (stepOf n l) (stepPart n i w t) := by
  have k := word_at W sh al ")" 50 (by decide)
  rw [stepPart, stepOf]
  cases ha : after' ")" l with
  | some l' => rw [ha] at k; rw [k.1, if_pos rfl]; exact none_eq W sh k.2 rm
  | none => rw [ha] at k; rw [show (bget w i == 50) = false from k, if_neg (by decide)]; exact closed_eq W sh (simple_eq W sh n al rm) ")" 50 (by decide)
theorem test_eq (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsE names h) t (testOf n l) (testPart n i w t) := by
  have k := word_at W sh al ";" 53 (by decide)
  rw [testPart, testOf]
  cases ha : after' ";" l with
  | some l' => rw [ha] at k; rw [k.1, if_pos rfl]; exact Parsed.node rm k.2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, by decide, by decide⟩
  | none => rw [ha] at k; rw [show (bget w i == 53) = false from k, if_neg (by decide)]; exact closed_eq W sh (value0 W sh n al rm) ";" 53 (by decide)
theorem over_eq {i l} (al : At ws i l) : At ws (overStop i w) (overEnd l) := by
  have a2 := skipNl_eq W sh al
  have k := word_at W sh a2 ";" 53 (by decide)
  rw [overStop, overEnd]
  cases ha : after' ";" (newlines l) with
  | some l' => rw [ha] at k; rw [k.1, if_pos rfl]; exact skipNl_eq W sh k.2
  | none => rw [ha] at k; rw [show (bget w (skipNl i w) == 53) = false from k, if_neg (by decide)]; exact a2
/-- the head of a `for`: its three parts in a node of their own -/
def IsHead (names : List Bytes) (h T : Buf) (x : Stmt × Expr × Stmt) (k : UInt64) : Prop := ∃ a b d, Node T k 0 a b d ∧ IsS names h T x.1 a ∧ IsE names h T x.2.1 b ∧ IsS names h T x.2.2 d
theorem head_eq (n : Nat) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsHead names h) t ((firstOf n l).bind fun (i, l) => (testOf n (newlines l)).bind fun (c, l) => (stepOf n (newlines l)).map fun (s, l) => ((i, c, s), l)) (head1 n i w t) := by
  rw [head1]; dsimp only
  have p1 := first_part_eq W sh n al rm
  refine Parsed.step p1 (fun e => by rw [e]; rfl) fun a l1 e1 ha hl1 rm1 => ?_
  rw [e1]; simp only [Option.bind_some]
  have p2 := test_eq W sh n (skipNl_eq W sh hl1) rm1
  refine Parsed.step p2 (fun e => by rw [e]; rfl) fun c l2 e2 hc hl2 rm2 => ?_
  rw [e2]; simp only [Option.bind_some]
  have p3 := step_eq W sh n (skipNl_eq W sh hl2) rm2
  refine Parsed.step p3 (fun e => by rw [e]; rfl) fun s l3 e3 hs hl3 rm3 => ?_
  rw [e3]
  exact Parsed.node rm3 hl3 fun T k g hT _ nd => ⟨_, _, _, nd, ha.grow ((p2.grow.trans p3.grow).trans g) hT, hc.grow (p3.grow.trans g) hT, hs.grow g hT⟩
end
