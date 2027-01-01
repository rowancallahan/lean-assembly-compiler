-- uses: TreeLevels
/-! ### Values: `valueAt` is `exprAt`, `moreOf` and `argsAt` of the specification -/
theorem Parsed.step {ws R t o r R'} {o' : Option (β × List Word)} {F : Tree} (p : Parsed (α := α) ws R t o r) (no : o = none → o' = none)
    (more : ∀ x l, o = some (x, l) → R r.t x r.k → At ws r.i l → roomT r.t → Parsed ws R' r.t o' F) : Parsed ws R' t o' (if r.ok != 1 then r else F) := by
  by_cases q : (r.ok != 1) = true
  · rw [if_pos q]; exact p.stop q no
  · rw [if_neg q]; have q : r.ok = 1 := by simpa using q
    obtain ⟨x, l, h1, h2, h3⟩ := p.fine q
    exact (more x l h1 h2 h3 p.room).after p.grow
theorem Parsed.this {ws R t o r x l} (p : Parsed (α := α) ws R t o r) (e : o = some (x, l)) : Parsed ws R r.t (some (x, l)) r := e ▸ ⟨List.prefix_refl _, p.room, p.small, p.refused, p.fine⟩
theorem Parsed.same {ws R t k i l} {x : α} (rm : roomT t) (h : R t x k) (a : At ws i l) : Parsed ws R t (some (x, l)) ⟨t, i, k, 1⟩ :=
  ⟨List.prefix_refl _, rm, .inr (.inl rfl), fun z => absurd (show (1 : UInt64) = 0 from z) (by decide), fun _ => ⟨x, l, rfl, h, a⟩⟩
theorem headOp {l : List Word} {s} (h : l.head? = some (.op s)) : ∃ l', l = .op s :: l' := by cases l with | nil => cases h | cons x l => simp at h; exact ⟨l, by rw [h]⟩
theorem roomT.lt {T : Buf} (h : roomT T) : T.length < 2 ^ 32 := by unfold roomT at h; omega
def b1 (b : Bool) : UInt64 := if b then 1 else 0
/-- one or more values; there are not more than the buffer has numbers -/
def IsArgs (names : List Bytes) (h T : Buf) (es : List Expr) (k : UInt64) : Prop := IsL names h T es k ∧ es ≠ [] ∧ es.length ≤ T.length
theorem IsArgs.count {names h T es k} (p : IsArgs names h T es k) : (bget T (k + 3)).toNat = es.length ∧ ∃ e es', es = e :: es' ∧ IsE names h T e (bget T (k + 1)) := by
  obtain ⟨p, q, _⟩ := p
  cases es with
  | nil => exact absurd rfl q
  | cons e es => rw [IsL] at p; obtain ⟨a, b, d, n, c, x, _⟩ := p; rw [n.2.2.2.2, n.2.2.1]; exact ⟨by rw [c]; rfl, e, es, rfl, x⟩
theorem assign_ok : ∀ p ∈ opCodes, assignCode p.2 = ((assignOp p.1).map fun o => assignCode' o + 1).getD 0 := by decide
theorem compare_ok : ∀ gt : Bool, ∀ p ∈ opCodes, compareCode (b1 gt) p.2 = ((cmpOp gt p.1).map fun o => o.code + 1).getD 0 := by decide
theorem begins_ok : ∀ p ∈ opCodes, (beginsValue p.2 == 1) = begins [.op p.1] := by decide
theorem sign_ok : ∀ p ∈ opCodes, signNode p.2 = if p.1 = "-" then 14 else if p.1 = "+" then 15 else if p.1 = "!" then 10 else 0 := by decide
theorem arity_ok (i : UInt64) (hi : i.toNat < 11) (f : String) (hf : fnCodes[i.toNat]? = some f) (d : UInt64) (hd : 1 ≤ d.toNat) : (takes i d == 1) = arity f d.toNat := by
  have e : ∀ m : UInt64, (d == m) = decide (d.toNat = m.toNat) := by intro m; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]
  have hh : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by simp only [← UInt64.toNat_inj, UInt64.reduceToNat]; omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hf <;> simp only [takes, arity, e, UInt64.reduceToNat]
  · by_cases q : d.toNat = 1
    · simp [q]
    · have : ¬ d.toNat ≤ 1 := by omega
      simp [q, this]
  · by_cases q : d.toNat = 2 <;> by_cases q' : d.toNat = 3 <;> simp [q, q']
  · by_cases q : d.toNat = 2 <;> simp [q]
  all_goals (by_cases q : d.toNat = 1 <;> by_cases q2 : d.toNat = 2 <;> by_cases q' : d.toNat = 3 <;> simp [q, q2, q', hd])
theorem row_or : ∀ p ∈ opCodes, rowNode 1 p.2 = if p.1 = "||" then 8 else 0 := by decide
theorem row_and : ∀ p ∈ opCodes, rowNode 2 p.2 = if p.1 = "&&" then 9 else 0 := by decide
theorem row_34 : ∀ p ∈ opCodes, rowNode 3 p.2 = 0 ∧ rowNode 4 p.2 = (if p.1 = "~" ∨ p.1 = "!~" then 19 else 0) ∧ (p.2 == 65) = decide (p.1 = "!~") := by decide
/-- only on level 4 the number of `!~` means something -/
theorem row_65 : ∀ lv ∈ rows, lv ≠ 4 → rowNode lv 65 = 0 := by decide
theorem row_cat : ∀ p ∈ opCodes, rowNode 6 p.2 = if begins [.op p.1] then 12 else 0 := by decide
theorem row_7 : ∀ p ∈ opCodes, rowNode 7 p.2 = (if p.1 = "+" ∨ p.1 = "-" then 13 else 0) ∧ (p.1 = "+" → rowCode 7 p.2 - 1 = 0) ∧ (p.1 = "-" → rowCode 7 p.2 - 1 = 1) := by decide
theorem row_8 : ∀ p ∈ opCodes, rowNode 8 p.2 = (if p.1 = "*" ∨ p.1 = "/" ∨ p.1 = "%" then 13 else 0) ∧ (p.1 = "*" → rowCode 8 p.2 - 1 = 2) ∧ (p.1 = "/" → rowCode 8 p.2 - 1 = 3) ∧ (p.1 = "%" → rowCode 8 p.2 - 1 = 4) := by decide
/-- what is no sign begins no operation -/
theorem row_low : ∀ c ∈ ([0, 1, 2, 3, 4, 5] : List UInt64), ∀ lv ∈ ([1, 2, 3, 4, 7, 8] : List UInt64), rowNode lv c = 0 := by decide
section
variable {names : List Bytes} {h w : Buf} {ws : List Word} (W : Words names h w ws) (sh : Short w)
/-- what is proved for all levels at once: with n steps left -/
def GoodE (names : List Bytes) (h w : Buf) (ws : List Word) (n : Nat) : Prop := ∀ (gt eq : Bool) (lv : Nat) (u i : UInt64) (l : List Word) (t : Buf), lv ≤ 12 → u = lv.toUInt64 → At ws i l → roomT t →
  Parsed ws (IsE names h) t (exprAt n gt eq lv l) (valueAt n 0 (b1 gt) (b1 eq) u 0 i w t)
def GoodM (names : List Bytes) (h w : Buf) (ws : List Word) (n : Nat) : Prop := ∀ (gt : Bool) (lv : Nat) (u a i : UInt64) (e : Expr) (l : List Word) (t : Buf), u ∈ rows → u = lv.toUInt64 → lv ≤ 12 → At ws i l → roomT t → IsE names h t e a →
  Parsed ws (IsE names h) t (moreOf n gt lv e l) (valueAt n 1 (b1 gt) 0 u a i w t)
def GoodL (names : List Bytes) (h w : Buf) (ws : List Word) (n : Nat) : Prop := ∀ (gt : Bool) (i : UInt64) (l : List Word) (t : Buf), At ws i l → roomT t →
  Parsed ws (IsArgs names h) t (argsAt n gt l) (valueAt n 2 (b1 gt) 0 0 0 i w t)
include W sh
omit W sh in
/-- the last value of a list -/
theorem last_eq {i l t a x} (rm : roomT t) (hx : IsE names h t x a) (hl : At ws i l) : Parsed ws (IsArgs names h) t (some ([x], l)) (lastValue a i t) := by
  rw [lastValue]
  obtain ⟨g1, g2, g3⟩ := node_eq t i 21 0 0 0 rm
  generalize node t i 21 0 0 0 = z at g1 g2 g3 ⊢
  by_cases c : (z.ok != 1) = true
  · rw [if_pos c]; exact ⟨g1, g2, by rcases g3 with g | g; exact .inr (.inr g); exact .inr (.inl g.1), fun y => by rcases g3 with g | g <;> simp_all, fun y => by simp_all⟩
  · rw [if_neg c]
    rcases g3 with g | ⟨_, g4, g5, _⟩
    · rw [g] at c; exact absurd rfl c
    refine (Parsed.node g2 hl fun T k g hT lt nd => ⟨?_, by simp, by simp; omega⟩).after g1
    rw [IsL]; refine ⟨_, _, _, nd, rfl, hx.grow (g1.trans g) hT, ?_⟩
    rw [IsL]; exact ⟨_, _, _, g5.grow g hT⟩
theorem list_step {n} (E : GoodE names h w ws n) (L : GoodL names h w ws n) : GoodL names h w ws (n + 1) := by
  intro gt i l t a rm
  have sp : argsAt (n + 1) gt l = match exprAt n gt true 0 l with
      | some (e, .op "," :: l) => (argsAt n gt (newlines l)).map fun (es, l) => (e :: es, l)
      | some (e, l) => some ([e], l)
      | none => none := by rfl
  rw [valueAt_list, sp]
  have p := E gt true 0 0 i l t (by omega) rfl a rm
  refine Parsed.step p (fun e => by rw [e]) fun x l e hx hl rm => ?_
  rw [e, bne, hl.isOp W sh "," 54 (by decide)]
  generalize valueAt n 0 (b1 gt) 1 0 0 i w t = r at *
  by_cases q : l.head? = some (.op ",")
  · obtain ⟨l, rfl⟩ := headOp q
    rw [if_neg (by simp)]
    show Parsed ws (IsArgs names h) r.t ((argsAt n gt (newlines l)).map fun (es, l) => (x :: es, l)) _
    refine Parsed.step (L gt _ _ r.t (skipNl_eq W sh (hl.word W sh).2) rm) (fun e => by rw [e]; rfl) fun es l e hs hl' rm' => ?_
    rw [e]
    generalize hq : valueAt n 2 (b1 gt) 0 0 0 (skipNl (r.i + 3) w) w r.t = q at *
    have gq : r.t <+: q.t := by rw [← hq]; exact (L gt _ _ r.t (skipNl_eq W sh (hl.word W sh).2) rm).grow
    have cn := hs.count.1
    refine Parsed.node rm' hl' fun T k g hT lt nd => ⟨?_, by simp, ?_⟩
    · rw [IsL]; refine ⟨_, _, _, nd, ?_, hx.grow (gq.trans g) hT, hs.1.grow g hT⟩
      rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; have := hs.2.2; have := rm'.lt; omega), cn]; rfl
    · have := hs.2.2; simp only [List.length_cons]; omega
  · rw [if_pos (by simp [q])]
    split
    · rename_i h; cases h; exact absurd rfl q
    · rename_i h; cases h
      exact last_eq rm hx hl
    · rename_i h; cases h
/-- a second value on the same level, a new node, and so on -/
theorem two_step {n} (E : GoodE names h w ws n) (M : GoodM names h w ws n) (gt : Bool) (lv : Nat) (u a i j : UInt64) (e : Expr) (l : List Word) (t : Buf) (f : Expr → Expr) (g d : UInt64)
    (hu : u ∈ rows) (e1 : u = lv.toUInt64) (e2 : u + 1 = (lv + 1).toUInt64) (e3 : (if u < 5 then 1 else 0 : UInt64) = b1 (lv < 5)) (l12 : lv < 12) (u4 : u ≠ 4) (aj : At ws j l) (rm : roomT t) (he : IsE names h t e a)
    (hf : ∀ (T : Buf) (k b : UInt64) (x : Expr), Node T k g a b d → IsE names h T e a → IsE names h T x b → IsE names h T (f x) k) :
    Parsed ws (IsE names h) t ((exprAt n gt (lv < 5) (lv + 1) l).bind fun (b, l) => moreOf n gt lv (f b) l)
      (let r := valueAt n 0 (b1 gt) (if u < 5 then 1 else 0) (u + 1) 0 j w t
       if r.ok != 1 then r else let q := node r.t r.i g a r.k d; if q.ok != 1 || u == 4 then q else valueAt n 1 (b1 gt) 0 u q.k r.i w q.t) := by
  dsimp only; rw [e3, show (u == 4) = false by simpa using u4]; simp only [Bool.or_false]
  have p := E gt (lv < 5) (lv + 1) (u + 1) j l t (by omega) e2 aj rm
  refine Parsed.step p (fun e => by rw [e]; rfl) fun x l e' hx hl rm' => ?_
  have g0 := p.grow
  rw [e']; simp only [Option.bind_some]
  generalize valueAt n 0 (b1 gt) (b1 (lv < 5)) (u + 1) 0 j w t = r at *
  have nd : Parsed ws (IsE names h) r.t (some (f x, l)) (node r.t r.i g a r.k d) := Parsed.node rm' hl fun T k g hT _ nd => hf T k r.k x nd (he.grow (g0.trans g) hT) (hx.grow g hT)
  generalize node r.t r.i g a r.k d = q at nd ⊢
  by_cases c : (q.ok != 1) = true
  · rw [if_pos c]; exact nd.stop c (fun e => by cases e)
  · rw [if_neg c]
    obtain ⟨y, l', h1, h2, h3⟩ := nd.fine (by simpa using c)
    cases h1
    exact (M gt lv u q.k r.i (f x) l q.t hu e1 (by omega) hl nd.room h2).after nd.grow
theorem more_step {n} (E : GoodE names h w ws n) (M : GoodM names h w ws n) : GoodM names h w ws (n + 1) := by
  intro gt lv u a i e l t hu e1 l12 al rm he
  have K := al.kind W sh
  -- nothing follows
  have oin := al.isOp W sh "in" 24 (by decide)
  have noin : ¬ (u = 3 ∧ l.head? = some (.op "in") ∧ (bget w (i + 3) == 3) = true) → (u == 3 && bget w i == 24 && bget w (i + 3) == 3) = false := by
    intro H; rw [oin, Bool.eq_false_iff]; intro z; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at z; exact H ⟨z.1.1, z.1.2, by rw [z.2]; rfl⟩
  have stop : rowNode u (bget w i) = 0 → moreOf (n + 1) gt lv e l = some (e, l) → (H : ¬ (u = 3 ∧ l.head? = some (.op "in") ∧ (bget w (i + 3) == 3) = true) := by simp (decide := true)) → Parsed ws (IsE names h) t (moreOf (n + 1) gt lv e l) (valueAt (n + 1) 1 (b1 gt) 0 u a i w t) := by
    intro h1 h2 H; rw [valueAt_more _ _ _ _ _ _ _ _ (noin H), h2]; dsimp only; rw [h1, if_pos (by decide)]; exact Parsed.same rm he al
  have go : ∀ (j : UInt64) (l' : List Word) (f : Expr → Expr) (g d : UInt64), rowNode u (bget w i) = g → u ≠ 4 → g ≠ 0 → (if g == 13 then rowCode u (bget w i) - 1 else 0) = d → (if u == 6 then i else if u < 3 then skipNl (i + 3) w else i + 3) = j → At ws j l' →
      moreOf (n + 1) gt lv e l = ((exprAt n gt (lv < 5) (lv + 1) l').bind fun (b, l) => moreOf n gt lv (f b) l) →
      (∀ (T : Buf) (k b : UInt64) (x : Expr), Node T k g a b d → IsE names h T e a → IsE names h T x b → IsE names h T (f x) k) → (H : u ≠ 3 := by decide) →
      Parsed ws (IsE names h) t (moreOf (n + 1) gt lv e l) (valueAt (n + 1) 1 (b1 gt) 0 u a i w t) := by
    intro j l' f g d h1 u4 h2 h3 h4 aj h5 h6 u3
    have c65 : (bget w i == 65) = false := by rw [beq_eq_false_iff_ne]; intro z; rw [z, row_65 u hu u4] at h1; exact h2 h1.symm
    rw [valueAt_more _ _ _ _ _ _ _ _ (noin fun z => u3 z.1), h5]; dsimp only; rw [h1, if_neg (by simpa using h2), c65, if_neg (by decide : ¬ false = true), h3, h4]
    have facts : u + 1 = (lv + 1).toUInt64 ∧ (if u < 5 then 1 else 0 : UInt64) = b1 (lv < 5) ∧ lv < 12 := by
      have hl : lv ∈ [1, 2, 3, 4, 6, 7, 8] := by
        have : u.toNat = lv := by rw [e1]; simp; omega
        simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [← this]; decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [e1]; decide)
    exact two_step W sh E M gt lv u a i j e l' t f g d hu e1 facts.1 facts.2.1 facts.2.2 u4 aj rm he h6
  have low : ∀ c : UInt64, bget w i = c → c ∈ ([0, 1, 2, 3, 4, 5] : List UInt64) → u ≠ 6 → rowNode u (bget w i) = 0 := by
    intro c hc hm hu6; rw [hc]; refine row_low c hm u ?_
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; rcases hu with r | r | r | r | r | r | r
    · exact .inl r
    · exact .inr (.inl r)
    · exact .inr (.inr (.inl r))
    · exact .inr (.inr (.inr (.inl r)))
    · exact absurd r hu6
    · exact .inr (.inr (.inr (.inr (.inl r))))
    · exact .inr (.inr (.inr (.inr (.inr r))))
  have lu : u.toNat = lv := by rw [e1]; simp; omega
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hu
  -- a sign that means something on this level, or nothing
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [UInt64.reduceToNat] at lu; subst lu)
  · -- ||
    cases K with
    | op s l c nx =>
      have R := row_or _ c; dsimp only at R
      by_cases q : s = "||"
      · subst q; rw [if_pos rfl] at R
        exact go (skipNl (i + 3) w) (newlines l) (.or e) 8 0 R (by decide) (by decide) rfl rfl (skipNl_eq W sh nx) rfl fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, _, nd, h1, h2⟩
      · rw [if_neg q] at R
        exact stop R (by rw [moreOf.eq_def]; dsimp only; split <;> first | rfl | (rename_i h _; injections; simp_all) | simp_all)
    | none c => exact stop (low 0 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | num _ _ c => exact stop (low 1 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | str _ _ c => exact stop (low 2 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | ere _ _ _ c => exact stop (low 5 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | name _ _ c => exact stop (low 3 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | fn _ _ c => exact stop (low 4 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
  · -- &&
    cases K with
    | op s l c nx =>
      have R := row_and _ c; dsimp only at R
      by_cases q : s = "&&"
      · subst q; rw [if_pos rfl] at R
        exact go (skipNl (i + 3) w) (newlines l) (.and e) 9 0 R (by decide) (by decide) rfl rfl (skipNl_eq W sh nx) rfl fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, _, nd, h1, h2⟩
      · rw [if_neg q] at R
        exact stop R (by rw [moreOf.eq_def]; dsimp only; split <;> first | rfl | (rename_i h _; injections; simp_all) | simp_all)
    | none c => exact stop (low 0 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | num _ _ c => exact stop (low 1 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | str _ _ c => exact stop (low 2 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | ere _ _ _ c => exact stop (low 5 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | name _ _ c => exact stop (low 3 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | fn _ _ c => exact stop (low 4 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
  · cases K with
    | op s l c nx =>
      obtain ⟨R1, R2, R4⟩ := row_34 _ c; dsimp only at R1 R2 R4
      by_cases q : s = "in"
      · subst q
        cases nx.kind W sh with
        | name x l c3 cx nx2 =>
          have c24 : bget w i = 24 := by simpa using oin
          have i6 : i + 3 + 3 = i + 6 := by rw [UInt64.add_assoc]; rfl
          have i4 : i + 3 + 1 = i + 4 := by rw [UInt64.add_assoc]; rfl
          rw [i6] at nx2; rw [i4] at cx
          rw [valueAt_in _ _ _ _ _ _ _ c24 c3, show moreOf (n + 1) gt 3 e (.op "in" :: .name x :: l) = moreOf n gt 3 (.isIn [e] x) l from rfl]
          dsimp only
          refine Parsed.step (last_eq rm he al) (fun z => by cases z) fun es l1 e1 hs _ rm1 => ?_
          cases e1
          have nd : Parsed ws (IsE names h) _ (some (.isIn [e] x, l)) (node (lastValue a i t).t (i + 6) 23 (bget w (i + 4)) (lastValue a i t).k 0) :=
            Parsed.node rm1 nx2 fun T k g hT _ nd => by rw [IsE]; exact ⟨_, _, _, nd, cx, hs.1.grow g hT, by simp⟩
          refine Parsed.step nd (fun z => by cases z) fun y l2 e2 hy hl2 rm2 => ?_
          cases e2
          exact M gt 3 3 _ _ _ _ _ (by decide) rfl (by omega) nx2 rm2 hy
        | none d => exact stop R1 rfl (by rw [d]; simp (decide := true))
        | num _ _ d => exact stop R1 rfl (by rw [d]; simp (decide := true))
        | str _ _ d => exact stop R1 rfl (by rw [d]; simp (decide := true))
        | ere _ _ _ d => exact stop R1 rfl (by rw [d]; simp (decide := true))
        | fn _ _ d => exact stop R1 rfl (by rw [d]; simp (decide := true))
        | op _ _ d => exact stop R1 rfl (by have k16 := (opCodes_ok _ d).1; simp only at k16; rintro ⟨_, _, z⟩; rw [beq_iff_eq] at z; rw [z] at k16; exact absurd k16 (by decide))
      exact stop R1 (by rw [moreOf.eq_def]; dsimp only; split <;> first | rfl | (rename_i h _; injections; simp_all) | simp_all) (by simp [q])
    | none c => exact stop (low 0 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | num _ _ c => exact stop (low 1 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | str _ _ c => exact stop (low 2 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | ere _ _ _ c => exact stop (low 5 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | name _ _ c => exact stop (low 3 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | fn _ _ c => exact stop (low 4 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
  · cases K with
    | op s l c nx =>
      obtain ⟨R1, R2, R4⟩ := row_34 _ c; dsimp only at R1 R2 R4
      have fit : ∀ no : Bool, rowNode 4 (bget w i) = 19 → (bget w i == 65) = no → moreOf (n + 1) gt 4 e (.op s :: l) = ((exprAt n gt true 5 l).map fun (b, l) => (.fits no e b, l)) →
          Parsed ws (IsE names h) t (moreOf (n + 1) gt 4 e (.op s :: l)) (valueAt (n + 1) 1 (b1 gt) 0 4 a i w t) := by
        intro no h1 h2 h3
        rw [valueAt_more _ _ _ _ _ _ _ _ (noin fun z => absurd z.1 (by decide)), h3]; dsimp only
        rw [h1, h2, if_neg (by decide : ¬ ((19 : UInt64) == 0) = true), if_neg (by decide : ¬ ((19 : UInt64) == 13) = true),
          show valueAt n 0 (b1 gt) (if (4 : UInt64) < 5 then 1 else 0) (4 + 1) 0 (if ((4 : UInt64) == 6) = true then i else if (4 : UInt64) < 3 then skipNl (i + 3) w else i + 3) w t = valueAt n 0 (b1 gt) (b1 true) 5 0 (i + 3) w t from rfl]
        have p := E gt true 5 5 (i + 3) l t (by omega) rfl nx rm
        refine Parsed.step p (fun e => by rw [e]; rfl) fun x l e' hx hl rm' => ?_
        have g0 := p.grow
        rw [e']
        generalize valueAt n 0 (b1 gt) (b1 true) 5 0 (i + 3) w t = r at *
        rw [show ∀ (q : Tree) (z : Tree), (if q.ok != 1 || (4 : UInt64) == 4 then q else z) = q from fun q z => if_pos (by simp)]
        exact Parsed.node rm' hl fun T k g hT _ nd => by
          rw [IsE]; exact ⟨a, r.k, by cases no <;> exact nd, he.grow (g0.trans g) hT, hx.grow g hT⟩
      by_cases q1 : s = "~"
      · subst q1; exact fit false (by rw [R2]; rfl) (by rw [R4]; rfl) rfl
      by_cases q2 : s = "!~"
      · subst q2; exact fit true (by rw [R2]; rfl) (by rw [R4]; rfl) rfl
      rw [if_neg (by simp [q1, q2])] at R2
      exact stop R2 (by rw [moreOf.eq_def]; dsimp only; split <;> first | rfl | (rename_i h _; injections; simp_all) | simp_all)
    | none c => exact stop (low 0 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | num _ _ c => exact stop (low 1 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | str _ _ c => exact stop (low 2 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | ere _ _ _ c => exact stop (low 5 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | name _ _ c => exact stop (low 3 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | fn _ _ c => exact stop (low 4 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
  · -- side by side
    have yes : begins l = true → rowNode 6 (bget w i) = 12 → Parsed ws (IsE names h) t (moreOf (n + 1) gt 6 e l) (valueAt (n + 1) 1 (b1 gt) 0 6 a i w t) := by
      intro hl R
      exact go i l (.cat e) 12 0 R (by decide) (by decide) rfl rfl al (by rw [moreOf.eq_def]; simp only [hl, if_true]) fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, _, nd, h1, h2⟩
    have no : begins l = false → rowNode 6 (bget w i) = 0 → Parsed ws (IsE names h) t (moreOf (n + 1) gt 6 e l) (valueAt (n + 1) 1 (b1 gt) 0 6 a i w t) := by
      intro hl R; exact stop R (by rw [moreOf.eq_def]; simp only [hl, Bool.false_eq_true, if_false])
    cases K with
    | op s l c nx =>
      have R := row_cat _ c; dsimp only at R
      have same : begins (.op s :: l) = begins [.op s] := rfl
      cases q : begins [.op s] with
      | true => rw [q, if_pos rfl] at R; exact yes (by rw [same, q]) R
      | false => rw [q, if_neg (by decide)] at R; exact no (by rw [same, q]) R
    | none c => exact no rfl (by rw [c]; decide)
    | num _ _ c => exact yes rfl (by rw [c]; decide)
    | str _ _ c => exact yes rfl (by rw [c]; decide)
    | ere _ _ _ c => exact no rfl (by rw [c]; decide)
    | name _ _ c => exact yes rfl (by rw [c]; decide)
    | fn _ _ c => exact yes rfl (by rw [c]; decide)
  · cases K with
    | op s l c nx =>
      obtain ⟨R, D0, D1⟩ := row_7 _ c; dsimp only at R D0 D1
      by_cases q0 : s = "+"
      · subst q0; rw [if_pos (by decide)] at R
        exact go (i + 3) l (.calc' .add e) 13 0 R (by decide) (by decide) (D0 rfl) rfl nx rfl fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, nd, h1, h2⟩
      by_cases q1 : s = "-"
      · subst q1; rw [if_pos (by decide)] at R
        exact go (i + 3) l (.calc' .sub e) 13 1 R (by decide) (by decide) (D1 rfl) rfl nx rfl fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, nd, h1, h2⟩
      rw [if_neg (by simp [q0, q1])] at R
      exact stop R (by rw [moreOf.eq_def]; dsimp only; split <;> first | rfl | (rename_i h _; injections; simp_all) | simp_all)
    | none c => exact stop (low 0 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | num _ _ c => exact stop (low 1 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | str _ _ c => exact stop (low 2 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | ere _ _ _ c => exact stop (low 5 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | name _ _ c => exact stop (low 3 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | fn _ _ c => exact stop (low 4 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
  · cases K with
    | op s l c nx =>
      obtain ⟨R, D2, D3, D4⟩ := row_8 _ c; dsimp only at R D2 D3 D4
      by_cases q2 : s = "*"
      · subst q2; rw [if_pos (by decide)] at R
        exact go (i + 3) l (.calc' .mul e) 13 2 R (by decide) (by decide) (D2 rfl) rfl nx rfl fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, nd, h1, h2⟩
      by_cases q3 : s = "/"
      · subst q3; rw [if_pos (by decide)] at R
        exact go (i + 3) l (.calc' .div e) 13 3 R (by decide) (by decide) (D3 rfl) rfl nx rfl fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, nd, h1, h2⟩
      by_cases q4 : s = "%"
      · subst q4; rw [if_pos (by decide)] at R
        exact go (i + 3) l (.calc' .mod e) 13 4 R (by decide) (by decide) (D4 rfl) rfl nx rfl fun T k b x nd h1 h2 => by rw [IsE]; exact ⟨_, _, nd, h1, h2⟩
      rw [if_neg (by simp [q2, q3, q4])] at R
      exact stop R (by rw [moreOf.eq_def]; dsimp only; split <;> first | rfl | (rename_i h _; injections; simp_all) | simp_all)
    | none c => exact stop (low 0 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | num _ _ c => exact stop (low 1 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | str _ _ c => exact stop (low 2 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | ere _ _ _ c => exact stop (low 5 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | name _ _ c => exact stop (low 3 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
    | fn _ _ c => exact stop (low 4 c (by decide) (by decide)) (by rw [moreOf.eq_def]; rfl)
end
