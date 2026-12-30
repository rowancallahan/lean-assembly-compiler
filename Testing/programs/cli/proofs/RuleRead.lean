-- uses: TreeRules
/-! ### Rules -/
/-- the four numbers of a rule -/
def RuleIs (names : List Bytes) (h T : Buf) (c a b k : UInt64) (r : Rule) : Prop := IsS names h T r.act k ∧ match r.when' with
  | .begin => c = 1
  | .ends => c = 2
  | .always => c = 3
  | .expr x => c = 4 ∧ IsE names h T x a
  | .range x y => c = 5 ∧ IsE names h T x a ∧ IsE names h T y b
/-- the table of the rules -/
def RulesIn (names : List Bytes) (h T : Buf) : List Rule → Buf → Prop
  | [], l => l = []
  | r :: rs, l => ∃ c a b k l', l = c :: a :: b :: k :: l' ∧ RuleIs names h T c a b k r ∧ RulesIn names h T rs l'
theorem RuleIs.grow {names h} {T T' : Buf} (g : T <+: T') (hT : T'.length < 2 ^ 32) {c a b k r} (p : RuleIs names h T c a b k r) : RuleIs names h T' c a b k r := by
  obtain ⟨p1, p2⟩ := p
  refine ⟨p1.grow g hT, ?_⟩
  cases hw : r.when' <;> rw [hw] at p2
  · exact p2
  · exact p2
  · exact p2
  · exact ⟨p2.1, p2.2.grow g hT⟩
  · exact ⟨p2.1, p2.2.1.grow g hT, p2.2.2.grow g hT⟩
theorem RulesIn.grow {names h} {T T' : Buf} (g : T <+: T') (hT : T'.length < 2 ^ 32) : ∀ {rs : List Rule} {l}, RulesIn names h T rs l → RulesIn names h T' rs l
  | [], _, p => p
  | _ :: _, _, ⟨c, a, b, k, l', e, p, q⟩ => ⟨c, a, b, k, l', e, p.grow g hT, RulesIn.grow g hT q⟩
theorem RulesIn.push {names h T} {c a b k r} (p : RuleIs names h T c a b k r) : ∀ {rs : List Rule} {l}, RulesIn names h T rs l → RulesIn names h T (rs ++ [r]) (bpush (bpush (bpush (bpush l c) a) b) k)
  | [], _, q => ⟨c, a, b, k, [], by rw [show _ = [] from q]; rfl, p, rfl⟩
  | _ :: _, _, ⟨c', a', b', k', l', e, p', q⟩ => ⟨c', a', b', k', _, by rw [e]; rfl, p', RulesIn.push p q⟩
theorem RulesIn.length {names h T} : ∀ {rs : List Rule} {l}, RulesIn names h T rs l → l.length = 4 * rs.length
  | [], _, q => by rw [show _ = [] from q]; rfl
  | _ :: _, _, ⟨_, _, _, _, _, e, _, q⟩ => by rw [e]; simp only [List.length_cons]; rw [q.length]; omega
section
variable {names : List Bytes} {h w : Buf} {ws : List Word} (W : Words names h w ws) (sh : Short w)
include W sh
theorem action_eq (n : Nat) (g : Bool) {i l t} (al : At ws i l) (rm : roomT t) : Parsed ws (IsS names h) t (actionAt n g l) (actionP n (b1 g) i w t) := by
  have big : i.toNat + 7 < 2 ^ 64 := by obtain ⟨j, h1, h2, _⟩ := al; have := W.1; unfold Short at sh; omega
  have n1 : i + 1 ≠ 0 := by intro q; have := congrArg UInt64.toNat q; rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)] at this; simp at this
  rw [actionP, al.isOp W sh "{" 47 (by decide)]
  by_cases q : l.head? = some (.op "{")
  · rw [show actionAt n g l = stmtAt g n false l by rw [actionAt, if_pos q], if_pos (by simpa using q)]; exact (stmts_eq W sh n).1 g false i l t al rm
  rw [if_neg (by simpa using q)]
  cases g with
  | false => rw [show actionAt n false l = none by rw [actionAt, if_neg q]; rfl, if_pos (by decide)]; exact Parsed.fail rm
  | true =>
    rw [if_neg (by decide)]; dsimp only
    have sp : actionAt n true l = if l = [] then some (.print [], []) else (endStmt l).bind fun r => if r.head? = some (.op "}") then none else some (.print [], r) := by rw [actionAt, if_neg q]; rfl
    have empty : (bget w i == 0) = decide (l = []) := by
      cases al.kind W sh with
      | none c => rw [c]; rfl
      | num _ _ c => rw [c]; rfl
      | str _ _ c => rw [c]; rfl
      | ere _ _ _ c => rw [c]; rfl
      | name _ _ c => rw [c]; rfl
      | fn _ _ c => rw [c]; rfl
      | op s l c nx => have k16 := (opCodes_ok _ c).1; simp only [reduceCtorEq, decide_false]; rw [beq_eq_false_iff_ne]; intro q; simp only at k16; rw [q] at k16; simp at k16
    rw [empty]
    -- the line is printed
    have pr : ∀ j r, j ≠ 0 → At ws (j - 1) r → Parsed ws (IsS names h) t (some (.print [], r)) (if (j == 0) = true then noTree t else
        if (node t i 21 0 0 0).ok != 1 then node t i 21 0 0 0 else node (node t i 21 0 0 0).t (j - 1) 30 (node t i 21 0 0 0).k 0 0) := by
      intro j r hj a
      rw [if_neg (by simpa using hj)]
      have p : Parsed ws (IsL names h) t (some ([], l)) (node t i 21 0 0 0) := Parsed.node rm al fun T k g hT _ nd => by rw [IsL]; exact ⟨_, _, _, nd⟩
      refine Parsed.step p (fun e => by cases e) fun x l1 e hx hl rm1 => ?_
      cases e
      exact Parsed.node rm1 a fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, hx.grow g hT⟩
    by_cases e : l = []
    · subst e; rw [sp]; simp only [decide_true, if_true]
      exact pr (i + 1) [] n1 (by rw [show i + 1 - 1 = i by simp]; exact al)
    · simp only [e, decide_false, Bool.false_eq_true, if_false]
      have k := stopAt_eq W sh al
      rw [sp, if_neg e]
      cases he : endStmt l with
      | none => rw [he] at k; rw [show stopAt i w = 0 from k]; exact Parsed.fail rm
      | some r =>
        rw [he] at k; obtain ⟨k1, k2⟩ := k
        have c48 : (bget w (stopAt i w - 1) != 48) = !decide (r.head? = some (.op "}")) := by rw [bne, k2.isOp W sh "}" 48 (by decide)]
        rw [c48]; simp only [Option.bind_some]
        by_cases q : r.head? = some (.op "}")
        · rw [if_pos q]; simp only [q, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]; exact Parsed.fail rm
        · rw [if_neg q]; simp only [q, decide_false, Bool.not_false, Bool.and_true, show (stopAt i w != 0) = true by simpa using k1, if_true]; exact pr _ r k1 k2
/-- what the reader of rules answers; `ds`: the rules it has -/
structure Ruled (names : List Bytes) (h t : Buf) (ds : List Rule) (o : Option (List Rule)) (r : Rules) : Prop where
  grow : t <+: r.t
  room : roomT r.t
  few : bsize r.l ≤ 2000004 ∧ r.l.length ≤ 2000004
  small : r.ok = 0 ∨ r.ok = 1 ∨ r.ok = 3
  refused : r.ok = 0 → o = none
  fine : r.ok = 1 → ∃ rs, o = some rs ∧ RulesIn names h r.t (ds ++ rs) r.l
omit W sh in
theorem Ruled.stop {names h t t' ds l o ok'} (g : t <+: t') (rm : roomT t') (few : l.length ≤ 2000004) (s : ok' = 0 ∨ ok' = 1 ∨ ok' = 3) (q : (ok' != 1) = true) (no : ok' = 0 → o = none) : Ruled names h t ds o ⟨t', l, ok'⟩ :=
  ⟨g, rm, ⟨by rw [UInt64.le_iff_toNat_le, size_at l (by omega)]; exact few, few⟩, s, no, fun z => by dsimp only at z; rw [z] at q; exact absurd q (by decide)⟩
omit W sh in
theorem Ruled.after {names h t t' ds r1 o r} (p : Ruled names h t' (ds ++ [r1]) o r) (g : t <+: t') : Ruled names h t ds (o.map (r1 :: ·)) r :=
  ⟨g.trans p.grow, p.room, p.few, p.small, fun z => by rw [p.refused z]; rfl, fun z => by obtain ⟨rs, e, q⟩ := p.fine z; exact ⟨r1 :: rs, by rw [e]; rfl, by simpa using q⟩⟩
theorem rules_eq (n : Nat) : ∀ (i : UInt64) (l : List Word) (t T : Buf) (ds : List Rule), At ws i l → roomT t → T.length ≤ 2000004 → RulesIn names h t ds T → Ruled names h t ds (rulesAt n l) (rulesOf n i w t T) := by
  induction n with
  | zero => intro i l t T ds al rm few R; exact Ruled.stop (List.prefix_refl _) rm few (.inl rfl) (by decide) fun _ => rfl
  | succ n ih =>
    intro i l t T ds al rm few R
    have nl := al.isOp W sh "\n" 16 (by decide)
    have sc := al.isOp W sh ";" 53 (by decide)
    have bg := al.isOp W sh "BEGIN" 17 (by decide)
    have en := al.isOp W sh "END" 18 (by decide)
    have br := al.isOp W sh "{" 47 (by decide)
    have empty : (bget w i == 0) = decide (l = []) := by
      cases al.kind W sh with
      | none c => rw [c]; rfl
      | num _ _ c => rw [c]; rfl
      | str _ _ c => rw [c]; rfl
      | ere _ _ _ c => rw [c]; rfl
      | name _ _ c => rw [c]; rfl
      | fn _ _ c => rw [c]; rfl
      | op s l c nx => have k16 := (opCodes_ok _ c).1; simp only [reduceCtorEq, decide_false]; rw [beq_eq_false_iff_ne]; intro q; simp only at k16; rw [q] at k16; simp at k16
    rw [rulesOf]; dsimp only
    rw [empty, nl, sc, bg, en, br]
    by_cases q : l = []
    · subst q; rw [if_pos (by simp)]
      exact ⟨List.prefix_refl _, rm, ⟨by rw [UInt64.le_iff_toNat_le, size_at T (by omega)]; exact few, few⟩, .inr (.inl rfl), fun z => absurd (show (1 : UInt64) = 0 from z) (by decide), fun _ => ⟨[], rfl, by simpa using R⟩⟩
    rw [if_neg (by simp [q])]
    by_cases q1 : l.head? = some (.op "\n")
    · obtain ⟨l, rfl⟩ := headOp q1
      rw [if_pos (by simp)]; exact ih _ l t T ds (al.word W sh).2 rm few R
    by_cases q2 : l.head? = some (.op ";")
    · obtain ⟨l, rfl⟩ := headOp q2
      rw [if_pos (by simp)]; exact ih _ l t T ds (al.word W sh).2 rm few R
    rw [if_neg (by simp [q1, q2])]
    by_cases full : 2000000 < bsize T
    · rw [if_pos full]; exact Ruled.stop (List.prefix_refl _) rm few (.inr (.inr rfl)) (by decide) fun z => absurd (show (3 : UInt64) = 0 from z) (by decide)
    rw [if_neg full]
    have few' : ∀ a b c d, (bpush (bpush (bpush (bpush T a) b) c) d).length ≤ 2000004 := by
      intro a b c d; rw [UInt64.lt_iff_toNat_lt, size_at _ (by omega)] at full; simp only [bpush_eq, List.length_append, List.length_cons, List.length_nil]; simp only [UInt64.reduceToNat] at full; omega
    -- the action, then the other rules
    have rest : ∀ (g : Bool) (wh : When) (c a b j : UInt64) (l1 : List Word) (t1 : Buf), t <+: t1 → roomT t1 → At ws j l1 →
        (∀ T k s, t1 <+: T → T.length < 2 ^ 32 → IsS names h T s k → RuleIs names h T c a b k ⟨wh, s⟩) →
        Ruled names h t ds ((actionAt n g l1).bind fun (s, l) => (rulesAt n l).map (⟨wh, s⟩ :: ·)) (if ((actionP n (b1 g) j w t1).ok != 1) = true then { t := (actionP n (b1 g) j w t1).t, l := T, ok := (actionP n (b1 g) j w t1).ok } else
          rulesOf n (actionP n (b1 g) j w t1).i w (actionP n (b1 g) j w t1).t (bpush (bpush (bpush (bpush T c) a) b) (actionP n (b1 g) j w t1).k)) := by
      intro g wh c a b j l1 t1 g1 rm1 a1 mk
      have p := action_eq W sh n g a1 rm1
      by_cases q : ((actionP n (b1 g) j w t1).ok != 1) = true
      · rw [if_pos q]; exact Ruled.stop (g1.trans p.grow) p.room few p.small q fun z => by rw [p.refused z]; rfl
      · rw [if_neg q]
        obtain ⟨s, l2, e, hs, hl⟩ := p.fine (by simpa using q)
        rw [e]; simp only [Option.bind_some]
        exact (ih _ l2 _ _ (ds ++ [⟨wh, s⟩]) hl p.room (few' _ _ _ _) ((R.grow (g1.trans p.grow) p.room.lt).push (mk _ _ _ p.grow p.room.lt hs))).after (g1.trans p.grow)
    by_cases q3 : l.head? = some (.op "BEGIN")
    · obtain ⟨l, rfl⟩ := headOp q3
      have c : bget w i = 17 := by simpa using bg
      rw [if_pos (by simp), c]
      exact rest false .begin 1 0 0 _ l t (List.prefix_refl _) rm (al.word W sh).2 fun T k s g hT hs => ⟨hs, rfl⟩
    by_cases q4 : l.head? = some (.op "END")
    · obtain ⟨l, rfl⟩ := headOp q4
      have c : bget w i = 18 := by simpa using en
      rw [if_pos (by simp), c]
      exact rest false .ends 2 0 0 _ l t (List.prefix_refl _) rm (al.word W sh).2 fun T k s g hT hs => ⟨hs, rfl⟩
    by_cases q5 : l.head? = some (.op "{")
    · obtain ⟨l, rfl⟩ := headOp q5
      rw [if_pos (by simp)]
      simp only [List.head?_cons, decide_true, if_true]
      exact rest true .always 3 0 0 _ _ t (List.prefix_refl _) rm al fun T k s g hT hs => ⟨hs, rfl⟩
    rw [if_neg (by simp [q3, q4, q5])]
    have sp : rulesAt (n + 1) l = (exprAt n true true 0 l).bind fun (a, l) => match after' "," l with
        | some l => (exprAt n true true 0 (newlines l)).bind fun (b, l) => (actionAt n true l).bind fun (s, l) => (rulesAt n l).map (⟨.range a b, s⟩ :: ·)
        | none => (actionAt n true l).bind fun (s, l) => (rulesAt n l).map (⟨.expr a, s⟩ :: ·) := by
      clear rest few' ih; rw [rulesAt.eq_def]; dsimp only; split <;> simp_all
      try rfl
    rw [sp]
    have p := value0 W sh n al rm
    by_cases q6 : ((valueAt n 0 1 1 0 0 i w t).ok != 1) = true
    · rw [if_pos q6]; exact Ruled.stop p.grow p.room few p.small q6 fun z => by rw [p.refused z]; rfl
    rw [if_neg q6]
    obtain ⟨a, l1, e, ha, hl⟩ := p.fine (by simpa using q6)
    rw [e]; simp only [Option.bind_some]
    have k := word_at W sh hl "," 54 (by decide)
    rw [bne]
    cases hc : after' "," l1 with
    | none =>
      rw [hc] at k; rw [show (bget w _ == 54) = false from k, if_pos (by decide)]
      exact rest true (.expr a) 4 _ 0 _ l1 _ p.grow p.room hl fun T k s g hT hs => ⟨hs, rfl, ha.grow g hT⟩
    | some l2 =>
      rw [hc] at k; rw [k.1, if_neg (by decide)]; dsimp only
      have p2 := value0 W sh n (skipNl_eq W sh k.2) p.room
      by_cases q7 : ((valueAt n 0 1 1 0 0 (skipNl ((valueAt n 0 1 1 0 0 i w t).i + 3) w) w (valueAt n 0 1 1 0 0 i w t).t).ok != 1) = true
      · rw [if_pos q7]; exact Ruled.stop (p.grow.trans p2.grow) p2.room few p2.small q7 fun z => by rw [p2.refused z]; rfl
      rw [if_neg q7]
      obtain ⟨b, l3, e, hb, hl⟩ := p2.fine (by simpa using q7)
      rw [e]; simp only [Option.bind_some]
      exact rest true (.range a b) 5 _ _ _ l3 _ (p.grow.trans p2.grow) p2.room hl fun T k s g hT hs => ⟨hs, rfl, ha.grow (p2.grow.trans g) hT, hb.grow g hT⟩
end
