-- uses: TreeStmt
/-! ### Statements and rules: `stmtsAt` is `stmtAt` and `blockAt`, `rulesOf` is `rulesAt` -/
section
variable {names : List Bytes} {h w : Buf} {ws : List Word} (W : Words names h w ws) (sh : Short w)
include W sh
/-- a node, then an empty statement as its last part -/
theorem withNone_eq {i l t} {c a b : UInt64} {x : Stmt} (al : At ws i l) (rm : roomT t) (hf : ∀ T k e, t <+: T → T.length < 2 ^ 32 → Node T k c a b e → IsS names h T (.block []) e → IsS names h T x k) :
    Parsed ws (IsS names h) t (some (x, l)) (withNone t i c a b) := by
  rw [withNone]
  have p := none_eq (names := names) (h := h) W sh al rm
  refine Parsed.step p (fun e => by cases e) fun y l1 e hy hl rm1 => ?_
  cases e
  exact Parsed.node rm1 al fun T k g hT _ nd => hf T k _ (p.grow.trans g) hT nd (hy.grow g hT)
theorem forNode_eq {i l t} {k b : UInt64} {x : Stmt × Expr × Stmt} {y : Stmt} (al : At ws i l) (rm : roomT t) (hx : IsHead names h t x k) (hy : IsS names h t y b) :
    Parsed ws (IsS names h) t (some (.block [x.1, .loop x.2.1 y x.2.2], l)) (forNode t i k b) := by
  obtain ⟨a, c, s, nd0, h1, h2, h3⟩ := hx
  rw [forNode, nd0.2.2.2.1, nd0.2.2.2.2]
  have p1 : Parsed ws (IsS names h) t (some (.loop x.2.1 y x.2.2, l)) (node t i 35 c b s) := Parsed.node rm al fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, h2.grow g hT, hy.grow g hT, h3.grow g hT⟩
  refine Parsed.step p1 (fun e => by cases e) fun z l1 e1 hz _ rm1 => ?_
  cases e1
  have p2 : Parsed ws (IsB names h) (node t i 35 c b s).t (some ([], l)) (node (node t i 35 c b s).t i 33 0 0 0) := Parsed.node rm1 al fun T k g hT _ nd => by rw [IsB]; exact ⟨_, _, _, nd⟩
  refine Parsed.step p2 (fun e => by cases e) fun z2 l1 e1 hz2 _ rm2 => ?_
  cases e1
  generalize node (node t i 35 c b s).t i 33 0 0 0 = r2 at p2 hz2 rm2 ⊢
  have p3 : Parsed ws (IsB names h) r2.t (some ([.loop x.2.1 y x.2.2], l)) (node r2.t i 32 (node t i 35 c b s).k r2.k 0) := Parsed.node rm2 al fun T k g hT _ nd => by rw [IsB]; exact ⟨_, _, _, nd, hz.grow (p2.grow.trans g) hT, hz2.grow g hT⟩
  refine Parsed.step p3 (fun e => by cases e) fun z3 l1 e1 hz3 _ rm3 => ?_
  cases e1
  have g3 := (p1.grow.trans p2.grow).trans p3.grow
  rw [(nd0.grow g3 rm3.lt).2.2.1]
  exact Parsed.node rm3 al fun T k g hT _ nd => by rw [IsS, IsB]; exact ⟨_, _, _, nd, h1.grow (g3.trans g) hT, hz3.grow g hT⟩
/-- the words that begin a statement with another one in it -/
def bigWords : List String := ["{", "if", "while", "do", "for"]
theorem jumps_ok : ∀ p ∈ opCodes, (p.2 == 53) = decide (p.1 = ";") ∧ (p.2 == 25) = decide (p.1 = "break") ∧ (p.2 == 26) = decide (p.1 = "continue") ∧ (p.2 == 27) = decide (p.1 = "next") ∧ (p.2 == 28) = decide (p.1 = "exit") ∧
    (p.2 == 47) = decide (p.1 = "{") ∧ (p.2 == 19) = decide (p.1 = "if") ∧ (p.2 == 21) = decide (p.1 = "while") ∧ (p.2 == 22) = decide (p.1 = "do") ∧ (p.2 == 23) = decide (p.1 = "for") := by clear W sh; decide
theorem short_eq (n : Nat) (g o : Bool) {i l t} (al : At ws i l) (rm : roomT t) (big : ∀ s ∈ bigWords, l.head? ≠ some (.op s)) :
    Parsed ws (IsS names h) t (stmtAt g (n + 1) o l) (shortAt n (b1 g) (b1 o) i w t) := by
  have simple : (∀ s ∈ [";", "break", "continue", "next", "exit"], l.head? ≠ some (.op s)) → stmtAt g (n + 1) o l = (simpleAt n l).bind fun (s, l) => ended' s l := by
    intro no
    cases l with
    | nil => rfl
    | cons x l => cases x with
      | op s =>
        have b1 := big s; have b2 := no s
        simp only [bigWords, List.head?_cons, ne_eq, not_true_eq_false, imp_false, List.mem_cons, List.not_mem_nil, or_false, not_or] at b1 b2
        rw [stmtAt.eq_def]; dsimp only; split <;> simp_all
      | _ => rfl
  rw [shortAt]; dsimp only
  have low : (bget w i == 53) = false → (bget w i == 25) = false → (bget w i == 26) = false → (bget w i == 27) = false → (bget w i == 28) = false → (∀ s ∈ [";", "break", "continue", "next", "exit"], l.head? ≠ some (.op s)) →
      Parsed ws (IsS names h) t (stmtAt g (n + 1) o l) (if (bget w i == 53) = true then node t (i + 3) 33 0 0 0 else
      if (bget w i == 25 || bget w i == 26) = true then (if (b1 o == 1) = true then ended1 (node t (i + 3) (bget w i + 12) 0 0 0) w else noTree t) else
      if (bget w i == 27) = true then (if (b1 g == 1) = true then ended1 (node t (i + 3) 39 0 0 0) w else noTree t) else
      if (bget w i != 28) = true then ended1 (simpleS n i w t) w else
      if (stopAt (i + 3) w != 0) = true then ended1 (node t (i + 3) 40 0 0 0) w else
      let r := valueAt n 0 1 1 0 0 (i + 3) w t
      if (r.ok != 1) = true then r else ended1 (node r.t r.i 41 r.k 0 0) w) := by
    intro h1 h2 h3 h4 h5 no
    rw [h1, h2, h3, h4, bne, h5, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), simple no]
    exact ended1_eq W sh (simple_eq W sh n al rm)
  cases al.kind W sh with
  | none c => exact low (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by simp)
  | num _ _ c => exact low (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by simp)
  | str _ _ c => exact low (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by simp)
  | ere _ _ _ c => exact low (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by simp)
  | name _ _ c => exact low (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by simp)
  | fn _ _ c => exact low (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by rw [c]; rfl) (by simp)
  | op s l c nx =>
    obtain ⟨j1, j2, j3, j4, j5, _⟩ := jumps_ok W sh _ c
    dsimp only at j1 j2 j3 j4 j5
    -- a statement of one word
    have one : ∀ (c : UInt64) (x : Stmt), (∀ T k, Node T k c 0 0 0 → IsS names h T x k) → Parsed ws (IsS names h) t (ended' x l) (ended1 (node t (i + 3) c 0 0 0) w) := by
      intro c x hx
      have := ended1_eq W sh (Parsed.node (Rel := IsS names h) (x := x) rm nx fun T k _ _ _ nd => hx T k nd)
      simpa using this
    by_cases q1 : s = ";"
    · subst q1; rw [j1, if_pos (by simp)]; exact none_eq W sh nx rm
    by_cases q2 : s = "break"
    · subst q2; have e : bget w i = 25 := by simpa using j2
      rw [e, if_neg (by decide), if_pos (by decide)]
      cases o with
      | true => rw [if_pos (by decide)]; exact one 37 .brk fun T k nd => by rw [IsS]; exact ⟨_, _, _, nd⟩
      | false => rw [if_neg (by decide)]; exact Parsed.fail rm
    by_cases q3 : s = "continue"
    · subst q3; have e : bget w i = 26 := by simpa using j3
      rw [e, if_neg (by decide), if_pos (by decide)]
      cases o with
      | true => rw [if_pos (by decide)]; exact one 38 .cont fun T k nd => by rw [IsS]; exact ⟨_, _, _, nd⟩
      | false => rw [if_neg (by decide)]; exact Parsed.fail rm
    by_cases q4 : s = "next"
    · subst q4; have e : bget w i = 27 := by simpa using j4
      rw [e, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      cases g with
      | true => rw [if_pos (by decide)]; exact one 39 .next fun T k nd => by rw [IsS]; exact ⟨_, _, _, nd⟩
      | false => rw [if_neg (by decide)]; exact Parsed.fail rm
    by_cases q5 : s = "exit"
    · subst q5; have e : bget w i = 28 := by simpa using j5
      rw [e, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      have sp : stmtAt g (n + 1) o (.op "exit" :: l) = if (endStmt l).isSome then ended' (.exit none) l else (exprAt n true true 0 l).bind fun (e, l) => ended' (.exit (some e)) l := rfl
      have k := stopAt_eq W sh nx
      rw [sp]
      cases he : endStmt l with
      | some l' =>
        rw [he] at k; rw [if_pos (show (some l').isSome = true from rfl), if_pos (by simpa using k.1)]
        exact one 40 (.exit none) fun T k nd => by rw [IsS]; exact ⟨_, _, _, nd⟩
      | none =>
        rw [he] at k; rw [show stopAt (i + 3) w = 0 from k, if_neg (show ¬ (none : Option (List Word)).isSome = true by decide), if_neg (show ¬ ((0 : UInt64) != 0) = true by decide)]
        refine Parsed.step (value0 W sh n nx rm) (fun e => by rw [e]; rfl) fun x l1 e1 hx hl rm1 => ?_
        rw [e1]
        have := ended1_eq W sh (Parsed.node (Rel := IsS names h) (x := .exit (some x)) (c := 41) (a := (valueAt n 0 1 1 0 0 (i + 3) w t).k) (b := 0) (d := 0) rm1 hl fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, hx.grow g hT⟩)
        simpa using this
    exact low (by simpa [q1] using j1) (by simpa [q2] using j2) (by simpa [q3] using j3) (by simpa [q4] using j4) (by simpa [q5] using j5) (by simp [q1, q2, q3, q4, q5])
end
section
variable (n : Nat) (g o i : UInt64) (w t : Buf)
theorem stmts_list : stmtsAt (n + 1) 1 g o i w t = if bget w (skipNl i w) == 48 then node t (skipNl i w + 3) 33 0 0 0 else
    let r := stmtsAt n 0 g o (skipNl i w) w t
    if r.ok != 1 then r else let r2 := stmtsAt n 1 g o r.i w r.t
    if r2.ok != 1 then r2 else node r2.t r2.i 32 r.k r2.k 0 := rfl
theorem stmts_brace (c : bget w i = 47) : stmtsAt (n + 1) 0 g o i w t = stmtsAt n 1 g o (i + 3) w t := by
  rw [stmtsAt]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, c]; rfl
theorem stmts_short (c : bget w i ≠ 47) (c1 : bget w i ≠ 19) (c2 : bget w i ≠ 21) (c3 : bget w i ≠ 22) (c4 : bget w i ≠ 23) : stmtsAt (n + 1) 0 g o i w t = shortAt n g o i w t := by
  rw [stmtsAt]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, Bool.false_and]
  rw [if_neg (by simpa using c), if_pos (by simp [c1, c2, c3, c4])]
theorem stmts_if (c : bget w i = 19) : stmtsAt (n + 1) 0 g o i w t =
    let r := parens n (i + 3) w t
    if r.ok != 1 then r else let r2 := stmtsAt n 0 g o (skipNl r.i w) w r.t
    if r2.ok != 1 then r2 else if bget w (overStop r2.i w) != 20 then withNone r2.t r2.i 34 r.k r2.k else
    let r3 := stmtsAt n 0 g o (skipNl (overStop r2.i w + 3) w) w r2.t
    if r3.ok != 1 then r3 else node r3.t r3.i 34 r.k r2.k r3.k := by
  rw [stmtsAt]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, c]; rfl
theorem stmts_while (c : bget w i = 21) : stmtsAt (n + 1) 0 g o i w t =
    let r := parens n (i + 3) w t
    if r.ok != 1 then r else let r2 := stmtsAt n 0 g 1 (skipNl r.i w) w r.t
    if r2.ok != 1 then r2 else withNone r2.t r2.i 35 r.k r2.k := by
  rw [stmtsAt]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, c]; rfl
theorem stmts_do (c : bget w i = 22) : stmtsAt (n + 1) 0 g o i w t =
    let r := stmtsAt n 0 g 1 (skipNl (i + 3) w) w t
    if r.ok != 1 then r else if bget w (overStop r.i w) != 21 then noTree r.t else
    let r2 := parens n (overStop r.i w + 3) w r.t
    if r2.ok != 1 then r2 else ended1 (node r2.t r2.i 36 r.k r2.k 0) w := by
  rw [stmtsAt]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, c]; rfl
theorem stmts_in (c : bget w i = 23) (c2 : bget w (i + 3) = 49) (c3 : isIn4 i w = 1) : stmtsAt (n + 1) 0 g o i w t =
    let r := stmtsAt n 0 g 1 (skipNl (i + 18) w) w t
    if r.ok != 1 then r else node r.t r.i 44 (bget w (i + 7)) (bget w (i + 13)) r.k := by
  rw [stmtsAt]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, c, c2, c3]; rfl
theorem stmts_for (c : bget w i = 23) (c3 : bget w (i + 3) = 49 → isIn4 i w = 0) : stmtsAt (n + 1) 0 g o i w t =
    if bget w (i + 3) != 49 then noTree t else
    let r := head1 n (i + 6) w t
    if r.ok != 1 then r else let r2 := stmtsAt n 0 g 1 (skipNl r.i w) w r.t
    if r2.ok != 1 then r2 else forNode r2.t r2.i r.k r2.k := by
  rw [stmtsAt]; simp only [show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false, c]
  by_cases q : bget w (i + 3) = 49
  · simp only [c3 q, q]; rfl
  · have : (bget w (i + 3) != 49) = true := by simpa using q
    simp only [this]; rfl
end
section
variable {names : List Bytes} {h w : Buf} {ws : List Word} (W : Words names h w ws) (sh : Short w)
theorem At.isName {i l} (W : Words names h w ws) (sh : Short w) (a : At ws i l) (c : bget w i = 3) : ∃ x l', l = .name x :: l' ∧ names[(bget w (i + 1)).toNat]? = some x ∧ At ws (i + 3) l' := by
  cases a.kind W sh with
  | name x l c' c1 nx => exact ⟨x, l, rfl, c1, nx⟩
  | none d => rw [d] at c; exact absurd c (by decide)
  | num _ _ d => rw [d] at c; exact absurd c (by decide)
  | str _ _ d => rw [d] at c; exact absurd c (by decide)
  | ere _ _ _ d => rw [d] at c; exact absurd c (by decide)
  | fn _ _ d => rw [d] at c; exact absurd c (by decide)
  | op _ _ d => have k16 := (opCodes_ok _ d).1; simp only at k16; rw [c] at k16; exact absurd k16 (by decide)
theorem IsHead.grow {names h} {T T' : Buf} (g : T <+: T') (hT : T'.length < 2 ^ 32) (x k) (p : IsHead names h T x k) : IsHead names h T' x k := by
  obtain ⟨a, b, d, nd, p1, p2, p3⟩ := p; exact ⟨a, b, d, nd.grow g hT, p1.grow g hT, p2.grow g hT, p3.grow g hT⟩
def GoodS (names : List Bytes) (h w : Buf) (ws : List Word) (n : Nat) : Prop := ∀ (g o : Bool) i l t, At ws i l → roomT t → Parsed ws (IsS names h) t (stmtAt g n o l) (stmtsAt n 0 (b1 g) (b1 o) i w t)
def GoodB (names : List Bytes) (h w : Buf) (ws : List Word) (n : Nat) : Prop := ∀ (g o : Bool) i l t, At ws i l → roomT t → Parsed ws (IsB names h) t (blockAt g n o l) (stmtsAt n 1 (b1 g) (b1 o) i w t)
include W sh
theorem list_eq (n : Nat) (G : GoodS names h w ws n) (B : GoodB names h w ws n) : GoodB names h w ws (n + 1) := by
  intro g o i l t al rm
  have a2 := skipNl_eq W sh al
  have k := word_at W sh a2 "}" 48 (by decide)
  rw [stmts_list]
  have sp : blockAt g (n + 1) o l = match after' "}" (newlines l) with
      | some l => some ([], l)
      | none => (stmtAt g n o (newlines l)).bind fun (s, l) => (blockAt g n o l).map fun (ss, l) => (s :: ss, l) := by
    rw [blockAt.eq_def]; dsimp only; split
    · rename_i q; rw [q]; rfl
    · rename_i q; rw [after', if_neg]; intro z; obtain ⟨l', z⟩ := headOp z; exact q _ z
  rw [sp]
  cases ha : after' "}" (newlines l) with
  | some l' => rw [ha] at k; rw [k.1, if_pos rfl]; exact Parsed.node rm k.2 fun T k g hT _ nd => by rw [IsB]; exact ⟨_, _, _, nd⟩
  | none =>
    rw [ha] at k; rw [show (bget w (skipNl i w) == 48) = false from k, if_neg (by decide)]; dsimp only
    refine Parsed.step (G g o _ _ t a2 rm) (fun e => by rw [e]; rfl) fun x l1 e hx hl rm1 => ?_
    rw [e]; simp only [Option.bind_some]
    have p2 := B g o _ _ _ hl rm1
    refine Parsed.step p2 (fun e => by rw [e]; rfl) fun y l2 e hy hl rm2 => ?_
    rw [e]; exact Parsed.node rm2 hl fun T k g hT _ nd => by rw [IsB]; exact ⟨_, _, _, nd, hx.grow (p2.grow.trans g) hT, hy.grow g hT⟩
theorem statement_eq (n : Nat) (G : GoodS names h w ws n) (B : GoodB names h w ws n) : GoodS names h w ws (n + 1) := by
  intro g o i l t al rm
  -- the small statements
  have small : (∀ s ∈ bigWords, l.head? ≠ some (.op s)) → bget w i ≠ 47 → bget w i ≠ 19 → bget w i ≠ 21 → bget w i ≠ 22 → bget w i ≠ 23 →
      Parsed ws (IsS names h) t (stmtAt g (n + 1) o l) (stmtsAt (n + 1) 0 (b1 g) (b1 o) i w t) := by
    intro big c c1 c2 c3 c4; rw [stmts_short _ _ _ _ _ _ c c1 c2 c3 c4]; exact short_eq W sh n g o al rm big
  cases al.kind W sh with
  | none c => exact small (by simp) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide)
  | num _ _ c => exact small (by simp) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide)
  | str _ _ c => exact small (by simp) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide)
  | ere _ _ _ c => exact small (by simp) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide)
  | name _ _ c => exact small (by simp) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide)
  | fn _ _ c => exact small (by simp) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide) (by rw [c]; decide)
  | op s l c nx =>
    obtain ⟨_, _, _, _, _, j1, j2, j3, j4, j5⟩ := jumps_ok W sh _ c
    dsimp only at j1 j2 j3 j4 j5
    by_cases q1 : s = "{"
    · subst q1; rw [stmts_brace _ _ _ _ _ _ (by simpa using j1)]
      have : stmtAt g (n + 1) o (.op "{" :: l) = (blockAt g n o l).map fun (ss, l) => (.block ss, l) := rfl
      rw [this]
      exact (B g o _ l t nx rm).of (fun e => by rw [e]; rfl) fun x l1 e hx => ⟨.block x, by rw [e]; rfl, by rw [IsS]; exact hx⟩
    by_cases q2 : s = "if"
    · subst q2; rw [stmts_if _ _ _ _ _ _ (by simpa using j2)]; dsimp only
      have sp : stmtAt g (n + 1) o (.op "if" :: l) = (inParens n l).bind fun (c, l) => (stmtAt g n o (newlines l)).bind fun (a, l) => match after' "else" (overEnd l) with
        | some l => (stmtAt g n o (newlines l)).map fun (b, l) => (.ite c a b, l)
        | none => some (.ite c a (.block []), l) := rfl
      rw [sp]
      refine Parsed.step (parens_eq W sh n nx rm) (fun e => by rw [e]; rfl) fun c l1 e hc hl rm1 => ?_
      rw [e]; simp only [Option.bind_some]
      have p2 := G g o _ _ _ (skipNl_eq W sh hl) rm1
      refine Parsed.step p2 (fun e => by rw [e]; rfl) fun x l2 e hx hl rm2 => ?_
      rw [e]; simp only [Option.bind_some]
      have a3 := over_eq W sh hl
      have k := word_at W sh a3 "else" 20 (by decide)
      rw [bne]
      cases ha : after' "else" (overEnd l2) with
      | none =>
        rw [ha] at k; rw [show (bget w (overStop _ w) == 20) = false from k, if_pos (by decide)]
        exact withNone_eq W sh hl rm2 fun T k e g hT nd he => by rw [IsS]; exact ⟨_, _, _, nd, hc.grow (p2.grow.trans g) hT, hx.grow g hT, he⟩
      | some l3 =>
        rw [ha] at k; rw [k.1, if_neg (by decide)]
        have p3 := G g o _ _ _ (skipNl_eq W sh k.2) rm2
        refine Parsed.step p3 (fun e => by dsimp only; rw [e]; rfl) fun y l4 e hy hl rm3 => ?_
        dsimp only; rw [e]
        exact Parsed.node rm3 hl fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, hc.grow ((p2.grow.trans p3.grow).trans g) hT, hx.grow (p3.grow.trans g) hT, hy.grow g hT⟩
    by_cases q3 : s = "while"
    · subst q3; rw [stmts_while _ _ _ _ _ _ (by simpa using j3)]; dsimp only
      have sp : stmtAt g (n + 1) o (.op "while" :: l) = (inParens n l).bind fun (c, l) => (stmtAt g n true (newlines l)).map fun (b, l) => (.loop c b (.block []), l) := rfl
      rw [sp]
      refine Parsed.step (parens_eq W sh n nx rm) (fun e => by rw [e]; rfl) fun c l1 e hc hl rm1 => ?_
      rw [e]; simp only [Option.bind_some]
      have p2 := G g true _ _ _ (skipNl_eq W sh hl) rm1
      refine Parsed.step p2 (fun e => by rw [e]; rfl) fun x l2 e hx hl rm2 => ?_
      rw [e]
      exact withNone_eq W sh hl rm2 fun T k e g hT nd he => by rw [IsS]; exact ⟨_, _, _, nd, hc.grow (p2.grow.trans g) hT, hx.grow g hT, he⟩
    by_cases q4 : s = "do"
    · subst q4; rw [stmts_do _ _ _ _ _ _ (by simpa using j4)]; dsimp only
      have sp : stmtAt g (n + 1) o (.op "do" :: l) = (stmtAt g n true (newlines l)).bind fun (b, l) => (after' "while" (overEnd l)).bind fun l => (inParens n l).bind fun (c, l) => ended' (.doWhile b c) l := rfl
      rw [sp]
      refine Parsed.step (G g true _ _ _ (skipNl_eq W sh nx) rm) (fun e => by rw [e]; rfl) fun x l1 e hx hl rm1 => ?_
      rw [e]; simp only [Option.bind_some]
      have a3 := over_eq W sh hl
      have k := word_at W sh a3 "while" 21 (by decide)
      rw [bne]
      cases ha : after' "while" (overEnd l1) with
      | none => rw [ha] at k; rw [show (bget w (overStop _ w) == 21) = false from k, if_pos (by decide)]; exact Parsed.fail rm1
      | some l3 =>
        rw [ha] at k; rw [k.1, if_neg (by decide)]; simp only [Option.bind_some]
        have p3 := parens_eq W sh n k.2 rm1
        refine Parsed.step p3 (fun e => by rw [e]; rfl) fun y l4 e hy hl rm3 => ?_
        rw [e]
        have := ended1_eq W sh (Parsed.node (Rel := IsS names h) (x := .doWhile x y) (c := 36) (d := 0) rm3 hl fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, hx.grow (p3.grow.trans g) hT, hy.grow g hT⟩)
        simpa using this
    by_cases q5 : s = "for"
    · subst q5
      have a3 : ∀ j : UInt64, i + (j + 3) = i + j + 3 := fun j => (UInt64.add_assoc _ _ _).symm
      have a1 : ∀ j : UInt64, i + (j + 1) = i + j + 1 := fun j => (UInt64.add_assoc _ _ _).symm
      by_cases isin : ∃ x a l3, l = .op "(" :: .name x :: .op "in" :: .name a :: .op ")" :: l3
      · obtain ⟨x, a, l3, rfl⟩ := isin
        obtain ⟨w1, n1⟩ := nx.word W sh
        rw [← a3 3, show (3 : UInt64) + 3 = 6 from rfl] at n1
        obtain ⟨⟨w2, w2'⟩, n2⟩ := n1.word W sh
        rw [← a3 6, show (6 : UInt64) + 3 = 9 from rfl] at n2
        obtain ⟨w3, n3⟩ := n2.word W sh
        rw [← a3 9, show (9 : UInt64) + 3 = 12 from rfl] at n3
        obtain ⟨⟨w4, w4'⟩, n4⟩ := n3.word W sh
        rw [← a3 12, show (12 : UInt64) + 3 = 15 from rfl] at n4
        obtain ⟨w5, n5⟩ := n4.word W sh
        rw [← a3 15, show (15 : UInt64) + 3 = 18 from rfl] at n5
        rw [← a1 6, show (6 : UInt64) + 1 = 7 from rfl] at w2'
        rw [← a1 12, show (12 : UInt64) + 1 = 13 from rfl] at w4'
        have e1 : bget w (i + 3) = 49 := by simpa using nx.isOp W sh "(" 49 (by decide)
        have e3 : bget w (i + 9) = 24 := by simpa using n2.isOp W sh "in" 24 (by decide)
        have e5 : bget w (i + 15) = 50 := by simpa using n4.isOp W sh ")" 50 (by decide)
        rw [stmts_in _ _ _ _ _ _ (by simpa using j5) e1 (by rw [isIn4, e1, w2, e3, w4, e5]; rfl)]; dsimp only
        have sp : stmtAt g (n + 1) o (.op "for" :: .op "(" :: .name x :: .op "in" :: .name a :: .op ")" :: l3) = (stmtAt g n true (newlines l3)).map fun (b, l) => (.forIn x a b, l) := rfl
        rw [sp]
        refine Parsed.step (G g true _ _ _ (skipNl_eq W sh n5) rm) (fun e => by rw [e]; rfl) fun y l2 e hy hl rm2 => ?_
        rw [e]; exact Parsed.node rm2 hl fun T k g hT _ nd => by rw [IsS]; exact ⟨_, _, _, nd, w2', w4', hy.grow g hT⟩
      rw [stmts_for _ _ _ _ _ _ (by simpa using j5) (by
        intro e1; rw [isIn4]; refine if_neg fun z => isin ?_
        simp only [Bool.and_eq_true, beq_iff_eq] at z; obtain ⟨⟨⟨⟨_, z2⟩, z3⟩, z4⟩, z5⟩ := z
        obtain ⟨l, rfl⟩ := headOp (by simpa [e1] using (nx.isOp W sh "(" 49 (by decide)).symm)
        have n1 := (nx.word W sh).2
        rw [← a3 3, show (3 : UInt64) + 3 = 6 from rfl] at n1
        obtain ⟨x, l, rfl, _, n2⟩ := n1.isName W sh z2
        rw [← a3 6, show (6 : UInt64) + 3 = 9 from rfl] at n2
        obtain ⟨l, rfl⟩ := headOp (by simpa [z3] using (n2.isOp W sh "in" 24 (by decide)).symm)
        have n3 := (n2.word W sh).2
        rw [← a3 9, show (9 : UInt64) + 3 = 12 from rfl] at n3
        obtain ⟨a, l, rfl, _, n4⟩ := n3.isName W sh z4
        rw [← a3 12, show (12 : UInt64) + 3 = 15 from rfl] at n4
        obtain ⟨l, rfl⟩ := headOp (by simpa [z5] using (n4.isOp W sh ")" 50 (by decide)).symm)
        exact ⟨x, a, l, rfl⟩)]; dsimp only
      have k := word_at W sh nx "(" 49 (by decide)
      rw [bne]
      cases ha : after' "(" l with
      | none =>
        rw [ha] at k; rw [show (bget w (i + 3) == 49) = false from k, if_pos (by decide)]
        have : stmtAt g (n + 1) o (.op "for" :: l) = none := by
          rw [stmtAt.eq_def]; dsimp only; split <;> simp_all
        rw [this]; exact Parsed.fail rm
      | some l2 =>
        rw [ha] at k; rw [k.1, if_neg (by decide)]
        have ql : l = .op "(" :: l2 := by
          rw [after'] at ha; split at ha
          · rename_i z; obtain ⟨l', rfl⟩ := headOp z; cases ha; rfl
          · cases ha
        subst ql
        have sp : stmtAt g (n + 1) o (.op "for" :: .op "(" :: l2) = ((firstOf n l2).bind fun (i, l) => (testOf n (newlines l)).bind fun (c, l) => (stepOf n (newlines l)).map fun (s, l) => ((i, c, s), l)).bind fun (x, l) =>
            (stmtAt g n true (newlines l)).map fun (b, l) => (.block [x.1, .loop x.2.1 b x.2.2], l) := by
          have : stmtAt g (n + 1) o (.op "for" :: .op "(" :: l2) = (firstOf n l2).bind fun (i, l) => (testOf n (newlines l)).bind fun (c, l) => (stepOf n (newlines l)).bind fun (s, l) => (stmtAt g n true (newlines l)).map fun (b, l) => (.block [i, .loop c b s], l) := by
            have ab := fun x a l3 (q : l2 = .name x :: .op "in" :: .name a :: .op ")" :: l3) => isin ⟨x, a, l3, by rw [q]⟩
            rw [stmtAt.eq_def]; dsimp only; split <;> simp_all
          rw [this]; simp only [Option.bind_assoc, Option.bind_map]; rfl
        rw [sp]
        refine Parsed.step (head_eq W sh n (by rw [show i + 6 = i + 3 + 3 by rw [UInt64.add_assoc]; rfl]; exact k.2) rm) (fun e => by rw [e]; rfl) fun x l1 e hx hl rm1 => ?_
        rw [e]; simp only [Option.bind_some]
        have p2 := G g true _ _ _ (skipNl_eq W sh hl) rm1
        refine Parsed.step p2 (fun e => by rw [e]; rfl) fun y l2 e hy hl rm2 => ?_
        rw [e]
        exact forNode_eq W sh hl rm2 (hx.grow p2.grow rm2.lt _ _) hy
    exact small (by simp [bigWords, q1, q2, q3, q4, q5]) (by simpa [q1] using j1) (by simpa [q2] using j2) (by simpa [q3] using j3) (by simpa [q4] using j4) (by simpa [q5] using j5)
/-- **statements** -/
theorem stmts_eq (n : Nat) : GoodS names h w ws n ∧ GoodB names h w ws n := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ _ _ rm => Parsed.fail rm, fun _ _ _ _ _ _ rm => Parsed.fail rm⟩
  | succ n ih => exact ⟨statement_eq W sh n ih.1 ih.2, list_eq W sh n ih.1 ih.2⟩
end
