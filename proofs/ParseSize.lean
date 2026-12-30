-- SPDX-License-Identifier: GPL-2.0-only
import ParseGo
/-! # The tape is at most twice as long as the row of words and signs -/
namespace Parse
open Shell (Piece Word Tok Res Simple Cmd)
abbrev L (ts : List Tok) : Nat := (toks ts).length
theorem ok_bind {A B} {s : Res A} {F : A → Res B} {y} (h : (s >>= F) = .ok y) : ∃ x, s = .ok x ∧ F x = .ok y := by
  cases s with | ok x => exact ⟨x, rfl, h⟩ | more => cases h | no _ => cases h
theorem L_word (w ts) : L (.word w :: ts) = (body w).length + 2 + L ts := by simp [L, toks, tc]; omega
theorem L_tail (ts : List Tok) : L ts.tail ≤ L ts := by cases ts with | nil => simp | cons a ts => simp [L, toks]
theorem L_cons (a) (ts : List Tok) : 1 + L ts ≤ L (a :: ts) := by have := tc_pos a; simp only [L, toks, List.flatMap_cons, List.length_append]; omega
theorem L_cons' (a) (ts : List Tok) : L ts ≤ L (a :: ts) := by have := L_cons a ts; omega
theorem L_lines (ts : List Tok) : L (Shell.lines ts) ≤ L ts := by
  induction ts with
  | nil => simp [Shell.lines]
  | cons a ts ih => simp only [Shell.lines, List.dropWhile_cons] at *; split
                    · have := L_cons a ts; omega
                    · omega
theorem L_isWord {s ts} (h : Shell.isWord s ts = true) : L ts.tail + 2 ≤ L ts := by obtain ⟨w, r, rfl⟩ := isWord_cons h; rw [L_word]; simp; omega
theorem L_want {s ts r} (h : Shell.want s ts = .ok r) : L r + 2 ≤ L ts := by
  rw [Shell.want] at h; split at h; cases h; split at h; cases h; rename_i q; exact L_isWord q; cases h
theorem pc_pos (p) : 0 < (pc p).length := by cases p <;> simp [pc, Piece.code]; split <;> (try split) <;> (try split) <;> simp
theorem code_le (p : Piece) : p.code.length ≤ (pc p).length := by cases p <;> simp [pc, Piece.code]
theorem flat_le (p : Piece) : (flatPiece p).length ≤ (pc p).length := by cases p with | lit b q => exact pc_pos _ | quote => exact code_le .quote | status => exact code_le .status | var x => exact code_le (.var x)
theorem word_le (w : Word) : (Shell.wordCode w).length ≤ (body w).length + 2 := by
  have : (w.flatMap Piece.code).length ≤ (body w).length := by
    induction w with | nil => simp | cons p w ih => have := code_le p; simp only [body, List.flatMap_cons, List.length_append] at *; omega
  simp [Shell.wordCode]; simpa using this
theorem flat_len (w : Word) : (Shell.flatCode w).length ≤ (body w).length + 2 := by
  have : (w.flatMap flatPiece).length ≤ (body w).length := by
    induction w with | nil => simp | cons p w ih => have := flat_le p; simp only [body, List.flatMap_cons, List.length_append] at *; omega
  rw [flat_code]; simp; simpa using this
theorem body_ge (w : Word) : w.length ≤ (body w).length := by
  induction w with | nil => simp | cons p w ih => have := pc_pos p; simp only [body, List.flatMap_cons, List.length_append, List.length_cons] at *; omega
theorem body_app (a b : Word) : (body (a ++ b)).length = (body a).length + (body b).length := by simp [body]
theorem words_le (ts : List Tok) : ((ts.filterMap wordOf).flatMap Shell.wordCode).length ≤ L ts := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    cases a with
    | word w => have := word_le w; rw [L_word]; simp only [List.filterMap_cons, wordOf, List.flatMap_cons, List.length_append]; omega
    | _ => simp only [List.filterMap_cons, wordOf]; exact Nat.le_trans ih (L_cons' _ _)
theorem let_len' {w : Word} {x : List UInt8} {p} (k : w[x.length]? = some p) : (Cmd.set x (w.drop (x.length + 1))).code.length ≤ (body w).length + 4 := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 k
  have e := body_app (w.take (x.length + 1)) (w.drop (x.length + 1))
  rw [List.take_append_drop] at e
  have g := body_ge (w.take (x.length + 1)); rw [List.length_take] at g
  have f := flat_len (w.drop (x.length + 1))
  simp only [Cmd.code, List.length_cons, List.length_append, List.cons_append]; omega
theorem let_len {w x v} (h : Shell.assigns w = some (x, v)) : (Cmd.set x v).code.length ≤ (body w).length + 4 := by
  rw [Shell.assigns] at h; split at h
  · rename_i q; cases h; exact let_len' q.2
  · cases h
theorem simple_len (n : Nat) : ∀ (ts : List Tok) (c d : Simple) (r : List Tok), ts.length ≤ n → Shell.simple c ts = .ok (d, r) → d.code.length + 2 * L r + 2 * d.words.length ≤ c.code.length + 2 * L ts + 2 * c.words.length ∧ d.words ≠ [] := by
  induction n with
  | zero => intro ts c d r hn h
            have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; rw [Shell.simple] at h; split at h; cases h; cases h; rename_i q; exact ⟨Nat.le_refl _, q⟩; all_goals (intros; contradiction)
  | succ n ih =>
    intro ts c d r hn h
    have stop : (if c.words = [] then Shell.said "a tool is wanted" else Res.ok (c, ts)) = .ok (d, r) → d.code.length + 2 * L r + 2 * d.words.length ≤ c.code.length + 2 * L ts + 2 * c.words.length ∧ d.words ≠ [] := by
      intro h; split at h; cases h; cases h; rename_i q; exact ⟨Nat.le_refl _, q⟩
    cases ts with
    | nil => exact stop (by simpa [Shell.simple] using h)
    | cons a ts =>
      cases a with
      | word w =>
        rw [Shell.simple] at h
        obtain ⟨I, J⟩ := ih ts { c with words := c.words ++ [w] } d r (by simpa using hn) h
        have := word_le w; rw [L_word]
        refine ⟨?_, J⟩
        simp only [Simple.code, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_nil, List.cons_append, List.append_nil] at I ⊢; omega
      | less =>
        cases ts with
        | nil => cases h
        | cons a ts =>
          cases a with
          | word w =>
            rw [Shell.simple] at h; split at h; cases h; rename_i q
            obtain ⟨I, J⟩ := ih ts { c with file := some w } d r (by simp at hn; omega) h
            have := word_le w; have e : L (.less :: .word w :: ts) = 1 + L (.word w :: ts) := by simp [L, toks, tc]; omega
            rw [e, L_word]; refine ⟨?_, J⟩
            simp only [Simple.code, List.length_append, List.length_cons, List.cons_append] at I ⊢; omega
          | _ => cases h
      | _ => exact stop (by simpa [Shell.simple] using h)
theorem drop_len (ts : List Tok) (p : Tok → Bool) : L (ts.takeWhile p) + L (ts.drop (ts.takeWhile p).length) = L ts := by
  induction ts with
  | nil => simp
  | cons a ts ih => rw [List.takeWhile_cons]; split
                    · simp only [L, toks, List.flatMap_cons, List.length_append, List.length_cons, List.drop_succ_cons] at *; omega
                    · simp
theorem list_len (n : Nat) :
    (∀ ts l r, Shell.pipeline n ts = .ok (l, r) → (pipeCode l).length + 2 * L r ≤ 2 * L ts) ∧
    (∀ ts c r, Shell.command n ts = .ok (c, r) → c.code.length + 2 * L r ≤ 2 * L ts) ∧
    (∀ ts c r, Shell.branch n ts = .ok (c, r) → c.code.length + 2 * L r ≤ 2 * L ts) ∧
    (∀ ts a c r, Shell.chain n a ts = .ok (c, r) → c.code.length + 2 * L r ≤ a.code.length + 2 * L ts) ∧
    (∀ ts c r, Shell.list n ts = .ok (c, r) → c.code.length + 2 * L r ≤ 2 * L ts) := by
  induction n with
  | zero => exact ⟨fun _ _ _ h => (by cases h), fun ts _ _ h => (by cases ts <;> cases h), fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | succ n ih =>
    obtain ⟨i0, i1, i2, i3, i4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ts l r h
      rw [Shell.pipeline] at h; obtain ⟨⟨d, r1⟩, h1, h⟩ := ok_bind h; dsimp only at h
      obtain ⟨I, J⟩ := simple_len _ ts _ d r1 (Nat.le_refl _) h1
      have J := List.length_pos_iff.2 J
      simp only [Simple.code, List.flatMap_nil, List.length_nil, List.length_cons, List.append_nil] at I
      split at h
      · split at h; cases h
        obtain ⟨⟨l1, r2⟩, h2, h⟩ := ok_bind h; cases h
        have := i0 _ _ _ h2; have := L_lines r1.tail; have := L_tail r1
        simp only [pipeCode, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at *; simp only [Simple.code, List.length_append, List.length_cons, List.cons_append] at *; omega
      · cases h; simp only [pipeCode, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_cons, List.length_nil, Simple.code, List.cons_append] at *; omega
    · intro ts c r h
      cases ts with
      | nil => cases h
      | cons a ts =>
        rw [Shell.command.eq_def] at h; dsimp only at h
        have pl : (Shell.pipeline n (a :: ts) >>= fun x => Res.ok (Cmd.pipe x.1, x.2)) = .ok (c, r) → c.code.length + 2 * L r ≤ 2 * L (a :: ts) := by
          intro h; obtain ⟨⟨l, r1⟩, h1, h⟩ := ok_bind h; cases h; exact i0 _ _ _ h1
        split at h
        · rename_i q; have := i2 _ _ _ h; have := L_isWord q; omega
        split at h
        · rename_i q; have q := L_isWord q
          revert q h; generalize (a :: ts).tail = u; intro h q
          split at h
          · rename_i x t
            split at h
            · rename_i xs qb
              have xl : xs.length ≤ (body x).length := by have := body_ge x; have e := (bare_eq x xs).1 qb; rw [e] at this ⊢; simpa using this
              rw [L_word] at q
              split at h; cases h
              obtain ⟨t3, h3, h⟩ := ok_bind h
              have l3 := L_want h3
              split at h; cases h
              split at h; cases h
              obtain ⟨t4, h4, h⟩ := ok_bind h
              obtain ⟨⟨b, t5⟩, h5, h⟩ := ok_bind h
              obtain ⟨t6, h6, h⟩ := ok_bind h
              have h := Res.ok.inj h; have l4 := L_want h4; have l5 := i4 _ _ _ h5; have l6 := L_want h6
              have w1 := words_le (t3.takeWhile isW); have w2 := drop_len t3 isW
              have w3 := L_lines (t3.drop (t3.takeWhile isW).length).tail; have w4 := L_tail (t3.drop (t3.takeWhile isW).length)
              have e1 : c = .each xs ((t3.takeWhile isW).filterMap wordOf) b := (congrArg Prod.fst h).symm
              have e2 : r = t6 := (congrArg Prod.snd h).symm
              have l4 : L t4 + 2 ≤ L (Shell.lines (t3.drop (t3.takeWhile isW).length).tail) := l4
              rw [e1, e2]; simp only [Cmd.code, List.length_append, List.length_cons, List.cons_append, List.length_nil]; dsimp only at l6; omega
            · cases h
          · cases h
          · cases h
        split at h; cases h
        split at h; cases h
        split at h
        · rename_i w u e; cases e
          split at h
          · rename_i x v qa
            have := let_len qa
            split at h; cases h
            split at h
            · cases h
            · cases h
            · cases h
            · cases h; rw [L_word]; omega
          · exact pl h
        · exact pl h
    · intro ts c r h
      rw [Shell.branch] at h
      obtain ⟨⟨c1, t1⟩, h1, h⟩ := ok_bind h; obtain ⟨t2, h2, h⟩ := ok_bind h; obtain ⟨⟨a, t3⟩, h3, h⟩ := ok_bind h
      have l1 := i4 _ _ _ h1; have l2 := L_want h2; have l3 := i4 _ _ _ h3
      dsimp only at h l2
      split at h
      · rename_i q; obtain ⟨⟨b, t4⟩, h4, h⟩ := ok_bind h; cases h
        have := i2 _ _ _ h4; have := L_isWord q
        simp only [Cmd.code, List.length_append, List.length_cons, List.cons_append, List.length_nil]; omega
      split at h
      · rename_i q; obtain ⟨⟨b, t4⟩, h4, h⟩ := ok_bind h; obtain ⟨t5, h5, h⟩ := ok_bind h; cases h
        have := i4 _ _ _ h4; have := L_isWord q; have := L_want h5
        simp only [Cmd.code, List.length_append, List.length_cons, List.cons_append, List.length_nil]; dsimp only at this; omega
      · obtain ⟨t5, h5, h⟩ := ok_bind h; cases h
        have := L_want h5
        simp only [Cmd.code, List.length_append, List.length_cons, List.cons_append, List.length_nil]; omega
    · intro ts a c r h
      have two : ∀ (x : Tok) (u : List Tok) (F : Cmd → Cmd → Cmd), ts = x :: u → (∀ b, (F a b).code.length = a.code.length + b.code.length + 2) → (Shell.command n (Shell.lines u) >>= fun y => Shell.chain n (F a y.1) y.2) = .ok (c, r) → c.code.length + 2 * L r ≤ a.code.length + 2 * L ts := by
        intro x u F e hF h; obtain ⟨⟨b, t1⟩, h1, h⟩ := ok_bind h
        have := i1 _ _ _ h1; have := i3 _ _ _ _ h; have := hF b; have := L_lines u; have := L_cons x u; subst e; dsimp only at *; omega
      cases ts with
      | nil => cases h; exact Nat.le_refl _
      | cons x ts =>
        cases x with
        | and => exact two _ ts .and rfl (fun b => by simp [Cmd.code]; omega) h
        | or => exact two _ ts .or rfl (fun b => by simp [Cmd.code]; omega) h
        | _ => cases h; exact Nat.le_refl _
    · intro ts c r h
      rw [Shell.list] at h
      obtain ⟨⟨a, t1⟩, h1, h⟩ := ok_bind h; obtain ⟨⟨a2, t2⟩, h2, h⟩ := ok_bind h
      have l1 := i1 _ _ _ h1; have l2 := i3 _ _ _ _ h2; have := L_lines ts
      dsimp only at h l2
      split at h; · cases h; omega
      split at h
      · have := L_lines t2.tail; have := L_tail t2
        split at h; · cases h; omega
        obtain ⟨⟨b, t3⟩, h3, h⟩ := ok_bind h; cases h
        have := i4 _ _ _ h3; simp only [Cmd.code, List.length_append]; omega
      · cases h
end Parse
