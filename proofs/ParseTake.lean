-- SPDX-License-Identifier: GPL-2.0-only
import ParseWords
/-! # nano/parse.lean, third part: the checks of one word, and the words on the tape -/
namespace Parse
open Shell (Piece Word Tok Res Mode Simple)
theorem rest_word {t p w ts} (h : Rest t p (toks (.word w :: ts))) : Rest t p (12 :: (body w ++ 15 :: toks ts)) := by
  have e : toks (.word w :: ts) = 12 :: (body w ++ 15 :: toks ts) := by simp [toks, tc]
  rwa [e] at h
/-! ## Quotes, stars -/
theorem quoted_eq (a : List UInt8) : ∀ (n : Nat) (t : List UInt8) (p : UInt64) (r : List UInt8), Rest t p (a ++ 15 :: r) → 15 ∉ a → a.length < n → (quoted n t p == 1) = decide (16 ∈ a) := by
  induction a with
  | nil => intro n t p r h _ hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
           rw [quoted, h.head]; rfl
  | cons b a ih =>
    intro n t p r h hb hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [List.mem_cons, not_or] at hb; simp only [List.length_cons] at hn
    rw [quoted, h.head, List.cons_append, List.headD_cons, show ((b.toUInt64 == 15) = decide (b = 15)) from same8 b 15, show ((b.toUInt64 == 16) = decide (b = 16)) from same8 b 16, if_neg (by simp [Ne.symm hb.1])]
    by_cases q : b = 16
    · simp [q]
    · rw [if_neg (by simp [q]), ih n t (p + 1) r h.next hb.2 (by omega)]; simp [Ne.symm q]
theorem starred_eq (a : List UInt8) : ∀ (n : Nat) (t : List UInt8) (p : UInt64) (r : List UInt8), Rest t p (a ++ 15 :: r) → 15 ∉ a → a.length < n → (starred n t p == 1) = decide (1 ∈ a ∨ 2 ∈ a) := by
  induction a with
  | nil => intro n t p r h _ hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
           rw [starred, h.head]; rfl
  | cons b a ih =>
    intro n t p r h hb hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [List.mem_cons, not_or] at hb; simp only [List.length_cons] at hn
    rw [starred, h.head, List.cons_append, List.headD_cons, show ((b.toUInt64 == 15) = decide (b = 15)) from same8 b 15, show ((b.toUInt64 == 1) = decide (b = 1)) from same8 b 1, show ((b.toUInt64 == 2) = decide (b = 2)) from same8 b 2, if_neg (by simp [Ne.symm hb.1])]
    by_cases q : b = 1 ∨ b = 2
    · rw [if_pos (by simpa using q)]; rcases q with rfl | rfl <;> simp
    · rw [if_neg (by simpa using q), ih n t (p + 1) r h.next hb.2 (by omega)]; simp only [not_or] at q; simp [Ne.symm q.1, Ne.symm q.2]
theorem Good.lits {w} (h : Good w) (q : (16 : UInt8) ∉ body w) : ∃ xs : List UInt8, w = xs.map (.lit · false) ∧ ∀ b ∈ xs, Shell.plain b = true := by
  obtain ⟨xs, r, rfl, h1, h2, h3⟩ := h
  rcases h2 with rfl | h2
  · exact ⟨xs, by simp, h1⟩
  · cases r with
    | nil => cases h2
    | cons p r => simp at h2; subst h2; exact absurd (by simp [body, pc]) q
theorem bare_none {w} (g : Good w) : Shell.bare w = none ↔ 16 ∈ body w := by
  constructor
  · intro h; apply Decidable.byContradiction; intro q; obtain ⟨xs, rfl, _⟩ := g.lits q
    rw [(bare_eq _ xs).2 rfl] at h; cases h
  · intro q; cases e : Shell.bare w with
    | none => rfl
    | some xs =>
      have := (bare_eq w xs).1 e; subst this
      rw [body_lits] at q; obtain ⟨b, hb, e2⟩ := List.mem_map.1 q
      have := g.ok (.lit b false) (List.mem_map.2 ⟨b, hb, rfl⟩); exact absurd e2 (plain_star b this).2.1
theorem star12 : ∀ b : UInt8, ((1 : UInt8) = isStar b ∨ 2 = isStar b) ↔ (b = 42 ∨ b = 63) ∨ b = 1 ∨ b = 2 := allBytes (by decide +kernel)
theorem small1 : ∀ b : UInt8, (32 ≤ b ∨ b = 10) → (1 : UInt8) ≠ b ∧ 2 ≠ b ∧ 12 ≠ b := allBytes (by decide +kernel)
theorem plain1 : ∀ b : UInt8, Shell.plain b = true → 32 ≤ b := allBytes (by decide +kernel)
theorem star_piece {p} (h : Ok p) : ((1 : UInt8) ∈ pc p ∨ 2 ∈ pc p) ↔ Shell.noStar [p] = false := by
  cases p with
  | quote => simp [pc, Shell.noStar]
  | status => simp [pc, Piece.code, Shell.noStar]
  | var x =>
    simp only [pc, Piece.code, Shell.noStar, List.mem_cons, List.mem_append, List.all_cons, List.all_nil, Bool.and_true, Bool.true_eq_false, iff_false]
    have := fun q => (small1 _ (.inl (name_all h 1 q).1)).1 rfl
    have := fun q => (small1 _ (.inl (name_all h 2 q).1)).2.1 rfl
    simp_all
  | lit b q =>
    cases q with
    | true => have := small1 b h; simp [pc, Piece.code, Shell.noStar, this]
    | false =>
      have hb := body_lits [b]; simp only [body, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
      have := small1 b (.inl (plain1 b h))
      rw [hb, List.mem_singleton, List.mem_singleton, star12]; simp [Shell.noStar, Ne.symm this.1, Ne.symm this.2.1]
      constructor
      · intro z z1; rcases z with z | z; exact absurd z z1; exact z
      · intro z; by_cases z1 : b = 42; exact .inl z1; exact .inr (z z1)
theorem noStar_cons (p w) : Shell.noStar (p :: w) = (Shell.noStar [p] && Shell.noStar w) := by simp [Shell.noStar]
theorem star_word {w} (h : ∀ p ∈ w, Ok p) : ((1 : UInt8) ∈ body w ∨ 2 ∈ body w) ↔ Shell.noStar w = false := by
  induction w with
  | nil => simp [Shell.noStar]
  | cons p w ih =>
    have a := star_piece (h p (by simp)); have b := ih fun q hq => h q (by simp [hq])
    rw [noStar_cons]; simp only [body, List.flatMap_cons, List.mem_append, Bool.and_eq_false_iff] at *; rw [← a, ← b]
    constructor <;> rintro ((z | z) | (z | z)) <;> simp [z]
/-! ## Copies -/
def noQ (a : List UInt8) : List UInt8 := a.filter (· ≠ 16)
theorem take_eq (a : List UInt8) : ∀ (n : Nat) (t : List UInt8) (i e : UInt64) (r o : List UInt8), Rest t i (a ++ r) → e.toNat = i.toNat + a.length → a.length ≤ n → take n t i e 0 o = o ++ noQ a := by
  induction a with
  | nil => intro n t i e r o h he _; have : ¬ i < e := by rw [lt64, he]; simp
           cases n <;> simp [take, noQ, this]
  | cons b a ih =>
    intro n t i e r o h he hn; cases n with
    | zero => simp at hn
    | succ n =>
      have l := h.size; have hx := h.1; simp only [List.length_cons, List.cons_append, List.length_append] at l hn he
      rw [take, if_pos (by rw [lt64]; omega), h.head, List.cons_append, List.headD_cons, ih n t (i + 1) e r _ h.next (by rw [add i 1 (by simp; omega)]; simp; omega) (by omega),
        show ((b.toUInt64 == 16) = decide (b = 16)) from same8 b 16]
      by_cases q : b = 16
      · simp [q, noQ]
      · rw [if_neg (by simp [q]), if_neg (by simp), if_neg (by simp)]; simp [q, noQ, put]
/-- with `*` and `?` as letters -/
def flat (a : List UInt8) : List UInt8 := (noQ a).map fun b => if b = 1 then 42 else if b = 2 then 63 else b
theorem take_flat (a : List UInt8) : ∀ (n : Nat) (t : List UInt8) (i e : UInt64) (r o : List UInt8), Rest t i (a ++ r) → e.toNat = i.toNat + a.length → a.length ≤ n → take n t i e 1 o = o ++ flat a := by
  induction a with
  | nil => intro n t i e r o h he _; have : ¬ i < e := by rw [lt64, he]; simp
           cases n <;> simp [take, noQ, flat, this]
  | cons b a ih =>
    intro n t i e r o h he hn; cases n with
    | zero => simp at hn
    | succ n =>
      have l := h.size; have hx := h.1; simp only [List.length_cons, List.cons_append, List.length_append] at l hn he
      rw [take, if_pos (by rw [lt64]; omega), h.head, List.cons_append, List.headD_cons, ih n t (i + 1) e r _ h.next (by rw [add i 1 (by simp; omega)]; simp; omega) (by omega),
        show ((b.toUInt64 == 16) = decide (b = 16)) from same8 b 16, show ((b.toUInt64 == 1) = decide (b = 1)) from same8 b 1, show ((b.toUInt64 == 2) = decide (b = 2)) from same8 b 2]
      by_cases q : b = 16
      · simp [q, noQ, flat]
      by_cases q1 : b = 1
      · subst q1; simp [noQ, flat, put]
      by_cases q2 : b = 2
      · subst q2; simp [noQ, flat, put]
      · simp [q, q1, q2, noQ, flat, put]
theorem noQ_app (a b) : noQ (a ++ b) = noQ a ++ noQ b := by simp [noQ]
theorem noQ_pc {p} (h : Ok p) : noQ (pc p) = p.code := by
  cases p with
  | quote => rfl
  | status => rfl
  | var x =>
    have : noQ x = x := List.filter_eq_self.2 fun b hb => by simpa using (big_ne b (.inl (name_all h b hb).1)).2.1
    simp only [pc, Piece.code, ← List.cons_append]; rw [noQ_app]; rw [show (3 :: x) = [3] ++ x from rfl, noQ_app, this]; rfl
  | lit b q =>
    cases q with
    | true => simp only [pc, Piece.code, if_true]; simpa [noQ] using (big_ne b h).2.1
    | false =>
      have hb := body_lits [b]; simp only [body, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
      have := (plain_star b h).2.1
      show noQ (pc (.lit b false)) = pc (.lit b false); rw [hb]; simpa [noQ] using this
theorem noQ_body {w} (h : ∀ p ∈ w, Ok p) : noQ (body w) = w.flatMap Piece.code := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [show body (p :: w) = pc p ++ body w from rfl, noQ_app, noQ_pc (h p (by simp)), ih fun q hq => h q (by simp [hq])]; rfl
theorem noQ_word {w} (g : Good w) : noQ (12 :: (body w ++ [15])) = Shell.wordCode w := by
  rw [show (12 :: (body w ++ [15])) = [12] ++ (body w ++ [15]) from rfl, noQ_app, noQ_app, noQ_body g.ok]; rfl
def flatPiece : Piece → List UInt8 | .lit b _ => [b] | p => p.code
theorem flat_pc {p} (h : Ok p) : flat (pc p) = flatPiece p := by
  rw [flat, noQ_pc h]
  cases p with
  | quote => rfl
  | status => rfl
  | var x =>
    have : x.map (fun b => if b = 1 then (42 : UInt8) else if b = 2 then 63 else b) = x := by
      conv => rhs; rw [← List.map_id x]
      exact List.map_congr_left fun b hb => by have := small1 b (.inl (name_all h b hb).1); simp [Ne.symm this.1, Ne.symm this.2.1]
    simp only [Piece.code, flatPiece, ← List.cons_append]; rw [List.map_append, List.map_cons, this]; rfl
  | lit b q =>
    cases q with
    | true => have := small1 b h; simp [Piece.code, flatPiece, Ne.symm this.1, Ne.symm this.2.1]
    | false =>
      have := small1 b (.inl (plain1 b h)); simp only [Piece.code, flatPiece, Bool.false_eq_true, if_false]
      by_cases q : b = 42; · subst q; rfl
      by_cases q1 : b = 63; · subst q1; rfl
      simp [q, q1, Ne.symm this.1, Ne.symm this.2.1]
theorem flat_app (a b) : flat (a ++ b) = flat a ++ flat b := by simp [flat, noQ]
theorem flat_body {w} (h : ∀ p ∈ w, Ok p) : flat (body w) = w.flatMap flatPiece := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [show body (p :: w) = pc p ++ body w from rfl, flat_app, flat_pc (h p (by simp)), ih fun q hq => h q (by simp [hq])]; rfl
/-- a word is copied from its beginning to behind its end -/
theorem take_word {t p w ts} (h : Rest t p (toks (.word w :: ts))) (g : Good w) (o) : take (len' t) t p (past (len' t) t p) 0 o = o ++ Shell.wordCode w := by
  have e := (past_word h g).2; have h := rest_word h; have f := h.fuel
  have h' : Rest t p ((12 :: (body w ++ [15])) ++ toks ts) := by simpa using h
  rw [take_eq _ _ t p _ (toks ts) o h' (by rw [e]; simp; omega) (by simp at f ⊢; omega), noQ_word g]
/-! ## A tool -/
/-- what is known of a command that was read: its names are names, its words are as they come from the letters -/
class Fine (A : Type) where fine : A → Prop
def OkW (w : Word) : Prop := ∀ p ∈ w, Ok p
def FineS (c : Simple) : Prop := (∀ w ∈ c.words, OkW w) ∧ c.words ≠ [] ∧ ∀ f, c.file = some f → OkW f ∧ Shell.noStar f = true
def FineC : Shell.Cmd → Prop
  | .pipe l => l ≠ [] ∧ ∀ c ∈ l, FineS c
  | .set x w => Shell.isName x = true ∧ OkW w
  | .then' a b | .and a b | .or a b => FineC a ∧ FineC b
  | .cond c a b => FineC c ∧ FineC a ∧ FineC b
  | .each x l a => Shell.isName x = true ∧ (∀ w ∈ l, OkW w) ∧ FineC a
  | _ => True
instance : Fine Shell.Cmd := ⟨FineC⟩
instance : Fine (List Simple) := ⟨fun l => l ≠ [] ∧ ∀ c ∈ l, FineS c⟩
/-- how the program says what comes of reading: `r` for `s`, whose tape would be `c` -/
def Got [Fine A] (t : List UInt8) (r : List UInt8 × UInt64) (c : A → List UInt8) (o : List UInt8) : Res (A × List Tok) → Prop
  | .ok (a, ts) => r.1 = o ++ c a ∧ Rest t r.2 (toks ts) ∧ (∀ a ∈ ts, GoodT a) ∧ Fine.fine a
  | .more => r.2 = 8589934592
  | .no why => Why r.2 why
theorem Rest.low {t p a} (h : Rest t p a) : ¬ 4294967296 ≤ p := by rw [UInt64.le_iff_toNat_le]; have := h.1; have := h.2.1; simp; omega
theorem le_past {t p w ts} (h : Rest t p (toks (.word w :: ts))) (g : Good w) : p < past (len' t) t p := by rw [lt64, (past_word h g).2]; omega
theorem simple_fine (n : Nat) : ∀ (ts : List Tok) (c d : Simple) (r : List Tok), ts.length ≤ n → (∀ a ∈ ts, GoodT a) → (∀ w ∈ c.words, OkW w) → (∀ f, c.file = some f → OkW f ∧ Shell.noStar f = true) → Shell.simple c ts = .ok (d, r) → FineS d := by
  induction n with
  | zero => intro ts c d r hn g h1 h2 h
            have : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; rw [Shell.simple] at h; split at h; cases h; cases h; rename_i q; exact ⟨h1, q, h2⟩; all_goals (intros; contradiction)
  | succ n ih =>
    intro ts c d r hn g h1 h2 h
    have stop : (if c.words = [] then Shell.said "a tool is wanted" else Res.ok (c, ts)) = .ok (d, r) → FineS d := by
      intro h; split at h; cases h; cases h; rename_i q; exact ⟨h1, q, h2⟩
    cases ts with
    | nil => exact stop (by simpa [Shell.simple] using h)
    | cons a ts =>
      cases a with
      | word w =>
        rw [Shell.simple] at h
        refine ih ts { c with words := c.words ++ [w] } d r (by simpa using hn) (fun a ha => g a (by simp [ha])) ?_ h2 h
        intro x hx; rcases List.mem_append.1 hx with hx | hx; exact h1 x hx
        rw [List.mem_singleton.1 hx]; exact (g (.word w) (by simp)).ok
      | less =>
        cases ts with
        | nil => cases h
        | cons a ts =>
          cases a with
          | word w =>
            rw [Shell.simple] at h; split at h; cases h; rename_i q
            refine ih ts { c with file := some w } d r (by simp at hn; omega) (fun a ha => g a (by simp [ha])) h1 ?_ h
            intro f hf; cases hf; exact ⟨(g (.word w) (by simp)).ok, by simpa using (not_or.1 q).2⟩
          | _ => cases h
      | _ => exact stop (by simpa [Shell.simple] using h)
/-- **a tool with its words and its file**; `tool` finds its end or the mistake, `wrds` and `file` make the tape -/
theorem tool_eq (n : Nat) : ∀ (ts : List Tok) (t : List UInt8) (p : UInt64) (c : Simple) (nw nf : Nat), Rest t p (toks ts) → (∀ a ∈ ts, GoodT a) → (toks ts).length < 2 * n → (toks ts).length < 2 * nw → (toks ts).length < 2 * nf →
    match Shell.simple c ts with
    | .ok (d, r) => Rest t (tool n t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) (toks r) ∧ (∀ a ∈ r, GoodT a) ∧ p.toNat ≤ (tool n t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)).toNat ∧
        ∃ ws, d.words = c.words ++ ws ∧ (∀ o, wrds nw t p (tool n t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) o = o ++ ws.flatMap Shell.wordCode) ∧
          (c.file.isSome → d.file = c.file) ∧ (c.file = none → ∀ o, file nf t p (tool n t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) o = o ++ match d.file with | none => [] | some f => 11 :: Shell.wordCode f)
    | .more => False
    | .no why => Why (tool n t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) why := by
  induction n with
  | zero => intro ts t p c nw nf _ _ h; omega
  | succ n ih =>
    intro ts t p c nw nf h g hn hw hf
    obtain ⟨nw, rfl⟩ : ∃ j, nw = j + 1 := ⟨nw - 1, by omega⟩
    obtain ⟨nf, rfl⟩ : ∃ j, nf = j + 1 := ⟨nf - 1, by omega⟩
    have r12 : (rd t p == 12) = decide (first ts = 12) := at_tok h 12
    have r11 : (rd t p == 11) = decide (first ts = 11) := at_tok h 11
    -- what neither begins a word nor a file
    have stop : first ts ≠ 12 → first ts ≠ 11 → Shell.simple c ts = (if c.words = [] then Shell.said "a tool is wanted" else .ok (c, ts)) →
        match Shell.simple c ts with
        | .ok (d, r) => Rest t (tool (n + 1) t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) (toks r) ∧ (∀ a ∈ r, GoodT a) ∧ p.toNat ≤ (tool (n + 1) t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)).toNat ∧
            ∃ ws, d.words = c.words ++ ws ∧ (∀ o, wrds (nw + 1) t p (tool (n + 1) t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) o = o ++ ws.flatMap Shell.wordCode) ∧
              (c.file.isSome → d.file = c.file) ∧ (c.file = none → ∀ o, file (nf + 1) t p (tool (n + 1) t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) o = o ++ match d.file with | none => [] | some f => 11 :: Shell.wordCode f)
        | .more => False
        | .no why => Why (tool (n + 1) t p (if c.words = [] then 0 else 1) (if c.file.isSome then 1 else 0)) why := by
      intro n12 n11 e
      have T : ∀ a b, tool (n + 1) t p a b = if a == 0 then 51539607552 else p := by
        intro a b; rw [tool, r12, r11, if_neg (by simp [n12]), if_neg (by simp [n11])]
      rw [e]; simp only [T]
      by_cases q : c.words = []
      · simp only [q, if_true]; rw [if_pos (by decide)]; exact (by decide +kernel : Why 51539607552 (txt "a tool is wanted"))
      · simp only [q, if_false]
        rw [if_neg (by decide)]
        have ir : ¬ p < p := by rw [lt64]; omega
        exact ⟨h, g, Nat.le_refl _, [], by simp, fun o => by simp [wrds, ir], by simp, fun z o => by simp [file, ir, z]⟩
    cases ts with
    | nil => exact stop (by simp [first]) (by simp [first]) (by simp [Shell.simple])
    | cons a ts =>
      have lw : ∀ w r, (toks (.word w :: r)).length = (body w).length + 2 + (toks r).length := by intro w r; simp [toks, tc]; omega
      have ll : ∀ r, (toks (.less :: r)).length = 1 + (toks r).length := by intro r; simp [toks, tc]; omega
      have g' : ∀ a ∈ ts, GoodT a := fun b hb => g b (by simp [hb])
      cases a with
      | word w =>
        rw [lw] at hn hw hf
        have gw : Good w := g (.word w) (by simp)
        have pw := past_word h gw
        have I := ih ts t _ { c with words := c.words ++ [w] } nw nf pw.1 g' (by omega) (by omega) (by omega)
        rw [Shell.simple, tool, r12, if_pos (by rfl)]
        simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, if_false] at I
        revert I
        generalize hE : tool n t (past (len' t) t p) 1 (if c.file.isSome then 1 else 0) = E
        cases Shell.simple { c with words := c.words ++ [w] } ts with
        | more => exact id
        | no why => exact id
        | ok x =>
          rintro ⟨i1, i2, i3, ws, i4, i5, i6, i7⟩
          have lt : p < E := by rw [lt64]; omega
          have r11' : (rd t p == 11) = false := r11
          refine ⟨i1, i2, by omega, w :: ws, by rw [i4]; simp, fun o => ?_, i6, fun z o => ?_⟩
          · rw [wrds, if_pos lt, if_neg (by simp [r11']), i5, take_word h gw]; simp
          · rw [file, if_pos lt, if_neg (by simp [r11']), i7 z]
      | less =>
        have r12' : (rd t p == 12) = false := r12
        have r11' : (rd t p == 11) = true := r11
        have h1 : Rest t (p + 1) (toks ts) := h.next
        have r12n : (rd t (p + 1) == 12) = decide (first ts = 12) := at_tok h1 12
        have p1 : (p + 1).toNat = p.toNat + 1 := by have := h.size; have := h.1; simp [tc] at this; exact (add p 1 (by simp; omega)).trans rfl
        have none' : first ts ≠ 12 → Shell.simple c (.less :: ts) = Shell.said "a file is wanted after <" := by
          intro q; cases ts with
          | nil => rfl
          | cons a ts => cases a <;> first | rfl | exact absurd rfl q
        by_cases q : first ts = 12
        · obtain ⟨w, ts, rfl⟩ : ∃ w ts', ts = .word w :: ts' := by
            cases ts with
            | nil => cases q
            | cons a ts => cases a <;> first | exact ⟨_, _, rfl⟩ | cases q
          have gw : Good w := g' (.word w) (by simp)
          have pw := past_word h1 gw
          rw [ll, lw] at hn hw hf
          have hs : (starred (len' t) t (p + 1) == 1) = !Shell.noStar w := by
            have h2 := rest_word h1; have f := h2.fuel
            rw [starred_eq (12 :: body w) _ t _ (toks ts) h2 (by simp only [List.mem_cons, not_or]; exact ⟨by decide, body15 gw⟩) (by simp at f ⊢; omega)]
            have := star_word gw.ok
            rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', List.mem_cons, show ¬ (1 : UInt8) = 12 by decide, show ¬ (2 : UInt8) = 12 by decide, false_or]; exact this
          have T : ∀ a b, tool (n + 1) t p a b = if (b == 1 || !Shell.noStar w) = true then 42949672960 else tool n t (past (len' t) t (p + 1)) a 1 := by
            intro a b; rw [tool, if_neg (by simp [r12']), if_pos r11', if_pos (by rw [r12n]; rfl), hs]
          rw [Shell.simple]; simp only [T]
          by_cases q1 : c.file.isSome ∨ ¬ Shell.noStar w = true
          · rw [if_pos q1, if_pos (by rcases q1 with q1 | q1 <;> simp [q1])]; exact (by decide +kernel : Why 42949672960 (txt "one file after <, without * and ?"))
          · have q1 := not_or.1 q1
            have z : ((if c.file.isSome = true then (1 : UInt64) else 0) == 1 || !Shell.noStar w) = false := by have := Decidable.not_not.1 q1.2; simp [q1.1, this]
            rw [if_neg (not_or.2 q1), z, if_neg (c := false = true) (by decide)]
            have fn : c.file = none := by simpa using q1.1
            have I := ih ts t _ { c with file := some w } nw nf pw.1 (fun b hb => g' b (by simp [hb])) (by omega) (by omega) (by omega)
            simp only [Option.isSome_some, if_true] at I
            revert I
            generalize hE : tool n t (past (len' t) t (p + 1)) (if c.words = [] then 0 else 1) 1 = E
            cases Shell.simple { c with file := some w } ts with
            | more => exact id
            | no why => exact id
            | ok x =>
              rintro ⟨i1, i2, i3, ws, i4, i5, i6, i7⟩
              have lt : p < E := by rw [lt64]; omega
              refine ⟨i1, i2, by omega, ws, i4, fun o => ?_, fun z => absurd z (by simp [fn]), fun z o => ?_⟩
              · rw [wrds, if_pos lt, if_pos r11', i5]
              · rw [file, if_pos lt, if_pos r11', i6 trivial]; dsimp only
                have h2 : Rest t p ((11 :: 12 :: (body w ++ [15])) ++ toks ts) := by simpa [toks, tc] using h
                have f := h2.fuel
                rw [take_eq _ _ t p _ (toks ts) o h2 (by rw [pw.2, p1]; simp; omega) (by simp at f ⊢; omega), ← noQ_word gw]; rfl
        · have T : ∀ a b, tool (n + 1) t p a b = 47244640256 := by intro a b; rw [tool, if_neg (by simp [r12']), if_pos r11', if_neg (by simp [r12n, q])]
          rw [none' q]; simp only [T]
          exact (by decide +kernel : Why 47244640256 (txt "a file is wanted after <"))
      | _ => exact stop (by simp [first]) (by simp [first]) (by simp [Shell.simple])
end Parse
