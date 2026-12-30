-- SPDX-License-Identifier: GPL-2.0-only
import ParseLex
/-! # nano/parse.lean, second part: what is read from the row of words and signs is what stands there -/
namespace Parse
open Shell (Piece Word Tok Res Mode)
/-! ## Words as they come from the letters -/
def isStar (b : UInt8) : UInt8 := if b = 42 then 1 else if b = 63 then 2 else b
/-- what a piece may be -/
def Ok : Piece → Prop
  | .lit b false => Shell.plain b = true
  | .lit b true => 32 ≤ b ∨ b = 10
  | .var x => Shell.isName x = true
  | _ => True
/-- first letters without quotes, then nothing or a quote and all else -/
def Good (w : Word) : Prop := ∃ (xs : List UInt8) (r : Word), w = xs.map (.lit · false) ++ r ∧ (∀ b ∈ xs, Shell.plain b = true) ∧ (r = [] ∨ r.head? = some .quote) ∧ ∀ p ∈ r, Ok p
def GoodT : Tok → Prop | .word w => Good w | _ => True
theorem good_nil : Good [] := ⟨[], [], rfl, by simp, .inl rfl, by simp⟩
theorem good_snoc {w p} (h : Good w) (hp : Ok p) (q : p = .quote ∨ (∃ b, p = .lit b false) ∨ .quote ∈ w) : Good (w ++ [p]) := by
  obtain ⟨xs, r, rfl, h1, h2, h3⟩ := h
  rcases h2 with rfl | h2
  · rcases q with rfl | ⟨b, rfl⟩ | q
    · exact ⟨xs, [.quote], by simp, h1, .inr rfl, by simp [Ok]⟩
    · exact ⟨xs ++ [b], [], by simp, by simp only [List.mem_append, List.mem_singleton]; rintro c (hc | rfl); exact h1 c hc; exact hp, .inl rfl, by simp⟩
    · simp at q
  · refine ⟨xs, r ++ [p], by simp, h1, .inr (by cases r <;> simp_all), ?_⟩
    simp only [List.mem_append, List.mem_singleton]; rintro c (hc | rfl); exact h3 c hc; exact hp
abbrev toks (ts : List Tok) : List UInt8 := ts.flatMap tc
theorem cut_len (p : UInt8 → Bool) (u : List UInt8) : (u.takeWhile p).length + (u.drop (u.takeWhile p).length).length = u.length := by
  rw [← List.length_append, cut_at]
theorem lex_good (k : Nat) : ∀ (m : Mode) (w : Option Word) (t : List UInt8) (ts : List Tok), Typed t → (mq m ≠ 0 → .quote ∈ w.getD []) → Good (w.getD []) →
    Shell.lex k m w t = .ok ts → (∀ a ∈ ts, GoodT a) ∧ (toks ts).length ≤ (opn w).length + 3 * t.length + 1 := by
  induction k with
  | zero => intro m w t ts _ _ _ h; simp [Shell.lex, Shell.said] at h
  | succ k ih =>
    intro m w t ts ty hm hw h
    have fgood : ∀ a ∈ Shell.flush w, GoodT a := by cases w <;> simp_all [Shell.flush, GoodT]
    have flen : (toks (Shell.flush w)).length ≤ (opn w).length + 1 := by cases w <;> simp [Shell.flush, opn, tc]
    cases t with
    | nil =>
      cases m with
      | plain => simp only [Shell.lex, Res.ok.injEq] at h; subst h; exact ⟨fgood, by simp only [List.length_nil]; omega⟩
      | _ => simp [Shell.lex] at h
    | cons b t =>
      have ty1 := tail_typed ty
      have tl : t.tail.length ≤ t.length := by simp
      -- one piece more
      have go : ∀ (m' : Mode) (p : Piece) (t' : List UInt8), Typed t' → Ok p → (p = .quote ∨ (∃ b, p = .lit b false) ∨ .quote ∈ w.getD []) → (mq m' ≠ 0 → .quote ∈ w.getD [] ++ [p]) → (pc p).length + 3 * t'.length + 1 ≤ 3 * (t.length + 1) →
          Shell.lex k m' (some (w.getD [] ++ [p])) t' = .ok ts → (∀ a ∈ ts, GoodT a) ∧ (toks ts).length ≤ (opn w).length + 3 * (b :: t).length + 1 := by
        intro m' p t' ht hp hq hm' hl h
        obtain ⟨r1, r2⟩ := ih m' (some (w.getD [] ++ [p])) t' ts ht hm' (good_snoc hw hp hq) h
        refine ⟨r1, ?_⟩
        have : (opn (some (w.getD [] ++ [p]))).length ≤ (opn w).length + 1 + (pc p).length := by cases w <;> simp [opn] <;> omega
        simp only [List.length_cons]; omega
      have op : ∀ (o : List Tok) (t' : List UInt8), Typed t' → t'.length ≤ t.length → (∀ a ∈ o, GoodT a) → (toks o).length ≤ 1 →
          (Shell.lex k .plain none t' >>= fun r => Res.ok (Shell.flush w ++ o ++ r)) = .ok ts → (∀ a ∈ ts, GoodT a) ∧ (toks ts).length ≤ (opn w).length + 3 * (b :: t).length + 1 := by
        intro o t' ht hl ho lo h
        cases e : Shell.lex k .plain none t' with
        | ok r =>
          rw [e] at h; have h : Shell.flush w ++ o ++ r = ts := Res.ok.inj h
          obtain ⟨r1, r2⟩ := ih .plain none t' r ht (fun z => absurd rfl z) good_nil e
          subst h; refine ⟨by simp only [List.mem_append]; rintro a ((q | q) | q); exact fgood a q; exact ho a q; exact r1 a q, ?_⟩
          simp only [toks, List.flatMap_append, List.length_append, List.length_cons, opn, List.length_nil] at *; omega
        | more => rw [e] at h; cases h
        | no _ => rw [e] at h; cases h
      cases m with
      | single =>
        have hq := hm (by decide)
        rw [Shell.lex] at h; split at h
        · obtain ⟨r1, r2⟩ := ih .plain w t ts ty1 (fun z => absurd rfl z) hw h; exact ⟨r1, by simp only [List.length_cons]; omega⟩
        · exact go .single (.lit b true) t ty1 (ty b (by simp)) (.inr (.inr hq)) (fun _ => by simp [hq]) (by simp [pc, Piece.code]; omega) h
      | double =>
        have hq := hm (by decide)
        rw [Shell.lex] at h; dsimp only at h; split at h
        · obtain ⟨r1, r2⟩ := ih .plain w t ts ty1 (fun z => absurd rfl z) hw h; exact ⟨r1, by simp only [List.length_cons]; omega⟩
        split at h; · cases h
        split at h
        · split at h
          · exact go .double .status _ ty1.tail trivial (.inr (.inr hq)) (fun _ => by simp [hq]) (by simp [pc, Piece.code] at tl ⊢; omega) h
          · generalize hu : (if t.head? = some 123 then t.tail else t) = u at h
            by_cases qn : Shell.isName (u.takeWhile Shell.letter) = true
            case neg => rw [if_pos qn] at h; cases h
            rw [if_neg (not_not_intro qn)] at h
            split at h; · cases h
            have tu : Typed u := by subst hu; split; exact ty1.tail; exact ty1
            have lu : u.length ≤ t.length := by subst hu; split; exact tl; exact Nat.le_refl _
            have ln := cut_len Shell.letter u
            have pos : 0 < (u.takeWhile Shell.letter).length := by cases z : u.takeWhile Shell.letter <;> simp_all [Shell.isName]
            have tc : Typed (u.drop (u.takeWhile Shell.letter).length) := fun d hd => tu d (List.mem_of_mem_drop hd)
            refine go .double (.var _) _ ?_ qn (.inr (.inr hq)) (fun _ => by simp [hq]) ?_ h
            · split; exact tc.tail; exact tc
            · have : ∀ (br : Prop) [Decidable br] (c : List UInt8), (if br then c.tail else c).length ≤ c.length := by intro br _ c; split <;> simp
              have := this (t.head? = some 123) (u.drop (u.takeWhile Shell.letter).length)
              simp only [pc, Piece.code, List.length_cons, List.length_append, List.length_nil]; omega
        · exact go .double (.lit b true) t ty1 (ty b (by simp)) (.inr (.inr hq)) (fun _ => by simp [hq]) (by simp [pc, Piece.code]; omega) h
      | plain =>
        rw [Shell.lex] at h; dsimp only at h
        split at h; · exact op [] t ty1 (Nat.le_refl _) (by simp) (by simp) h
        split at h; · exact op [.line] t ty1 (Nat.le_refl _) (by simp [GoodT]) (by simp [tc]) h
        split at h; · exact op [.semi] t ty1 (Nat.le_refl _) (by simp [GoodT]) (by simp [tc]) h
        split at h
        · split at h
          · exact op [.or] _ ty1.tail tl (by simp [GoodT]) (by simp [tc]) h
          · exact op [.pipe] t ty1 (Nat.le_refl _) (by simp [GoodT]) (by simp [tc]) h
        split at h
        · split at h
          · exact op [.and] _ ty1.tail tl (by simp [GoodT]) (by simp [tc]) h
          · cases h
        split at h
        · split at h; · cases h
          split at h; · cases h
          exact op [.less] t ty1 (Nat.le_refl _) (by simp [GoodT]) (by simp [tc]) h
        split at h; · exact go .single .quote t ty1 trivial (.inl rfl) (fun _ => by simp) (by simp [pc]; omega) h
        split at h; · exact go .double .quote t ty1 trivial (.inl rfl) (fun _ => by simp) (by simp [pc]; omega) h
        split at h
        · rename_i q; exact go .plain (.lit b false) t ty1 q (.inr (.inl ⟨b, rfl⟩)) (fun z => absurd rfl z) (by simp only [pc, Piece.code, Bool.false_eq_true, if_false]; split <;> (try split) <;> simp <;> omega) h
        split at h <;> cases h
/-! ## The bytes of a word -/
abbrev body (w : Word) : List UInt8 := w.flatMap pc
theorem body_lits (xs : List UInt8) : body (xs.map (.lit · false)) = xs.map isStar := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [body, List.map_cons, List.flatMap_cons] at *; rw [ih]; simp only [pc, Piece.code, isStar, Bool.false_eq_true, if_false]; split <;> (try split) <;> rfl
theorem plain_star : ∀ b : UInt8, Shell.plain b = true → isStar b ≠ 15 ∧ isStar b ≠ 16 ∧ isStar b ≠ 12 ∧ (isStar b = b ∨ Shell.lower b = false ∧ Shell.letter b = false ∧ Shell.letter (isStar b) = false ∧ b ≠ 61) := allBytes (by decide +kernel)
theorem letter_big : ∀ b : UInt8, (Shell.lower b = true ∨ Shell.digit b = true ∨ b = 95) → 32 ≤ b ∧ b ≠ 42 ∧ b ≠ 63 ∧ b ≠ 47 ∧ Shell.letter b = true := allBytes (by decide +kernel)
theorem name_all {x} (h : Shell.isName x = true) : ∀ b ∈ x, 32 ≤ b ∧ b ≠ 42 ∧ b ≠ 63 ∧ b ≠ 47 ∧ Shell.letter b = true := by
  simp only [Shell.isName, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h; exact fun b hb => letter_big b (h.2 b hb)
theorem big_ne : ∀ b : UInt8, 32 ≤ b ∨ b = 10 → b ≠ 15 ∧ b ≠ 16 ∧ b ≠ 0 := allBytes (by decide +kernel)
theorem Good.ok {w} (h : Good w) : ∀ p ∈ w, Ok p := by
  obtain ⟨xs, r, rfl, h1, h2, h3⟩ := h; simp only [List.mem_append, List.mem_map]
  rintro p (⟨b, hb, rfl⟩ | hp); exact h1 b hb; exact h3 p hp
theorem pc15 {p} (h : Ok p) : (15 : UInt8) ∉ pc p := by
  cases p with
  | quote => simp [pc]
  | status => simp [pc, Piece.code]
  | var x => simp only [pc, Piece.code, List.mem_cons, List.mem_append]; rintro (q | q | q | q); simp at q; exact (big_ne _ (.inl (name_all h _ q).1)).1 rfl; simp at q
  | lit b q =>
    cases q with
    | true => simp only [pc, Piece.code, if_true, List.mem_singleton]; exact fun q => (big_ne b h).1 q.symm
    | false => have := body_lits [b]; simp only [body, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at this; rw [this]; simp only [List.mem_singleton]; exact fun q => (plain_star b h).1 q.symm
theorem body15 {w} (h : Good w) : (15 : UInt8) ∉ body w := by
  simp only [body, List.mem_flatMap, not_exists, not_and]; exact fun p hp => pc15 (h.ok p hp)
/-! ## Behind a word, behind new lines -/
theorem past_eq (a : List UInt8) : ∀ (n : Nat) (t : List UInt8) (p : UInt64) (r : List UInt8), Rest t p (a ++ 15 :: r) → 15 ∉ a → a.length < n → Rest t (past n t p) r ∧ (past n t p).toNat = p.toNat + a.length + 1 := by
  induction a with
  | nil =>
    intro n t p r h _ hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have s := h.size; have := h.1; simp at s
    rw [past, if_pos (h.lt.2 (by simp)), h.head]; exact ⟨h.next, by rw [if_pos (by rfl), add p 1 (by simp; omega)]; rfl⟩
  | cons b a ih =>
    intro n t p r h hb hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [List.mem_cons, not_or] at hb; simp only [List.length_cons] at hn
    have s := h.size; have := h.1; simp at s
    have hd : (b.toUInt64 == 15) = false := by rw [show ((b.toUInt64 == 15) = decide (b = 15)) from same8 b 15]; simpa using Ne.symm hb.1
    rw [past, if_pos (h.lt.2 (by simp)), h.head]
    simp only [List.cons_append, List.headD_cons, hd, Bool.false_eq_true, if_false]
    obtain ⟨r1, r2⟩ := ih n t (p + 1) r h.next hb.2 (by omega)
    exact ⟨r1, by rw [r2, add p 1 (by simp; omega), List.length_cons]; simp; omega⟩
/-- behind the word that begins here -/
theorem past_word {t p w ts} (h : Rest t p (toks (.word w :: ts))) (g : Good w) : Rest t (past (len' t) t p) (toks ts) ∧ (past (len' t) t p).toNat = p.toNat + (body w).length + 2 := by
  have e : toks (.word w :: ts) = (12 :: body w) ++ 15 :: toks ts := by simp [toks, tc]
  rw [e] at h; have s := h.fuel
  have := past_eq (12 :: body w) (len' t) t p (toks ts) h (by simp only [List.mem_cons, not_or]; exact ⟨by decide, body15 g⟩) (by simp at s ⊢; omega)
  exact ⟨this.1, by rw [this.2]; simp; omega⟩
/-- the first byte of a word or sign tells which it is -/
def first : List Tok → UInt8 | [] => 0 | .word _ :: _ => 12 | .semi :: _ => 6 | .line :: _ => 7 | .pipe :: _ => 8 | .and :: _ => 9 | .or :: _ => 10 | .less :: _ => 11
theorem at_tok {t p ts} (h : Rest t p (toks ts)) (c : UInt8) : (rd t p == c.toUInt64) = decide (first ts = c) := by
  rw [h.head, same8]; congr 1; cases ts with | nil => rfl | cons a ts => cases a <;> rfl
theorem tc_pos (a : Tok) : 0 < (tc a).length := by cases a <;> simp [tc]
theorem toks_len (ts : List Tok) : ts.length ≤ (toks ts).length := by
  induction ts with | nil => simp | cons a ts ih => have := tc_pos a; simp only [toks, List.flatMap_cons, List.length_append, List.length_cons] at *; omega
theorem toks_nil {ts} : toks ts = [] ↔ ts = [] := by
  constructor
  · intro h; have := toks_len ts; rw [h] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
  · rintro rfl; rfl
theorem lines_eq (ts : List Tok) : ∀ (n : Nat) (t : List UInt8) (p : UInt64), Rest t p (toks ts) → ts.length ≤ n → Rest t (lines n t p) (toks (Shell.lines ts)) := by
  induction ts with
  | nil => intro n t p h _; cases n with
           | zero => exact h
           | succ n => rw [lines, show ((rd t p == 7) = false) from at_tok h 7]; exact h
  | cons a ts ih =>
    intro n t p h hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [lines, show ((rd t p == 7) = decide (first (a :: ts) = 7)) from at_tok h 7]
    by_cases q : a = .line
    · subst q; rw [if_pos (by rfl)]; exact ih n t (p + 1) h.next (by simpa using hn)
    · rw [if_neg (by cases a <;> simp_all [first]), Shell.lines, List.dropWhile_cons, if_neg (by simpa using q)]; exact h
theorem lines_at {t p ts} (h : Rest t p (toks ts)) : Rest t (lines (len' t) t p) (toks (Shell.lines ts)) := lines_eq ts _ t p h (Nat.le_trans (toks_len ts) h.fuel)
/-! ## Which word it is -/
def unpack : Nat → UInt64 → Option (List UInt8)
  | 0, _ => none
  | n + 1, s => if s == 0 then some [] else (unpack n (s >>> 8)).map ((s &&& 255).toUInt8 :: ·)
theorem named_eq (n : Nat) : ∀ (s : UInt64) (l a : List UInt8) (t : List UInt8) (p : UInt64) (r : List UInt8), unpack n s = some l → 15 ∉ l → 15 ∉ a → Rest t p (a ++ 15 :: r) → (named n t p s == 1) = decide (a = l) := by
  induction n with
  | zero => intro s l a t p r h; cases h
  | succ n ih =>
    intro s l a t p r hs hl ha h
    rw [unpack] at hs; rw [named]; split at hs
    · rename_i q; cases hs; rw [if_pos q, h.head]; cases a with
      | nil => rfl
      | cons b a =>
        simp only [List.mem_cons, not_or] at ha
        rw [if_neg (by rw [List.cons_append, List.headD_cons, show ((b.toUInt64 == 15) = decide (b = 15)) from same8 b 15]; simpa using Ne.symm ha.1)]; rfl
    · rename_i q; rw [if_neg q]
      cases e : unpack n (s >>> 8) with
      | none => rw [e] at hs; cases hs
      | some l' =>
        rw [e] at hs; simp only [Option.map_some, Option.some.injEq] at hs; subst hs
        simp only [List.mem_cons, not_or] at hl
        have c : s &&& 255 = (s &&& 255).toUInt8.toUInt64 := by
          apply UInt64.toNat_inj.1; simp only [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and]
          have : s.toNat &&& UInt64.toNat 255 = s.toNat % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
          rw [this]; omega
        generalize (s &&& 255).toUInt8 = d at c hl ⊢
        rw [h.head, c, same8]
        cases a with
        | nil => simp only [List.nil_append, List.headD_cons]; rw [if_neg (by simp [hl.1])]; rfl
        | cons b a =>
          simp only [List.mem_cons, not_or] at ha; simp only [List.cons_append, List.headD_cons]
          by_cases q2 : b = d
          · rw [if_pos (by simp [q2]), ih _ l' a t (p + 1) r e hl.2 ha.2 h.next, decide_eq_decide]; simp only [List.cons.injEq, q2, true_and]
          · rw [if_neg (by simp [q2])]; exact (decide_eq_false (fun z => q2 (List.cons.inj z).1)).symm
theorem bare_eq (w : Word) : ∀ xs, Shell.bare w = some xs ↔ w = xs.map (.lit · false) := by
  induction w with
  | nil => intro xs; show some [] = some xs ↔ _; cases xs <;> simp
  | cons p w ih =>
    intro xs; simp only [Shell.bare, List.mapM_cons] at ih ⊢
    cases p with
    | lit b q =>
      cases q with
      | true => cases xs <;> simp
      | false =>
        cases xs with
        | nil => constructor
                 · intro h; cases e : (List.mapM _ w : Option (List UInt8)) with
                   | none => rw [e] at h; cases h
                   | some l => rw [e] at h; cases h
                 · intro h; cases h
        | cons c xs => simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.map_cons, List.cons.injEq, Piece.lit.injEq, and_true, ← ih xs]
                       constructor
                       · intro h; cases e : (List.mapM _ w : Option (List UInt8)) with
                         | none => rw [e] at h; cases h
                         | some l => rw [e] at h; simp at h; exact ⟨h.1, by rw [h.2]⟩
                       · rintro ⟨rfl, h⟩; rw [h]; rfl
    | _ => cases xs <;> simp
/-- a word in small letters and its bytes -/
theorem body_bare {w s} (g : Good w) (hs : ∀ b ∈ s, Shell.lower b = true) : body w = s ↔ Shell.bare w = some s := by
  have st : ∀ l : List UInt8, (∀ b ∈ l, Shell.lower b = true) → l.map isStar = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons b l ih =>
      have := letter_big b (.inl (hl b (by simp)))
      rw [List.map_cons, ih fun c hc => hl c (by simp [hc]), isStar, if_neg this.2.1, if_neg this.2.2.1]
  rw [bare_eq]
  constructor
  · intro h; obtain ⟨xs, r, rfl, h1, h2, h3⟩ := g
    have h2 : r = [] := by
      rcases h2 with h2 | h2; exact h2
      cases r with
      | nil => rfl
      | cons q r => simp at h2; subst h2; exact absurd (hs 16 (by rw [← h]; simp [body, pc])) (by decide)
    subst h2; rw [List.append_nil, body_lits] at h; rw [List.append_nil]; congr 1
    clear h3; induction xs generalizing s with
    | nil => simpa using h
    | cons b xs ih =>
      cases s with
      | nil => simp at h
      | cons c s =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [ih (fun b hb => hs b (by simp [hb])) (fun b hb => h1 b (by simp [hb])) h.2]
        rcases (plain_star b (h1 b (by simp))).2.2.2 with q | q
        · rw [← h.1, q]
        · have : Shell.letter c = true := (letter_big c (.inl (hs c (by simp)))).2.2.2.2
          rw [← h.1, q.2.2.1] at this; cases this
  · rintro rfl; rw [body_lits, st s hs]
/-- the packed constant `c` is the word `s` -/
def Pack (c : UInt64) (s : String) : Prop := unpack 9 c = some (txt s) ∧ ∀ b ∈ txt s, Shell.lower b = true
instance (c s) : Decidable (Pack c s) := inferInstanceAs (Decidable (_ ∧ _))
theorem is_eq {t p ts c s} (h : Rest t p (toks ts)) (g : ∀ a ∈ ts, GoodT a) (k : Pack c s) : (is t p c == 1) = Shell.isWord s ts := by
  rw [is, show ((rd t p == 12) = decide (first ts = 12)) from at_tok h 12]
  cases ts with
  | nil => rfl
  | cons a ts =>
    cases a with
    | word w =>
      have gw : Good w := g (.word w) (by simp)
      have e : toks (.word w :: ts) = 12 :: (body w ++ 15 :: toks ts) := by simp [toks, tc]
      have l15 : 15 ∉ txt s := fun q => absurd (k.2 15 q) (by decide)
      rw [e] at h
      rw [if_pos (by rfl), named_eq 9 c (txt s) (body w) t (p + 1) (toks ts) k.1 l15 (body15 gw) h.next]
      simp only [Shell.isWord, body_bare gw k.2]
    | _ => rfl
theorem closes_eq {t p ts} (h : Rest t p (toks ts)) (g : ∀ a ∈ ts, GoodT a) : (closes t p == 1) = Shell.closers.any (Shell.isWord · ts) := by
  rw [closes, is_eq h g (by decide +kernel : Pack _ "then"), is_eq h g (by decide +kernel : Pack _ "elif"), is_eq h g (by decide +kernel : Pack _ "else"), is_eq h g (by decide +kernel : Pack _ "fi"), is_eq h g (by decide +kernel : Pack _ "do"), is_eq h g (by decide +kernel : Pack _ "done")]
  simp only [Shell.closers, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]; split <;> simp_all
theorem foreign_eq {t p ts} (h : Rest t p (toks ts)) (g : ∀ a ∈ ts, GoodT a) : (foreign t p == 1) = Shell.unknown.any (Shell.isWord · ts) := by
  rw [foreign, is_eq h g (by decide +kernel : Pack _ "while"), is_eq h g (by decide +kernel : Pack _ "until"), is_eq h g (by decide +kernel : Pack _ "case"), is_eq h g (by decide +kernel : Pack _ "select"), is_eq h g (by decide +kernel : Pack _ "function"), is_eq h g (by decide +kernel : Pack _ "time"), is_eq h g (by decide +kernel : Pack _ "coproc"), is_eq h g (by decide +kernel : Pack _ "in")]
  simp only [Shell.unknown, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]; split <;> simp_all
end Parse
