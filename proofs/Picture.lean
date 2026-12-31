-- SPDX-License-Identifier: GPL-2.0-only
import Session
/-! # Theorem 4 of TRUSTED_SCREEN.md: from equal pictures to equal text, for every screen whose letters are `Apart`. That the three fonts are so is in Apart.lean. -/
def space : Cell := ⟨32, false⟩
def Good (c : Cell) : Prop := 32 < c.letter ∧ c.letter < 127
/-- pixel (x, y) of a cell for text, with a letter or without -/
def ink (s : Screen) (c : Option Cell) (x y : Nat) : Colour := match c with
  | some c => mix (if c.dim then dim else plain) (s.font c.letter x y)
  | none => back
/-- What a font must be: a space is empty, and any two of the visible letters, plain or dim, and the empty cell differ in a pixel, after the colours are mixed. -/
structure Apart (s : Screen) : Prop where
  w : 0 < s.w
  h : 2 < s.h      -- the gaps in a bar can be seen
  blank : ∀ x y, s.font 32 x y = 0
  apart : ∀ i j : Option Cell, (∀ c, i = some c → Good c) → (∀ c, j = some c → Good c) → (∀ x < s.w, ∀ y < s.h, ink s i x y = ink s j x y) → i = j
/-- Every pixel of the screen is the same. -/
def Same (s : Screen) (a b : List Line) : Prop := ∀ x < (s.cols + 2) * s.w, ∀ y < s.rows * s.h, picture s a x y = picture s b x y
def flat (s : Screen) (a : List Line) : List Row := a.flatMap (Line.rows s)
/-- the rows of the screen from the top, `none` for an empty one -/
def visible (s : Screen) (a : List Line) : List (Option Row) := (List.replicate s.rows none ++ (flat s a).map some).drop (flat s a).length

/-! ## The cells of a line -/
theorem hex_good (n : Nat) (h : n < 16) : Good ⟨hex n, true⟩ := by
  have : ∀ k : Fin 16, Good ⟨hex k.1, true⟩ := by unfold Good; decide
  exact this ⟨n, h⟩
def group (p : Nat) (b : UInt8) (more : Bool) : List Cell := if 32 < b ∧ b < 127 ∨ b = 32 ∧ more = true then [⟨b, false⟩] else (marks p b).map (⟨·, true⟩)
theorem draw_cons (p : Nat) (b : UInt8) (t : Text) : draw p (b :: t) = group p b (t.any (· ≠ 32)) ++ draw (p + (group p b (t.any (· ≠ 32))).length) t := by rw [draw]; rfl
theorem marks_good (p : Nat) (b : UInt8) : ∀ c ∈ marks p b, Good ⟨c, true⟩ := by
  intro c hc; unfold marks at hc
  split at hc
  · simp only [List.mem_append, List.mem_replicate] at hc
    rcases hc with ⟨_, rfl⟩ | hc
    · unfold Good; decide
    · rw [show txt ">" = [62] by decide] at hc; simp at hc; subst hc; unfold Good; decide
  · split at hc
    · rw [show txt "." = [46] by decide] at hc; simp at hc; subst hc; unfold Good; decide
    · split at hc
      · rw [show txt "\\r" = [92, 114] by decide] at hc; simp at hc; rcases hc with rfl | rfl <;> (unfold Good; decide)
      · rw [show txt "\\x" = [92, 120] by decide] at hc; simp at hc
        have := b.toNat_lt
        rcases hc with rfl | rfl | rfl | rfl
        · unfold Good; decide
        · unfold Good; decide
        · exact hex_good _ (by omega)
        · exact hex_good _ (by omega)
theorem marks_ne (p : Nat) (b : UInt8) : marks p b ≠ [] := by
  unfold marks; split
  · rw [show txt ">" = [62] by decide]; simp
  · split
    · decide
    · split
      · decide
      · rw [show txt "\\x" = [92, 120] by decide]; simp
/-- cells that a line can have: visible letters and spaces, and no space at the end -/
def Fits (c : List Cell) : Prop := (∀ a ∈ c, a = space ∨ Good a) ∧ c.getLast? ≠ some space
theorem last_append (a b : List Cell) (h : b ≠ []) : (a ++ b).getLast? = b.getLast? := by
  rw [List.getLast?_append]; cases hb : b.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hb) h
  | some c => rfl
theorem group_ok (p : Nat) (b : UInt8) (m : Bool) : (∀ a ∈ group p b m, a = space ∨ Good a) ∧ group p b m ≠ [] ∧ (m = false → (group p b m).getLast? ≠ some space) := by
  unfold group; split
  · rename_i h; refine ⟨fun a ha => ?_, by simp, fun hm => ?_⟩
    · simp at ha; subst ha; rcases h with h | h
      · exact .inr h
      · exact .inl (by rw [h.1]; rfl)
    · subst hm; simp at h; simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]; intro q
      have q := congrArg Cell.letter q; simp only [space] at q; subst q; exact absurd h.1 (by decide)
  · refine ⟨fun a ha => ?_, by simpa using marks_ne p b, fun _ q => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact .inr (marks_good p b c hc)
    · have := List.mem_of_getLast? q; obtain ⟨c, _, hc⟩ := List.mem_map.1 this; exact absurd (congrArg Cell.dim hc) (by simp [space])
theorem draw_ne (p : Nat) (b : UInt8) (t : Text) : draw p (b :: t) ≠ [] := by rw [draw_cons]; simp [(group_ok p b _).2.1]
theorem draw_fits (t : Text) : ∀ p, Fits (draw p t) := by
  induction t with
  | nil => intro p; exact ⟨by simp [draw], by simp [draw]⟩
  | cons b t ih =>
    intro p; rw [draw_cons]; obtain ⟨g1, g2, g3⟩ := group_ok p b (t.any (· ≠ 32))
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact g1 a ha
      · exact (ih _).1 a ha
    · cases t with
      | nil => simpa [draw] using g3 (by simp)
      | cons c t => rw [last_append _ _ (draw_ne _ c t)]; exact (ih _).2
theorem fits_tail (c : List Cell) (a : UInt8) (h : Fits c) (ha : Good ⟨a, true⟩) : Fits (c ++ [⟨a, true⟩]) :=
  ⟨fun b hb => by rcases List.mem_append.1 hb with hb | hb; exact h.1 b hb; simp at hb; subst hb; exact .inr ha, by simp [space]⟩
/-- the cells in front of the cursor -/
def front (t : Text) : List Cell := (draw 0 (t ++ txt "_")).dropLast
theorem draw_under (t : Text) : ∀ p, (draw p (t ++ [95])).getLast? = some ⟨95, false⟩ := by
  induction t with
  | nil => intro p; simp [draw]
  | cons b t ih => intro p; rw [List.cons_append, draw_cons, last_append _ _ (fun q => by have := ih (p + (group p b ((t ++ [95]).any (· ≠ 32))).length); rw [q] at this; simp at this)]; exact ih _
theorem front_eq (t : Text) : draw 0 (t ++ [95]) = front t ++ [⟨95, false⟩] := by
  have h := draw_under t 0
  obtain ⟨u, q⟩ := List.getLast?_eq_some_iff.1 h
  rw [front, show txt "_" = [95] by decide, q, List.dropLast_concat]
theorem draw_last (t : Text) : ∀ p, (draw p t).getLast? ≠ some ⟨95, true⟩ := by
  have hx : ∀ k : Fin 16, hex k.1 ≠ 95 := by decide
  have one : ∀ p b m, (group p b m).getLast? ≠ some ⟨95, true⟩ := by
    intro p b m; unfold group; split
    · simp
    · unfold marks; split
      · simp [show txt ">" = [62] by decide]
      · split
        · decide
        · split
          · decide
          · have := hx ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩; simpa using this
  induction t with
  | nil => intro p; simp [draw]
  | cons b t ih =>
    intro p; rw [draw_cons]; cases t with
    | nil => simpa [draw] using one p b _
    | cons c t => rw [last_append _ _ (draw_ne _ c t)]; exact ih _
theorem cells_fit (l : Line) : Fits l.cells := by
  match l with
  | .typing t =>
    refine ⟨fun a ha => ?_, by simp [Line.cells, space]⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact (draw_fits _ 0).1 a (List.dropLast_subset _ ha)
    · simp at ha; subst ha; exact .inr (by unfold Good; decide)
  | .typed t => exact draw_fits t 0
  | .message t => exact draw_fits t 0
  | .output t true => exact draw_fits t 0
  | .output t false => exact fits_tail _ _ (draw_fits t 0) (by unfold Good; decide)
  | .more l b => exact draw_fits _ 0
  | .before l b => exact draw_fits _ 0

/-! ## Rows -/
structure Row.Ok (n : Nat) (r : Row) : Prop where
  cells : ∀ a ∈ r.cells, a = space ∨ Good a
  short : r.cells.length ≤ n
  full : r.broken = true → r.cells.length = n
  last : r.broken = false → r.cells.getLast? ≠ some space
theorem fold_ok (n : Nat) (hn : 0 < n) (bar : Bar) (c : List Cell) : Fits c → ∀ r ∈ fold n bar c, r.Ok n := by
  fun_induction fold n bar c with
  | case1 c h ih =>
    intro hc r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨fun a ha => hc.1 a (List.mem_of_mem_take ha), by simp; omega, fun _ => by simp; omega, by simp⟩
    · refine ih ⟨fun a ha => hc.1 a (List.mem_of_mem_drop ha), ?_⟩ r hr
      rw [List.getLast?_drop, if_neg (by omega)]; exact hc.2
  | case2 c h => intro hc r hr; simp at hr; subst hr; exact ⟨hc.1, by simp; omega, by simp, fun _ => hc.2⟩
theorem flat_ok (s : Screen) (hn : 0 < s.cols) (a : List Line) : ∀ r ∈ flat s a, r.Ok s.cols := by
  intro r hr; obtain ⟨l, _, hr⟩ := List.mem_flatMap.1 hr; exact fold_ok _ hn _ _ (cells_fit l) r hr
/-- the rows of a line: broken ones, and one that is not -/
theorem fold_shape (n : Nat) (bar : Bar) (c : List Cell) : ∃ l r, fold n bar c = l ++ [r] ∧ (∀ a ∈ l, a.broken = true) ∧ r.broken = false := by
  fun_induction fold n bar c with
  | case1 c h ih => obtain ⟨l, r, h1, h2, h3⟩ := ih; exact ⟨_ :: l, r, by rw [h1]; rfl, by simpa using h2, h3⟩
  | case2 c h => exact ⟨[], _, rfl, by simp, rfl⟩
theorem fold_bar (n : Nat) (bar : Bar) (c : List Cell) : ∃ r t, fold n bar c = r :: t ∧ r.bar = bar := by
  rw [fold]; split <;> exact ⟨_, _, rfl, rfl⟩
theorem fold_inj (n : Nat) (bar : Bar) (c : List Cell) : ∀ (bar' : Bar) (c' : List Cell) (r r' : List Row), fold n bar c ++ r = fold n bar' c' ++ r' → bar = bar' ∧ c = c' ∧ r = r' := by
  fun_induction fold n bar c with
  | case1 c h ih =>
    intro bar' c' r r' q; rw [fold.eq_def n bar' c'] at q; split at q
    · simp only [List.cons_append, List.cons.injEq, Row.mk.injEq, and_true] at q
      obtain ⟨⟨q1, q2⟩, q3⟩ := q; obtain ⟨_, q4, q5⟩ := ih _ _ _ _ q3
      exact ⟨q1, by rw [← List.take_append_drop n c, q2, q4, List.take_append_drop], q5⟩
    · simp at q
  | case2 c h =>
    intro bar' c' r r' q; rw [fold.eq_def n bar' c'] at q; split at q
    · simp at q
    · simpa [and_assoc] using q

/-! ## From cells back to bytes -/
/-- the byte whose cells come first -/
def first : List Cell → Option UInt8
  | ⟨a, false⟩ :: _ => some a
  | ⟨a, true⟩ :: t =>
    if a = 46 then some 32 else if a = 45 ∨ a = 62 then some 9 else if a = 92 then (match t with
      | ⟨c, _⟩ :: u => if c = 114 then some 13 else (match u with
        | ⟨d, _⟩ :: ⟨e, _⟩ :: _ => (List.range 256).findSome? fun k => if hex (k / 16) = d ∧ hex (k % 16) = e then some k.toUInt8 else none
        | _ => none)
      | _ => none) else none
  | [] => none
theorem hex_back : ∀ k : Fin 256, ((List.range 256).findSome? fun j => if hex (j / 16) = hex (k.1 / 16) ∧ hex (j % 16) = hex (k.1 % 16) then some j.toUInt8 else none) = some k.1.toUInt8 := by decide +kernel
theorem first_group (p : Nat) (b : UInt8) (m : Bool) (u : List Cell) : first (group p b m ++ u) = some b := by
  unfold group; split
  · rfl
  · unfold marks; split
    · rename_i h; subst h
      rw [show txt ">" = [62] by decide]
      cases 7 - p % 8 with
      | zero => rfl
      | succ k => rw [List.replicate_succ]; rfl
    · split
      · rename_i h; subst h; rfl
      · split
        · rename_i h; subst h; rfl
        · rw [show txt "\\x" = [92, 120] by decide]
          have := hex_back ⟨b.toNat, b.toNat_lt⟩
          simp only [List.cons_append, List.nil_append, List.map_cons, first]
          simpa using this
theorem group_len (p : Nat) (b : UInt8) (m m' : Bool) : (group p b m).length = (group p b m').length := by
  unfold group; by_cases h : 32 < b ∧ b < 127
  · simp [h]
  · by_cases h' : b = 32
    · subst h'; cases m <;> cases m' <;> simp [marks] <;> decide
    · simp [h, h']
/-- what stands behind the bytes of a line: nothing, the cursor, or the mark for a missing newline -/
def Tail (r : List Cell) : Prop := r = [] ∨ r = [⟨95, true⟩] ∨ r = [⟨37, true⟩]
theorem first_tail (r : List Cell) (h : Tail r) : first r = none := by rcases h with rfl | rfl | rfl <;> decide
theorem draw_inj (t : Text) : ∀ (p : Nat) (t' : Text) (r r' : List Cell), Tail r → Tail r' → draw p t ++ r = draw p t' ++ r' → t = t' ∧ r = r' := by
  induction t with
  | nil =>
    intro p t' r r' hr hr' h; cases t' with
    | nil => exact ⟨rfl, by simpa [draw] using h⟩
    | cons b t' => have := congrArg first h; rw [draw_cons, List.append_assoc, first_group] at this; simp [draw, first_tail r hr] at this
  | cons b t ih =>
    intro p t' r r' hr hr' h; cases t' with
    | nil => have := congrArg first h; rw [draw_cons, List.append_assoc, first_group] at this; simp [draw, first_tail r' hr'] at this
    | cons b' t' =>
      have q := congrArg first h; rw [draw_cons, draw_cons, List.append_assoc, List.append_assoc, first_group, first_group] at q
      have q : b = b' := by simpa using q
      subst q
      rw [draw_cons, draw_cons, List.append_assoc, List.append_assoc] at h
      have hl := group_len p b (t.any (· ≠ 32)) (t'.any (· ≠ 32))
      obtain ⟨_, h2⟩ := List.append_inj h hl
      rw [hl] at h2; obtain ⟨h3, h4⟩ := ih _ _ _ _ hr hr' h2
      exact ⟨by rw [h3], h4⟩
theorem digits_small (n : Nat) : ∀ b ∈ digits n, 48 ≤ b ∧ b < 58 := by
  fun_induction digits n with
  | case1 n h =>
    have : ∀ k : Fin 10, 48 ≤ (48 + k.1).toUInt8 ∧ (48 + k.1).toUInt8 < 58 := by decide
    intro b hb; rw [List.mem_singleton] at hb; subst hb; exact this ⟨n, h⟩
  | case2 n h ih =>
    have : ∀ k : Fin 10, 48 ≤ (48 + k.1).toUInt8 ∧ (48 + k.1).toUInt8 < 58 := by decide
    intro b hb; rcases List.mem_append.1 hb with hb | hb
    · exact ih b hb
    · rw [List.mem_singleton] at hb; subst hb; exact this ⟨n % 10, Nat.mod_lt _ (by decide)⟩
def undigits (l : List UInt8) : Nat := l.foldl (fun a b => a * 10 + (b.toNat - 48)) 0
theorem undigits_digits (n : Nat) : undigits (digits n) = n := by
  have h : ∀ k : Fin 10, (48 + k.1).toUInt8.toNat - 48 = k.1 := by decide
  fun_induction digits n with
  | case1 n hn => simpa [undigits] using h ⟨n, hn⟩
  | case2 n hn ih =>
    have := h ⟨n % 10, Nat.mod_lt _ (by decide)⟩
    simp only [undigits, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih this ⊢; rw [ih, this]; omega
theorem word_split (a a' r r' : List UInt8) (ha : ∀ b ∈ a, 48 ≤ b ∧ b < 58) (ha' : ∀ b ∈ a', 48 ≤ b ∧ b < 58) (h : a ++ 32 :: r = a' ++ 32 :: r') : a = a' ∧ r = r' := by
  induction a generalizing a' with
  | nil => cases a' with
    | nil => simpa using h
    | cons b a' => simp at h; have := (ha' b (by simp)).1; rw [← h.1] at this; exact absurd this (by decide)
  | cons c a ih => cases a' with
    | nil => simp at h; have := (ha c (by simp)).1; rw [h.1] at this; exact absurd this (by decide)
    | cons b a' =>
      simp at h; obtain ⟨h1, h2⟩ := ih a' (fun b hb => ha b (by simp [hb])) (fun b hb => ha' b (by simp [hb])) h.2
      exact ⟨by rw [h.1, h1], h2⟩
theorem more_inj (A Z A' Z' : Text) (l b l' b' : Nat) (h : digits l ++ (32 :: A) ++ digits b ++ (32 :: Z) = digits l' ++ (32 :: A') ++ digits b' ++ (32 :: Z')) (e : A.length = A'.length ∨ A.head? ≠ A'.head?) (hA : A ≠ [] ∧ A' ≠ []) : A = A' ∧ l = l' ∧ b = b' := by
  simp only [List.append_assoc, List.cons_append] at h
  obtain ⟨h1, h2⟩ := word_split _ _ _ _ (digits_small l) (digits_small l') h
  have e : A.length = A'.length := e.resolve_right fun q => q (by
    cases A with
    | nil => exact absurd rfl hA.1
    | cons a A => cases A' with
      | nil => exact absurd rfl hA.2
      | cons a' A' => simp only [List.cons_append, List.cons.injEq] at h2; rw [List.head?_cons, List.head?_cons, h2.1])
  obtain ⟨h0, h2⟩ := List.append_inj h2 e
  obtain ⟨h3, _⟩ := word_split _ _ _ _ (digits_small b) (digits_small b') h2
  exact ⟨h0, by rw [← undigits_digits l, h1, undigits_digits], by rw [← undigits_digits b, h3, undigits_digits]⟩
theorem line_inj (l l' : Line) (h1 : l.bar = l'.bar) (h2 : l.cells = l'.cells) : l = l' := by
  have e1 : ('_'.toUInt8 : UInt8) = 95 := by decide
  have e2 : ('%'.toUInt8 : UInt8) = 37 := by decide
  have key : ∀ (t t' : Text) (r r' : List Cell), Tail r → Tail r' → draw 0 t ++ r = draw 0 t' ++ r' → t = t' ∧ r = r' := fun t => draw_inj t 0
  have n : Tail [] := .inl rfl
  have key0 : ∀ t t' : Text, draw 0 t = draw 0 t' → t = t' := fun t t' q => (key t t' [] [] n n (by simpa using q)).1
  have m : Tail [⟨37, true⟩] := .inr (.inr rfl)
  cases l <;> cases l' <;> simp only [Line.bar, reduceCtorEq] at h1
  · simp only [Line.cells, e1] at h2; have q := List.append_cancel_right h2
    rename_i t t'; have q : front t = front t' := q
    have := key0 (t ++ [95]) (t' ++ [95]) (by rw [front_eq t, front_eq t', q]); rw [List.append_cancel_right this]
  · simp only [Line.cells, e1] at h2; exact absurd (by rw [← h2]; simp) (draw_last _ 0)
  · simp only [Line.cells, e1] at h2; exact absurd (by rw [h2]; simp) (draw_last _ 0)
  · simp only [Line.cells] at h2; rw [key0 _ _ h2]
  · rename_i t e t' e'; cases e <;> cases e' <;> simp only [Line.cells, e2] at h2
    · rw [(key _ _ _ _ m m h2).1]
    · have := (key _ _ _ [] m n (by simpa using h2)).2; simp at this
    · have := (key _ _ [] _ n m (by simpa using h2)).2; simp at this
    · rw [key0 _ _ h2]
  · simp only [Line.cells] at h2; rw [key0 _ _ h2]
  all_goals
    simp only [Line.cells, show txt " more lines, " = 32 :: txt "more lines, " by decide, show txt " bytes: Ctrl-F" = 32 :: txt "bytes: Ctrl-F" by decide, show txt " lines before, " = 32 :: txt "lines before, " by decide, show txt " bytes: Ctrl-B" = 32 :: txt "bytes: Ctrl-B" by decide] at h2
    have := more_inj _ _ _ _ _ _ _ _ (key0 _ _ h2) (by decide) (by decide)
  · rw [this.2.1, this.2.2]
  · exact absurd this.1 (by decide)
  · exact absurd this.1 (by decide)
  · rw [this.2.1, this.2.2]
theorem rows_ne (s : Screen) (l : Line) : l.rows s ≠ [] := by obtain ⟨r, t, h, _⟩ := fold_bar s.cols l.bar l.cells; rw [Line.rows, h]; simp
/-- the same rows are the same lines -/
theorem flat_inj (s : Screen) (a : List Line) : ∀ b, flat s a = flat s b → a = b := by
  induction a with
  | nil => intro b h; cases b with
    | nil => rfl
    | cons l b => simp [flat, rows_ne] at h
  | cons l a ih => intro b h; cases b with
    | nil => simp [flat, rows_ne] at h
    | cons l' b =>
      simp only [flat, List.flatMap_cons] at h
      obtain ⟨h1, h2, h3⟩ := fold_inj _ _ _ _ _ _ _ h
      rw [line_inj l l' h1 h2, ih b h3]
/-- rows behind one that is not broken begin with a line -/
theorem flat_cut (s : Screen) (b : List Line) : ∀ (p q : List Row), flat s b = p ++ q → (∀ r, p.getLast? = some r → r.broken = false) → ∃ b1 b2, b = b1 ++ b2 ∧ flat s b1 = p ∧ flat s b2 = q := by
  induction b with
  | nil => intro p q h _; simp [flat] at h; exact ⟨[], [], rfl, by simp [flat, h], by simp [flat, h]⟩
  | cons l b ih =>
    intro p q h hp
    by_cases p0 : p = []
    · subst p0; exact ⟨[], l :: b, rfl, rfl, by simpa using h⟩
    · obtain ⟨u, r, h1, h2, h3⟩ := fold_shape s.cols l.bar l.cells
      have h : (u ++ [r]) ++ flat s b = p ++ q := by rw [← h1]; simpa [flat, Line.rows] using h
      have hl : u.length + 1 ≤ p.length := by
        by_cases c : p.length ≤ u.length
        · exfalso
          have : p = u.take p.length := by have := congrArg (List.take p.length) h; simpa [List.take_append_of_le_length, c, List.append_assoc] using this.symm
          obtain ⟨x, hx⟩ : ∃ x, p.getLast? = some x := by cases hx : p.getLast? with
            | none => exact absurd (List.getLast?_eq_none_iff.1 hx) p0
            | some x => exact ⟨x, rfl⟩
          have h5 := h2 x (List.mem_of_mem_take (this ▸ List.mem_of_getLast? hx)); rw [hp x hx] at h5; simp at h5
        · omega
      have e : p = (u ++ [r]) ++ p.drop (u.length + 1) := by
        have := congrArg (List.take (u.length + 1)) h
        rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length hl, List.take_of_length_le (by simp)] at this
        rw [this, List.take_append_drop]
      rw [e, List.append_assoc (u ++ [r])] at h
      obtain ⟨b1, b2, k1, k2, k3⟩ := ih _ _ (List.append_cancel_left h) (fun x hx => by
        refine hp x ?_; rw [e]
        rw [List.getLast?_append, hx]; rfl)
      refine ⟨l :: b1, b2, by rw [k1]; rfl, ?_, k3⟩
      rw [e, ← h1, ← k2]; simp [flat, Line.rows]

/-! ## From pixels to rows -/
theorem some_inj {l l' : List Row} (h : l.map some = l'.map some) : l = l' := by
  have := congrArg (List.map fun o => o.getD ⟨.typed, [], false⟩) h; simpa [Function.comp_def] using this
/-- pixel (x, y) of an entry of `visible`, y inside the row -/
def entry (s : Screen) (e : Option Row) (x y : Nat) : Colour := match e with
  | some r =>
    if x / s.w = 0 then r.bar.pixel x y
    else if x / s.w = s.cols + 1 ∧ r.broken then ink s (some ⟨43, true⟩) (x % s.w) y
    else ink s r.cells[x / s.w - 1]? (x % s.w) y
  | none => back
theorem visible_length (s : Screen) (a : List Line) : (visible s a).length = s.rows := by simp [visible]
theorem picture_entry (s : Screen) (a : List Line) (x y : Nat) (k : Nat) (hy : y < s.h) (hk : k < s.rows) : picture s a x (k * s.h + y) = entry s ((visible s a)[k]'(by rw [visible_length]; exact hk)) x y := by
  have e1 : (k * s.h + y) / s.h = k := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy]; rfl
  have e2 : (k * s.h + y) % s.h = y := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  have e3 : (List.replicate s.rows none ++ (flat s a).map some)[(flat s a).length + k]? = some ((visible s a)[k]'(by rw [visible_length]; exact hk)) := by
    rw [← List.getElem?_drop, ← visible, List.getElem?_eq_getElem]
  unfold picture; simp only [flat] at e3; simp only [e1, e2, e3]
  cases (visible s a)[k]'(by rw [visible_length]; exact hk) with
  | none => rfl
  | some r =>
    simp only [entry]
    rw [show ('+'.toUInt8 : UInt8) = 43 by decide]
    split
    · rfl
    · split
      · rfl
      · cases r.cells[x / s.w - 1]? <;> rfl
def seen (c : Option Cell) : Option Cell := if c = some space then none else c
theorem ink_seen (s : Screen) (h : Apart s) (c : Option Cell) (x y : Nat) : ink s (seen c) x y = ink s c x y := by
  unfold seen; split
  · rename_i q; subst q; simp only [ink, space, h.blank]; decide
  · rfl
theorem lists_eq (l l' : List Cell) (h : ∀ i : Nat, seen l[i]? = seen l'[i]?) (h1 : l.getLast? ≠ some space) (h2 : l'.getLast? ≠ some space) : l = l' := by
  have key : ∀ l l' : List Cell, (∀ i : Nat, seen l[i]? = seen l'[i]?) → l'.getLast? ≠ some space → ¬ l.length < l'.length := by
    intro l l' h h2 hl
    have := h (l'.length - 1)
    rw [List.getElem?_eq_none (by omega), ← List.getLast?_eq_getElem?] at this
    simp only [seen, reduceCtorEq, if_false, if_neg h2] at this
    have := List.getLast?_eq_none_iff.1 this.symm; subst this; simp at hl
  have e : l.length = l'.length := by have := key l l' h h2; have := key l' l (fun i => (h i).symm) h1; omega
  refine List.ext_getElem e fun i i1 i2 => ?_
  have := h i; rw [List.getElem?_eq_getElem i1, List.getElem?_eq_getElem i2] at this
  simp only [seen] at this; split at this <;> split at this <;> simp_all
def EntryOk (n : Nat) (e : Option Row) : Prop := ∀ r, e = some r → r.Ok n
theorem entry_inj (s : Screen) (h : Apart s) (hn : 0 < s.cols) (e e' : Option Row) (h1 : EntryOk s.cols e) (h2 : EntryOk s.cols e') (hp : ∀ x < (s.cols + 2) * s.w, ∀ y < s.h, entry s e x y = entry s e' x y) : e = e' := by
  have hh := h.h
  have b := hp 0 (Nat.mul_pos (by omega) h.w) 0 (by omega)
  have b2 := hp 0 (Nat.mul_pos (by omega) h.w) 2 h.h
  -- the cell in column k + 1
  have cell : ∀ r r' : Row, r.Ok s.cols → r'.Ok s.cols → e = some r → e' = some r' → ∀ k ≤ s.cols, seen (if k = s.cols ∧ r.broken then some ⟨43, true⟩ else r.cells[k]?) = seen (if k = s.cols ∧ r'.broken then some ⟨43, true⟩ else r'.cells[k]?) := by
    intro r r' o o' q q' k hk
    have good : ∀ (r : Row), r.Ok s.cols → ∀ c, seen (if k = s.cols ∧ r.broken then some ⟨43, true⟩ else r.cells[k]?) = some c → Good c := by
      intro r o c hc; split at hc
      · simp [seen, space] at hc; subst hc; unfold Good; decide
      · simp only [seen] at hc; split at hc
        · simp at hc
        · rename_i q; rcases o.cells c (List.mem_of_getElem? hc) with q' | q'
          · subst q'; exact absurd hc q
          · exact q'
    refine h.apart _ _ (good r o) (good r' o') fun x hx y hy => ?_
    have d1 : ((k + 1) * s.w + x) / s.w = k + 1 := by rw [Nat.mul_comm, Nat.mul_add_div h.w, Nat.div_eq_of_lt hx]
    have d2 : ((k + 1) * s.w + x) % s.w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have := hp ((k + 1) * s.w + x) (by have : (k + 2) * s.w ≤ (s.cols + 2) * s.w := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul] at this ⊢; omega) y hy
    rw [q, q'] at this
    simp only [entry, d1, d2, Nat.add_one_ne_zero, if_false, Nat.add_right_cancel_iff, Nat.add_sub_cancel] at this
    rw [ink_seen s h, ink_seen s h]
    split <;> split <;> simp_all
  cases e with
  | none => cases e' with
    | none => rfl
    | some r' => exfalso; simp only [entry, Nat.zero_div, if_true] at b; revert b; cases r'.bar <;> decide
  | some r => cases e' with
    | none => exfalso; simp only [entry, Nat.zero_div, if_true] at b; revert b; cases r.bar <;> decide
    | some r' =>
      have o := h1 r rfl; have o' := h2 r' rfl
      have cell := cell r r' o o' rfl rfl
      have hbar : r.bar = r'.bar := by simp only [entry, Nat.zero_div, if_true] at b b2; revert b b2; cases r.bar <;> cases r'.bar <;> decide
      have hbr : r.broken = r'.broken := by
        have := cell s.cols (Nat.le_refl _)
        rw [List.getElem?_eq_none o.short, List.getElem?_eq_none o'.short] at this
        cases h : r.broken <;> cases h' : r'.broken <;> simp [h, h', seen, space] at this ⊢
      have hc : ∀ i : Nat, seen r.cells[i]? = seen r'.cells[i]? := by
        intro i; by_cases hi : i < s.cols
        · have := cell i (by omega); simpa [show i ≠ s.cols by omega] using this
        · rw [List.getElem?_eq_none (by have := o.short; omega), List.getElem?_eq_none (by have := o'.short; omega)]
      have hcells : r.cells = r'.cells := by
        cases hb : r.broken
        · exact lists_eq _ _ hc (o.last hb) (o'.last (hbr ▸ hb))
        · have l1 := o.full hb; have l2 := o'.full (hbr ▸ hb)
          refine List.ext_getElem (by omega) fun i i1 i2 => ?_
          have := hc i; rw [List.getElem?_eq_getElem i1, List.getElem?_eq_getElem i2] at this
          simp only [seen] at this; split at this <;> split at this <;> simp_all
      cases r; cases r'; simp_all
theorem visible_ok (s : Screen) (hn : 0 < s.cols) (a : List Line) : ∀ e ∈ visible s a, EntryOk s.cols e := by
  intro e he r hr; subst hr
  rcases List.mem_append.1 (List.mem_of_mem_drop he) with h | h
  · simp at h
  · obtain ⟨q, h1, h2⟩ := List.mem_map.1 h; cases h2; exact flat_ok s hn a r h1
/-- **Theorem 4, for rows.** Equal pictures show equal rows: the same bars, the same letters, plain or dim, the same marks. -/
theorem picture_rows (s : Screen) (h : Apart s) (hn : 0 < s.cols) (a b : List Line) (hp : Same s a b) : visible s a = visible s b := by
  refine List.ext_getElem (by rw [visible_length, visible_length]) fun k k1 k2 => ?_
  have hk : k < s.rows := by rwa [visible_length] at k1
  refine entry_inj s h hn _ _ (visible_ok s hn a _ (List.getElem_mem _)) (visible_ok s hn b _ (List.getElem_mem _)) fun x hx y hy => ?_
  rw [← picture_entry s a x y k hy hk, ← picture_entry s b x y k hy hk]
  exact hp x hx _ (by have : (k + 1) * s.h ≤ s.rows * s.h := Nat.mul_le_mul_right _ (by omega); rw [Nat.add_mul] at this; omega)
/-- **Theorem 4, for lines.** If the lines `a2` at the end of a session are whole on the screen, with at least one row above them, then every session with the same picture ends with exactly these lines, byte for byte. -/
theorem picture_lines (s : Screen) (h : Apart s) (hn : 0 < s.cols) (a1 a2 b : List Line) (hf : (flat s a2).length < s.rows) (hp : Same s (a1 ++ a2) b) : ∃ b1, b = b1 ++ a2 := by
  have q := picture_rows s h hn _ _ hp
  have fa : flat s (a1 ++ a2) = flat s a1 ++ flat s a2 := by simp [flat]
  -- the last n + 1 rows of the screen
  have last : ∀ (c : List Line), (visible s c).drop (s.rows - ((flat s a2).length + 1)) = (List.replicate s.rows none ++ (flat s c).map some).drop ((flat s c).length + (s.rows - ((flat s a2).length + 1))) := fun c => by rw [visible, List.drop_drop]
  have q := (last (a1 ++ a2)).symm.trans ((congrArg _ q).trans (last b))
  generalize hN : (flat s a2).length = N at *
  by_cases hb : (flat s b).length ≤ N
  · -- b has not more rows than a2: the row above is empty in both
    have hb' : ((List.replicate s.rows none ++ (flat s b).map some).drop ((flat s b).length + (s.rows - (N + 1)))) = List.replicate (N + 1 - (flat s b).length) none ++ (flat s b).map some := by
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]; congr 2; omega
    rw [hb'] at q
    cases ha : flat s a1 with
    | nil =>
      rw [fa, ha, List.nil_append, hN, List.drop_append_of_le_length (by simp; omega), List.drop_replicate, show s.rows - (N + (s.rows - (N + 1))) = 1 by omega] at q
      have hl := congrArg List.length q; simp at hl
      have hbl : (flat s b).length = N := by
        by_cases hc : (flat s b).length = N
        · exact hc
        · exfalso
          have hm : (flat s b).length < N := by omega
          have := congrArg (fun l => l[1]?) q
          rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)] at this
          simp at this
          rw [List.getElem?_replicate, if_pos (by omega)] at this
          cases hz : (flat s a2)[0]? with
          | none => have := List.getElem?_eq_none_iff.1 hz; omega
          | some z => simp [hz] at this
      rw [hbl, show N + 1 - N = 1 by omega] at q
      have : flat s a2 = flat s b := by
        have := List.append_cancel_left q; exact some_inj this
      exact ⟨[], by rw [flat_inj s _ _ this]; rfl⟩
    | cons r t =>
      exfalso
      have hlen : (flat s (a1 ++ a2)).length = (t.length + 1) + N := by rw [fa, ha]; simp [hN]; omega
      have := congrArg (fun l => l[0]?) q
      rw [List.getElem?_drop, hlen, List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)] at this
      rw [List.getElem?_replicate, if_pos (by omega)] at this
      simp only [List.getElem?_map, Option.map_eq_some_iff] at this
      obtain ⟨_, _, h⟩ := this; simp at h
  · have hb : N < (flat s b).length := by omega
    have drop : ∀ (l : List Row), N < l.length → (List.replicate s.rows none ++ l.map some).drop (l.length + (s.rows - (N + 1))) = (l.drop (l.length - (N + 1))).map some := by
      intro l hl; rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append, List.map_drop]; congr 1; simp; omega
    rw [drop _ hb] at q
    have hla : N < (flat s (a1 ++ a2)).length := by
      by_cases hc : N < (flat s (a1 ++ a2)).length
      · exact hc
      · exfalso
        have hle : (flat s (a1 ++ a2)).length = N := by rw [fa] at hc ⊢; simp at hc ⊢; omega
        have := congrArg (fun l => l[0]?) q
        rw [List.getElem?_drop, hle, List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos (by omega)] at this
        simp only [List.getElem?_map] at this
        have := (Option.map_eq_some_iff.1 this.symm); obtain ⟨_, _, h⟩ := this; simp at h
    rw [drop _ hla] at q
    have q : (flat s (a1 ++ a2)).drop ((flat s (a1 ++ a2)).length - (N + 1)) = (flat s b).drop ((flat s b).length - (N + 1)) := some_inj q
    rw [fa] at q hla
    have ha1 : flat s a1 ≠ [] := fun z => by rw [z] at hla; simp [hN] at hla
    obtain ⟨u, r, hu⟩ : ∃ u r, flat s a1 = u ++ [r] := ⟨_, _, (List.dropLast_concat_getLast ha1).symm⟩
    have hr : r.broken = false := by
      have a1n : a1 ≠ [] := fun z => ha1 (by rw [z]; rfl)
      obtain ⟨w, l, hw⟩ : ∃ w l, a1 = w ++ [l] := ⟨_, _, (List.dropLast_concat_getLast a1n).symm⟩
      obtain ⟨p, r', g1, _, g3⟩ := fold_shape s.cols l.bar l.cells
      have : flat s a1 = (flat s w ++ p) ++ [r'] := by rw [hw]; simp [flat, Line.rows, g1]
      rw [hu] at this; have := (List.append_inj' this rfl).2; simp at this; rw [this]; exact g3
    have e1 : (flat s a1 ++ flat s a2).drop ((flat s a1 ++ flat s a2).length - (N + 1)) = r :: flat s a2 := by
      rw [hu, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by simp; omega)]
      rw [show (u ++ ([r] ++ flat s a2)).length - (N + 1) - u.length = 0 by simp; omega]; rfl
    rw [e1] at q
    have hb2 : flat s b = ((flat s b).take ((flat s b).length - (N + 1)) ++ [r]) ++ flat s a2 := by
      rw [List.append_assoc, List.singleton_append, q, List.take_append_drop]
    obtain ⟨b1, b2, k1, _, k3⟩ := flat_cut s b _ _ hb2 (fun x hx => by rw [List.getLast?_append] at hx; simp at hx; subst hx; exact hr)
    exact ⟨b1, by rw [k1, flat_inj s b2 a2 k3]⟩
