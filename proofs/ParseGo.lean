-- SPDX-License-Identifier: GPL-2.0-only
import ParseTake
/-! # nano/parse.lean, fourth part: the commands, as the specification reads them -/
namespace Parse
open Shell (Piece Word Tok Res Mode Simple Cmd)
/-! ## One word that is wanted, one name, words in a row -/
theorem isWord_cons {s ts} (h : Shell.isWord s ts = true) : ∃ w r, ts = .word w :: r := by
  cases ts with
  | nil => cases h
  | cons a ts => cases a <;> first | exact ⟨_, _, rfl⟩ | cases h
def Wanted (t : List UInt8) (e : UInt64) : Res (List Tok) → Prop
  | .ok r => Rest t e (toks r) ∧ ∀ a ∈ r, GoodT a
  | .more => e = 8589934592
  | .no why => Why e why
theorem want_eq {t p ts c s m} (h : Rest t p (toks ts)) (g : ∀ a ∈ ts, GoodT a) (k : Pack c s) (hm : Why m (txt s ++ txt " is wanted")) :
    Wanted t (want t p c m) (Shell.want s ts) := by
  rw [Shell.want, want]
  by_cases q : ts = []
  · subst q; rw [if_pos rfl, if_pos (h.end'.2 rfl)]; exact rfl
  · rw [if_neg q, if_neg fun z => q (toks_nil.1 (h.end'.1 z)), is_eq h g k]
    by_cases q1 : Shell.isWord s ts = true
    · rw [if_pos q1, if_pos q1]; obtain ⟨w, r, rfl⟩ := isWord_cons q1
      have := past_word h (g (.word w) (by simp))
      exact ⟨this.1, fun a ha => g a (by simp at ha; simp [ha])⟩
    · rw [if_neg q1, if_neg q1]; exact hm
def isW : Tok → Bool | .word _ => true | _ => false
def wordOf : Tok → Option Word | .word w => some w | _ => none
/-- the words that stand here in a row: where they end, and their copy -/
theorem words_eq (ts : List Tok) : ∀ (n : Nat) (t : List UInt8) (p : UInt64), Rest t p (toks ts) → (∀ a ∈ ts, GoodT a) → ts.length ≤ n →
    Rest t (words n t p) (toks (ts.drop (ts.takeWhile isW).length)) ∧ (words n t p).toNat = p.toNat + (toks (ts.takeWhile isW)).length ∧ noQ (toks (ts.takeWhile isW)) = ((ts.takeWhile isW).filterMap wordOf).flatMap Shell.wordCode := by
  induction ts with
  | nil => intro n t p h _ _; cases n with
           | zero => exact ⟨h, by simp [words], rfl⟩
           | succ n => rw [words, show ((rd t p == 12) = false) from at_tok h 12]; exact ⟨h, by simp, rfl⟩
  | cons a ts ih =>
    intro n t p h g hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have r12 : (rd t p == 12) = decide (first (a :: ts) = 12) := at_tok h 12
    cases a with
    | word w =>
      have gw : Good w := g (.word w) (by simp)
      have pw := past_word h gw
      obtain ⟨i1, i2, i3⟩ := ih n t _ pw.1 (fun a ha => g a (by simp [ha])) (by simpa using hn)
      rw [words, r12, if_pos (by rfl), List.takeWhile_cons, if_pos (by rfl)]
      refine ⟨by simpa using i1, by rw [i2, pw.2]; simp [toks, tc]; omega, ?_⟩
      rw [show toks (.word w :: ts.takeWhile isW) = (12 :: (body w ++ [15])) ++ toks (ts.takeWhile isW) by simp [toks, tc], noQ_app, noQ_word gw, i3]; rfl
    | _ => rw [words, r12, if_neg (by simp [first]), List.takeWhile_cons, if_neg (by simp [isW])]; exact ⟨h, by simp, rfl⟩
theorem small_nam (n : Nat) : ∀ t i e, small n t i e = nam n t i e := by
  induction n with | zero => intros; rfl | succ n ih => intro t i e; rw [small, nam, ih]
theorem sname_eq (t i e) : sname t i e = isName t i e := by rw [sname, isName, small_nam]
theorem star_name : ∀ (xs : List UInt8), (∀ b ∈ xs, Shell.plain b = true) → Shell.isName (xs.map isStar) = Shell.isName xs ∧ (Shell.isName xs = true → xs.map isStar = xs) := by
  intro xs hx
  have all : ∀ b, Shell.plain b = true → Shell.lower (isStar b) = Shell.lower b ∧ (decide (Shell.lower (isStar b) = true ∨ Shell.digit (isStar b) = true ∨ isStar b = 95)) = decide (Shell.lower b = true ∨ Shell.digit b = true ∨ b = 95) := allBytes (by decide +kernel)
  constructor
  · simp only [Shell.isName, List.all_map]; congr 1
    · cases xs with | nil => rfl | cons b xs => exact (all b (hx b (by simp))).1
    · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact ⟨fun h b hb => by have := h b hb; rw [Function.comp, (all b (hx b hb)).2] at this; exact this, fun h b hb => by rw [Function.comp, (all b (hx b hb)).2]; exact h b hb⟩
  · intro q; conv => rhs; rw [← List.map_id xs]
    exact List.map_congr_left fun b hb => by have := name_all q b hb; simp [isStar, this.2.1, this.2.2.1]
/-- the letters from i to e are a name -/
theorem sname_at {t i e a r} (h : Rest t i (a ++ 15 :: r)) (he : e.toNat = i.toNat + a.length) : (sname t i e == 0) = !Shell.isName a := by
  rw [sname_eq]; exact isName_eq h he fun _ b hb => by simp at hb; subst hb; rfl
theorem sname_at' {t i e a r} (h : Rest t i (a ++ 61 :: r)) (he : e.toNat = i.toNat + a.length) : (sname t i e == 0) = !Shell.isName a := by
  rw [sname_eq]; exact isName_eq h he fun _ b hb => by simp at hb; subst hb; rfl
theorem noQ_name {a} (h : Shell.isName a = true) : noQ a = a := List.filter_eq_self.2 fun b hb => by simpa using (big_ne b (.inl (name_all h b hb).1)).2.1
/-! ## `x=word` -/
def eqLet (p : Piece) : Bool := match p with | .lit b false => Shell.letter b | _ => false
theorem equal_eq (a : List UInt8) : ∀ (n : Nat) (t : List UInt8) (p : UInt64) (c : UInt8) (r : List UInt8), Rest t p (a ++ c :: r) → (∀ b ∈ a, Shell.letter b = true) → Shell.letter c = false → a.length < n →
    if c = 61 then (equal n t p).toNat = p.toNat + a.length else equal n t p = 0 := by
  induction a with
  | nil =>
    intro n t p c r h _ hc hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [equal, h.head, List.nil_append, List.headD_cons, letter_eq, hc, show ((c.toUInt64 == 61) = decide (c = 61)) from same8 c 61]
    split <;> simp_all
  | cons b a ih =>
    intro n t p c r h ha hc hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have s := h.size; have hx := h.1; simp at s
    have I := ih n t (p + 1) c r h.next (fun b hb => ha b (by simp [hb])) hc (by simpa using hn)
    rw [equal, h.head, List.cons_append, List.headD_cons, letter_eq, if_pos (ha b (by simp))]
    rw [add p 1 (by simp; omega)] at I
    split at I
    · rename_i q; rw [if_pos q, I]; simp; omega
    · rename_i q; rw [if_neg q, I]
/-- a word: its letters without quotes in front, what then comes -/
theorem split_eq {w} (g : Good w) : ∃ (xs : List UInt8) (r : Word), w = xs.map (.lit · false) ++ r ∧ (∀ b ∈ xs, Shell.letter b = true) ∧ (∀ p, r.head? = some p → eqLet p = false) ∧ Good w := by
  refine ⟨(w.takeWhile eqLet).filterMap fun | .lit b _ => some b | _ => none, w.dropWhile eqLet, ?_, ?_, ?_, g⟩
  · conv => lhs; rw [← List.takeWhile_append_dropWhile (p := eqLet) (l := w)]
    congr 1; clear g; induction w with
    | nil => rfl
    | cons p w ih => rw [List.takeWhile_cons]; split
                     · rename_i q; cases p with
                       | lit b z => cases z with | false => simp only [List.filterMap_cons, List.map_cons]; rw [← ih] | true => cases q
                       | _ => cases q
                     · rfl
  · clear g; induction w with
    | nil => simp
    | cons p w ih => rw [List.takeWhile_cons]; split
                     · rename_i q; cases p with
                       | lit b z => cases z with
                         | false => simp only [List.filterMap_cons, List.mem_cons]; rintro c (rfl | hc); exact q; exact ih c hc
                         | true => cases q
                       | _ => cases q
                     · simp
  · intro p hp; have := List.head?_dropWhile_not eqLet w; rw [hp] at this; simpa using this
theorem letters_star {xs : List UInt8} (h : ∀ b ∈ xs, Shell.letter b = true) : xs.map isStar = xs := by
  have all : ∀ b, Shell.letter b = true → isStar b = b := allBytes (by decide +kernel)
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left fun b hb => all b (h b hb)
theorem assigns_split (xs : List UInt8) (r : Word) (h1 : ∀ b ∈ xs, Shell.letter b = true) (h2 : ∀ p, r.head? = some p → eqLet p = false) :
    Shell.assigns (xs.map (.lit · false) ++ r) = if xs ≠ [] ∧ r.head? = some (.lit 61 false) then some (xs, r.tail) else none := by
  have t : (xs.map (Piece.lit · false) ++ r).takeWhile eqLet = xs.map (.lit · false) := by
    induction xs with
    | nil => cases r with | nil => rfl | cons p r => rw [List.map_nil, List.nil_append, List.takeWhile_cons, h2 p rfl]; rfl
    | cons b xs ih => rw [List.map_cons, List.cons_append, List.takeWhile_cons, if_pos (show eqLet (.lit b false) = true from h1 b (by simp)), ih fun c hc => h1 c (by simp [hc])]
  have f : (xs.map (Piece.lit · false)).filterMap (fun | .lit b _ => some b | _ => none) = xs := by
    clear t h1; induction xs with | nil => rfl | cons b xs ih => simp only [List.map_cons, List.filterMap_cons, ih]
  have e : ∀ w, Shell.assigns w = (let x := (w.takeWhile eqLet).filterMap fun | .lit b _ => some b | _ => none; if x ≠ [] ∧ w[x.length]? = some (.lit 61 false) then some (x, w.drop (x.length + 1)) else none) := fun w => rfl
  rw [e]; simp only [t]; rw [f]
  have g1 : (xs.map (Piece.lit · false) ++ r)[xs.length]? = r.head? := by
    rw [List.getElem?_append_right (by simp)]; simp; cases r <;> rfl
  have g2 : (xs.map (Piece.lit · false) ++ r).drop (xs.length + 1) = r.tail := by
    rw [List.drop_append]; simp
  rw [g1, g2]
/-- behind the letters without quotes comes nothing or a quote -/
def Front : Word → Prop | [] => True | .quote :: _ => True | .lit b false :: w => Shell.plain b = true ∧ Front w | _ => False
theorem Good.front {w} (g : Good w) : Front w := by
  obtain ⟨xs, r, rfl, h1, h2, h3⟩ := g
  induction xs with
  | nil => rcases h2 with rfl | h2
           · trivial
           · cases r with | nil => trivial | cons p r => simp at h2; subst h2; trivial
  | cons b xs ih => exact ⟨h1 b (by simp), ih fun c hc => h1 c (by simp [hc])⟩
theorem front_app (xs : List UInt8) (r : Word) (h : Front (xs.map (.lit · false) ++ r)) : Front r := by
  induction xs with | nil => exact h | cons b xs ih => exact ih h.2
/-- what stands behind the letters: an `=`, or no letter and no `=` -/
theorem behind {r : Word} {t : List UInt8} (h : Front r) (h2 : ∀ p, r.head? = some p → eqLet p = false) : ∃ c u, body r ++ 15 :: t = c :: u ∧ Shell.letter c = false ∧ (c = 61 ↔ r.head? = some (.lit 61 false)) := by
  cases r with
  | nil => exact ⟨15, t, rfl, by decide, by simp⟩
  | cons p r =>
    have z := h2 p rfl
    cases p with
    | quote => exact ⟨16, _, rfl, by decide, by simp⟩
    | status => cases h
    | var x => cases h
    | lit b q =>
      cases q with
      | true => cases h
      | false =>
        have all : ∀ b, Shell.plain b = true → Shell.letter b = false → Shell.letter (isStar b) = false ∧ (isStar b = 61 ↔ b = 61) := allBytes (by decide +kernel)
        have := all b h.1 z
        have hb := body_lits [b]; simp only [body, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
        exact ⟨isStar b, body r ++ 15 :: t, by rw [body, List.flatMap_cons, hb]; rfl, this.1, by rw [this.2]; simp⟩
theorem flat_code (w : Word) : Shell.flatCode w = 12 :: w.flatMap flatPiece ++ [15] := by
  have : (fun p : Piece => match p with | .lit b _ => [b] | p => p.code) = flatPiece := by funext p; cases p <;> rfl
  exact congrArg (fun f => 12 :: w.flatMap f ++ [15]) this
/-- **`x=word`, or not** -/
theorem let_eq {t p w ts} (h : Rest t p (toks (.word w :: ts))) (g : Good w) :
    match Shell.assigns w with
    | none => equal (len' t) t (p + 1) ≤ p + 1
    | some (x, v) => ¬ equal (len' t) t (p + 1) ≤ p + 1 ∧ (sname t (p + 1) (equal (len' t) t (p + 1)) == 0) = !Shell.isName x ∧
        (Shell.isName x = true → ∀ o, take (len' t) t (equal (len' t) t (p + 1) + 1) (past (len' t) t p) 1 (put (put (take (len' t) t (p + 1) (equal (len' t) t (p + 1)) 0 (put o 23)) 4) 12) = o ++ (Cmd.set x v).code) ∧ OkW v := by
  obtain ⟨xs, r, e, h1, h2, -⟩ := split_eq g
  have pw := (past_word h g).2
  have hw := (rest_word h).next
  have fr := front_app xs r (e ▸ g.front)
  obtain ⟨c, u, e1, hc, hc'⟩ := behind (t := toks ts) fr h2
  have be : body w = xs ++ body r := by rw [e, body, List.flatMap_append]; congr 1; exact (body_lits xs).trans (letters_star h1)
  have hx : Rest t (p + 1) (xs ++ c :: u) := by rw [← e1, ← List.append_assoc, ← be]; exact hw
  have f := hx.size; have hl := hx.1; have hh := (rest_word h).size; simp only [List.length_append, List.length_cons] at f hh
  have p1 : (p + 1).toNat = p.toNat + 1 := (add p 1 (by simp; omega)).trans rfl
  have E := equal_eq xs (len' t) t (p + 1) c u hx h1 hc (by unfold len'; omega)
  have as := assigns_split xs r h1 h2; rw [← e] at as; rw [as]
  by_cases q : xs ≠ [] ∧ r.head? = some (.lit 61 false)
  · rw [if_pos q]
    have c61 := hc'.2 q.2
    rw [if_pos c61] at E
    generalize equal (len' t) t (p + 1) = e2 at E ⊢
    have pos := List.length_pos_iff.2 q.1
    subst c61
    refine ⟨by rw [UInt64.le_iff_toNat_le]; omega, sname_at' hx E, fun hn o => ?_, fun p hp => g.ok p (by rw [e]; exact List.mem_append_right _ (List.mem_of_mem_tail hp))⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = .lit 61 false :: r' := by cases r with | nil => simp at q | cons a r => simp at q; exact ⟨r, by rw [q.2]⟩
    have hu : u = body r' ++ 15 :: toks ts := by simpa [body, pc, Piece.code] using e1.symm
    have e3 : (e2 + 1).toNat = e2.toNat + 1 := (add e2 1 (by simp; omega)).trans rfl
    have h3 : Rest t (e2 + 1) ((body r' ++ [15]) ++ toks ts) := by
      have := hx.skip (UInt64.ofNat (xs.length + 1)) (by rw [UInt64.toNat_ofNat']; simp; exact Nat.le_trans (Nat.mod_le _ _) (by omega))
      have m1 : (UInt64.ofNat (xs.length + 1)).toNat = xs.length + 1 := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      rw [m1, hu] at this
      rw [show (xs ++ 61 :: (body r' ++ 15 :: toks ts)).drop (xs.length + 1) = (body r' ++ [15]) ++ toks ts by simp [List.drop_append]] at this
      exact this.of_eq (UInt64.toNat_inj.1 (by rw [add _ _ (by omega), m1, e3]; omega))
    have ok : ∀ p ∈ r', Ok p := fun p hp => g.ok p (by rw [e]; simp [hp])
    have lb : (body w).length = xs.length + 1 + (body r').length := by rw [be]; simp [body, pc, Piece.code]; omega
    rw [take_eq xs (len' t) t (p + 1) e2 _ _ hx E (by unfold len'; omega), take_flat (body r' ++ [15]) (len' t) t (e2 + 1) _ (toks ts) _ h3 (by rw [pw, e3, E, lb, p1]; simp; omega) (by simp only [List.length_append, List.length_cons, List.length_nil]; unfold len'; omega),
      noQ_name hn, flat_app, flat_body ok, List.tail_cons, Cmd.code, flat_code]
    simp [put, flat, noQ]
  · rw [if_neg q]
    show equal (len' t) t (p + 1) ≤ p + 1
    rw [UInt64.le_iff_toNat_le]
    by_cases c61 : c = 61
    · rw [if_pos c61] at E; have : xs = [] := Decidable.byContradiction fun z => q ⟨z, hc'.1 c61⟩
      subst this; simp at E; omega
    · rw [if_neg c61] at E; rw [E]; simp
/-! ## The commands -/
variable {t : List UInt8} {A B : Type} [Fine A] [Fine B]
/-- after a part that was read comes the next -/
theorem Got.then {o1 X : List UInt8} {a1 : UInt64} {Y : UInt64} {c : A → List UInt8} {c' : B → List UInt8} {o o' : List UInt8} {s : Res (A × List Tok)} {F : A × List Tok → Res (B × List Tok)}
    (h : Got t (o1, a1) c o s) (k : ∀ a ts, o1 = o ++ c a → Rest t a1 (toks ts) → (∀ x ∈ ts, GoodT x) → Fine.fine a → Got t (X, Y) c' o' (F (a, ts))) :
    Got t (if 4294967296 ≤ a1 then (o1, a1) else (X, Y)) c' o' (s >>= F) := by
  cases s with
  | ok x => rw [if_neg h.2.1.low]; exact k x.1 x.2 h.1 h.2.1 h.2.2.1 h.2.2.2
  | more => rw [if_pos (by rw [show a1 = _ from h]; decide)]; exact h
  | no why => rw [if_pos h.1]; exact h
theorem Wanted.then {e : UInt64} {o0 : List UInt8} {R : List UInt8 × UInt64} {c' : B → List UInt8} {o' : List UInt8} {s : Res (List Tok)} {F : List Tok → Res (B × List Tok)}
    (h : Wanted t e s) (k : ∀ ts, Rest t e (toks ts) → (∀ x ∈ ts, GoodT x) → Got t R c' o' (F ts)) :
    Got t (if 4294967296 ≤ e then (o0, e) else R) c' o' (s >>= F) := by
  cases s with
  | ok x => rw [if_neg h.1.low]; exact k x h.1 h.2
  | more => rw [if_pos (by rw [show e = _ from h]; decide)]; exact h
  | no why => rw [if_pos h.1]; exact h
theorem Got.then' {r R : List UInt8 × UInt64} {c : A → List UInt8} {c' : B → List UInt8} {o o' : List UInt8} {s : Res (A × List Tok)} {F : A × List Tok → Res (B × List Tok)}
    (h : Got t r c o s) (k : ∀ a ts, r.1 = o ++ c a → Rest t r.2 (toks ts) → (∀ x ∈ ts, GoodT x) → Fine.fine a → Got t R c' o' (F (a, ts))) :
    Got t (if 4294967296 ≤ r.2 then (r.1, r.2) else R) c' o' (s >>= F) := Got.then (X := R.1) (Y := R.2) h k
theorem Got.map {r : List UInt8 × UInt64} {c : A → List UInt8} {c' : B → List UInt8} {o o' : List UInt8} {s : Res (A × List Tok)} {F : A × List Tok → Res (B × List Tok)} (f : A → B)
    (h : Got t r c o s) (k : ∀ a ts, F (a, ts) = .ok (f a, ts)) (e : ∀ a, o ++ c a = o' ++ c' (f a)) (fi : ∀ a, Fine.fine a → Fine.fine (f a)) : Got t r c' o' (s >>= F) := by
  cases s with
  | ok x => show Got t r c' o' (F (x.1, x.2)); rw [k]; exact ⟨by rw [h.1, e], h.2.1, h.2.2.1, fi _ h.2.2.2⟩
  | more => exact h
  | no _ => exact h
def pipeCode (l : List Simple) : List UInt8 := l.flatMap Simple.code ++ [22]
theorem drop_good {ts : List Tok} (g : ∀ a ∈ ts, GoodT a) (p : Tok → Bool) : ∀ a ∈ ts.dropWhile p, GoodT a := fun a ha => g a ((List.dropWhile_sublist p).mem ha)
theorem tail_good {ts : List Tok} (g : ∀ a ∈ ts, GoodT a) : ∀ a ∈ ts.tail, GoodT a := fun a ha => g a (List.mem_of_mem_tail ha)
theorem go_eq (n : Nat) :
    (∀ ts p o, Rest t p (toks ts) → (∀ a ∈ ts, GoodT a) → ts ≠ [] → Got t (go n t 0 p o) pipeCode o (Shell.pipeline n ts)) ∧
    (∀ ts p o, Rest t p (toks ts) → (∀ a ∈ ts, GoodT a) → Got t (go n t 1 p o) Cmd.code o (Shell.command n ts)) ∧
    (∀ ts p o, Rest t p (toks ts) → (∀ a ∈ ts, GoodT a) → Got t (go n t 2 p o) Cmd.code o (Shell.branch n ts)) ∧
    (∀ ts p o a, Rest t p (toks ts) → (∀ a ∈ ts, GoodT a) → FineC a → Got t (go n t 3 p (o ++ Cmd.code a)) Cmd.code o (Shell.chain n a ts)) ∧
    (∀ ts p o, Rest t p (toks ts) → (∀ a ∈ ts, GoodT a) → Got t (go n t 4 p o) Cmd.code o (Shell.list n ts)) := by
  induction n with
  | zero =>
    have l : ∀ o, Got (A := Cmd) t (o, 12884901888) Cmd.code o (Shell.said "too long") := fun o => (by decide +kernel : Why 12884901888 (txt "too long"))
    exact ⟨fun _ _ _ _ _ _ => (by decide +kernel : Why 12884901888 (txt "too long")), fun ts _ o _ _ => by cases ts <;> exact l o, fun _ _ o _ _ => l o, fun _ _ o _ _ _ _ => (by decide +kernel : Why 12884901888 (txt "too long")), fun _ _ o _ _ => l o⟩
  | succ n ih =>
    obtain ⟨i0, i1, i2, i3, i4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- a pipeline
      intro ts p o h g nn
      have ltt : (toks ts).length < 2 * len' t := by have : 0 < (toks ts).length := List.length_pos_iff.2 fun z => nn (toks_nil.1 z); have := h.size; unfold len'; omega
      have T := tool_eq (len' t) ts t p ⟨[], none⟩ (len' t) (len' t) h g ltt ltt ltt
      rw [go, if_pos (by rfl), Shell.pipeline]; dsimp only
      simp only [if_true, Option.isSome_none, Bool.false_eq_true, if_false] at T
      revert T; generalize tool (len' t) t p 0 0 = e
      cases hs : Shell.simple ⟨[], none⟩ ts with
      | more => exact False.elim
      | no why => intro T; rw [if_pos T.1]; exact T
      | ok x =>
        obtain ⟨d, r⟩ := x
        rintro ⟨h1, g1, -, ws, w1, w2, -, w3⟩
        have fd : FineS d := simple_fine _ ts _ d r (Nat.le_refl _) g (by simp) (by simp) hs
        have co : file (len' t) t p e (wrds (len' t) t p e (put o 21)) = o ++ Simple.code d := by rw [w3 trivial, w2, Simple.code, w1]; simp [put]; rfl
        have r8 : (rd t e == 8) = decide (first r = 8) := at_tok h1 8
        rw [if_neg h1.low, co, r8]
        show Got t _ _ _ (if r.head? = some .pipe then _ else _)
        by_cases q : r.head? = some .pipe
        · obtain ⟨r, rfl⟩ : ∃ r', r = .pipe :: r' := by cases r with | nil => cases q | cons a r => simp at q; exact ⟨r, by rw [q]⟩
          have h2 := lines_at (p := e + 1) (ts := r) h1.next
          rw [if_pos q, if_pos (by rfl)]; dsimp only
          show Got t _ _ _ (if Shell.lines r = [] then _ else _)
          by_cases q1 : Shell.lines r = []
          · rw [if_pos q1, if_pos (h2.end'.2 (by rw [q1]; rfl))]; exact rfl
          · rw [if_neg q1, if_neg fun z => q1 (toks_nil.1 (h2.end'.1 z))]
            have := i0 _ _ (o ++ d.code) h2 (drop_good (fun a ha => g1 a (by simp [ha])) _) q1
            exact Got.map (fun l => d :: l) this (fun _ _ => rfl) (fun l => by simp [pipeCode]) (fun l fl => ⟨by simp, by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact fd; exact fl.2 x hx⟩)
        · rw [if_neg q, if_neg (by cases r with | nil => simp [first] | cons a r => cases a <;> simp_all [first])]
          exact ⟨by simp [put, pipeCode], h1, g1, by simp, by intro x hx; rw [List.mem_singleton.1 hx]; exact fd⟩
    · -- a command
      intro ts p o h g
      rw [go, if_neg (by decide), if_pos (by rfl)]
      by_cases nn : ts = []
      · subst nn; rw [if_pos (h.end'.2 rfl)]; exact rfl
      rw [if_neg fun z => nn (toks_nil.1 (h.end'.1 z))]
      obtain ⟨a, ts, rfl⟩ := List.exists_cons_of_ne_nil nn
      rw [Shell.command.eq_def]; dsimp only
      rw [is_eq h g (by decide +kernel : Pack 0x6669 "if"), is_eq h g (by decide +kernel : Pack 0x726f66 "for")]
      by_cases q : Shell.isWord "if" (a :: ts) = true
      · rw [if_pos q, if_pos q]; obtain ⟨w, r, e0⟩ := isWord_cons q; obtain ⟨rfl, e1⟩ := List.cons.inj e0; have e1 := e1.symm; subst e1
        have pw := past_word h (g (.word w) (by simp))
        exact i2 r _ _ pw.1 (tail_good g)
      rw [if_neg q, if_neg q]
      by_cases q : Shell.isWord "for" (a :: ts) = true
      · rw [if_pos q, if_pos q]; obtain ⟨w, r, e0⟩ := isWord_cons q; obtain ⟨rfl, e1⟩ := List.cons.inj e0; have e1 := e1.symm; subst e1
        have pw := past_word h (g (.word w) (by simp))
        dsimp only [List.tail_cons]
        generalize past (len' t) t p = a at pw ⊢
        obtain ⟨h1, -⟩ := pw
        have g1 : ∀ x ∈ r, GoodT x := tail_good g
        have r12 : (rd t a != 12) = !decide (first r = 12) := by rw [bne, show (rd t a == 12) = decide (first r = 12) from at_tok h1 12]
        rw [r12]
        have nw : Why 55834574848 (txt "a name is wanted after for") := by decide +kernel
        cases r with
        | nil => rw [if_pos (h1.end'.2 rfl)]; exact rfl
        | cons x r =>
          rw [if_neg fun z => absurd (toks_nil.1 (h1.end'.1 z)) (by simp)]
          cases x with
          | word x =>
            rw [if_neg (by simp [first])]
            have gx : Good x := g1 (.word x) (by simp)
            have px := past_word h1 gx
            have h1w := (rest_word h1).next
            have hz := (rest_word h1).size; have hl := h1.1; simp only [List.length_append, List.length_cons] at hz
            have a1 : (a + 1).toNat = a.toNat + 1 := (add a 1 (by simp; omega)).trans rfl
            rw [quoted_eq (body x) (len' t) t (a + 1) (toks r) h1w (body15 gx) (by unfold len'; omega)]
            generalize past (len' t) t a = b at px ⊢
            obtain ⟨h2, b1⟩ := px
            have b2 : (b - 1).toNat = (a + 1).toNat + (body x).length := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega), a1, b1]; simp; omega
            dsimp only
            cases qb : Shell.bare x with
            | none => rw [if_pos (by simpa using (bare_none gx).1 qb)]; exact nw
            | some xs =>
              rw [if_neg (by intro z; rw [(bare_none gx).2 (of_decide_eq_true z)] at qb; cases qb)]
              have xe := (bare_eq x xs).1 qb
              have xp : ∀ b ∈ xs, Shell.plain b = true := fun b hb => gx.ok (.lit b false) (by rw [xe]; exact List.mem_map.2 ⟨b, hb, rfl⟩)
              have sn := star_name xs xp
              have be : body x = xs.map isStar := by rw [xe, body_lits]
              rw [sname_at h1w b2, be, sn.1]; dsimp only
              by_cases qn : Shell.isName xs = true
              case neg => rw [if_pos (by simpa using qn), if_pos qn]; exact (by decide +kernel : Why 60129542144 (txt "a name in small letters is wanted after for"))
              rw [if_neg (by simp [qn]), if_neg (not_not_intro qn)]
              have be : body x = xs := be.trans (sn.2 qn)
              have tk : ∀ o, take (len' t) t (a + 1) (b - 1) 0 o = o ++ xs := fun o => by rw [take_eq (body x) (len' t) t (a + 1) (b - 1) _ o h1w b2 (by unfold len'; omega), be, noQ_name qn]
              refine Wanted.then (want_eq h2 (tail_good g1) (by decide +kernel : Pack 0x6e69 "in") (by decide +kernel)) fun ts3 h3 g3 => ?_
              generalize want t b 0x6e69 137438953472 = c at h3 ⊢
              have W := words_eq ts3 (len' t) t c h3 g3 (Nat.le_trans (toks_len ts3) h3.fuel)
              show Got t _ _ _ (if ts3.drop (ts3.takeWhile isW).length = [] then _ else _)
              have cu : ts3.takeWhile isW ++ ts3.drop (ts3.takeWhile isW).length = ts3 := by
                clear W g3 h3; induction ts3 with
                | nil => rfl
                | cons y ts3 ih => rw [List.takeWhile_cons]; split
                                   · simp [ih]
                                   · rfl
              have g4 : ∀ a ∈ ts3.drop (ts3.takeWhile isW).length, GoodT a := fun a ha => g3 a (List.mem_of_mem_drop ha)
              have fu := h3.fuel
              have h3' : Rest t c (toks (ts3.takeWhile isW) ++ toks (ts3.drop (ts3.takeWhile isW).length)) := by rw [← List.flatMap_append, cu]; exact h3
              generalize words (len' t) t c = e at W ⊢
              obtain ⟨h4, e1, e2⟩ := W
              have tw : ∀ o, take (len' t) t c e 0 o = o ++ ((ts3.takeWhile isW).filterMap wordOf).flatMap Shell.wordCode := fun o => by
                rw [take_eq _ (len' t) t c e _ o h3' e1 (by have := h3'.fuel; simp only [List.length_append] at this; omega), e2]
              have fw : ∀ w ∈ (ts3.takeWhile isW).filterMap wordOf, OkW w := by
                intro w hw; obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 hw
                cases a with
                | word y => cases e; exact (g3 (.word w) ((List.takeWhile_sublist _).mem ha)).ok
                | _ => cases e
              generalize hws : (ts3.takeWhile isW).filterMap wordOf = ws at tw fw
              show Got t _ _ _ (if ts3.drop (ts3.takeWhile isW).length = [] then _ else if (ts3.drop (ts3.takeWhile isW).length).head? ≠ some .semi ∧ (ts3.drop (ts3.takeWhile isW).length).head? ≠ some .line then _ else
                (Shell.want "do" (Shell.lines (ts3.drop (ts3.takeWhile isW).length).tail) >>= fun t => Shell.list n t >>= fun x => Shell.want "done" x.2 >>= fun t => Res.ok (Cmd.each xs ((ts3.takeWhile isW).filterMap wordOf) x.1, t)))
              rw [hws]
              generalize ts3.drop (ts3.takeWhile isW).length = ts4 at h4 g4 ⊢
              by_cases q4 : ts4 = []
              · rw [if_pos q4, if_pos (h4.end'.2 (by rw [q4]; rfl))]; exact rfl
              rw [if_neg q4, if_neg fun z => q4 (toks_nil.1 (h4.end'.1 z)), bne, bne, show (rd t e == 6) = decide (first ts4 = 6) from at_tok h4 6, show (rd t e == 7) = decide (first ts4 = 7) from at_tok h4 7]
              by_cases q5 : ts4.head? = some .semi ∨ ts4.head? = some .line
              case neg =>
                rw [if_pos (not_or.1 q5), if_pos (by cases ts4 with | nil => simp [first] | cons x r => cases x <;> simp_all [first])]
                exact (by decide +kernel : Why 64424509440 (txt "; is wanted before do"))
              obtain ⟨y, r4, rfl, hy⟩ : ∃ x r, ts4 = x :: r ∧ (x = .semi ∨ x = .line) := by cases ts4 with | nil => simp at q5 | cons x r => exact ⟨x, r, rfl, by simpa using q5⟩
              have h5 : Rest t (e + 1) (toks r4) := by rcases hy with rfl | rfl <;> exact h4.next
              rw [if_neg (fun z => (not_or.2 z) q5), if_neg (by rcases hy with rfl | rfl <;> simp [first])]
              refine Wanted.then (want_eq (lines_at h5) (drop_good (tail_good g4) _) (by decide +kernel : Pack 0x6f64 "do") (by decide +kernel)) fun ts6 h6 g6 => ?_
              refine Got.then' (i4 ts6 _ _ h6 g6) fun bd ts7 e7 h7 g7 f7 => ?_
              dsimp only
              refine Wanted.then (want_eq h7 g7 (by decide +kernel : Pack 0x656e6f64 "done") (by decide +kernel)) fun ts8 h8 g8 => ?_
              exact ⟨by rw [e7, tw, tk]; simp [put, Cmd.code], h8, g8, qn, fw, f7⟩
          | _ => rw [if_pos (by simp [first])]; exact nw
      rw [if_neg q, if_neg q, closes_eq h g, foreign_eq h g]
      by_cases q : Shell.closers.any (Shell.isWord · (a :: ts)) = true
      · rw [if_pos q, if_pos q]; exact (by decide +kernel : Why 68719476736 (txt "then, else, fi, do or done without its beginning"))
      rw [if_neg q, if_neg q]
      by_cases q : Shell.unknown.any (Shell.isWord · (a :: ts)) = true
      · rw [if_pos q, if_pos q]; exact (by decide +kernel : Why 73014444032 (txt "this word of the shell is not known here"))
      rw [if_neg q, if_neg q]
      have r12 : (rd t p == 12) = decide (first (a :: ts) = 12) := at_tok h 12
      have pl : Got t (go n t 0 p o) Cmd.code o (Shell.pipeline n (a :: ts) >>= fun x => .ok (.pipe x.1, x.2)) := Got.map Cmd.pipe (i0 _ p o h g nn) (fun _ _ => rfl) (fun _ => rfl) (fun _ h => h)
      rw [r12]
      · cases a with
        | word w =>
          have gw : Good w := g (.word w) (by simp)
          have L := let_eq h gw
          have pw := past_word h gw
          rw [if_pos (c := decide (first (.word w :: ts) = 12) = true) (by rfl)]
          show Got t _ _ _ (match Shell.assigns w with | some (x, v) => _ | none => _)
          cases ha : Shell.assigns w with
          | none => rw [ha] at L; rw [if_pos L]; exact pl
          | some xv =>
            obtain ⟨x, v⟩ := xv; rw [ha] at L; obtain ⟨l1, l2, l3, l4⟩ := L
            rw [if_neg l1, l2]; dsimp only
            cases qn : Shell.isName x with
            | false => exact (by decide +kernel : Why 77309411328 (txt "a name in small letters is wanted before ="))
            | true =>
              rw [if_neg (by simp), l3 qn, show ((rd t (past (len' t) t p) == 12) = decide (first ts = 12)) from at_tok pw.1 12, show ((rd t (past (len' t) t p) == 11) = decide (first ts = 11)) from at_tok pw.1 11, show ((rd t (past (len' t) t p) == 8) = decide (first ts = 8)) from at_tok pw.1 8]
              have al : Why 81604378624 (txt "x=.. stands alone") := by decide +kernel
              cases ts with
              | nil => exact ⟨rfl, pw.1, tail_good g, qn, l4⟩
              | cons a ts => cases a <;> first | exact al | exact ⟨rfl, pw.1, tail_good g, qn, l4⟩
        | _ => exact pl
    · -- behind `if`
      intro ts p o h g
      rw [go, if_neg (by decide), if_neg (by decide), if_pos (by rfl), Shell.branch]; dsimp only
      refine Got.then' (i4 ts p o h g) fun c ts1 e1 h1 g1 f1 => ?_
      dsimp only
      refine Wanted.then (want_eq h1 g1 (by decide +kernel : Pack 0x6e656874 "then") (by decide +kernel)) fun ts2 h2 g2 => ?_
      refine Got.then' (i4 ts2 _ _ h2 g2) fun a ts3 e3 h3 g3 f3 => ?_
      dsimp only
      rw [is_eq h3 g3 (by decide +kernel : Pack 0x66696c65 "elif"), is_eq h3 g3 (by decide +kernel : Pack 0x65736c65 "else")]
      by_cases q : Shell.isWord "elif" ts3 = true
      · rw [if_pos q, if_pos q]; obtain ⟨w, r, rfl⟩ := isWord_cons q
        have pw := past_word h3 (g3 (.word w) (by simp))
        refine Got.then' (i2 r _ _ pw.1 (tail_good g3)) fun b ts4 e4 h4 g4 f4 => ?_
        exact ⟨by rw [e4, e3, e1]; simp [put, Cmd.code], h4, g4, f1, f3, f4⟩
      rw [if_neg q, if_neg q]
      by_cases q : Shell.isWord "else" ts3 = true
      · rw [if_pos q, if_pos q]; obtain ⟨w, r, rfl⟩ := isWord_cons q
        have pw := past_word h3 (g3 (.word w) (by simp))
        refine Got.then' (i4 r _ _ pw.1 (tail_good g3)) fun b ts4 e4 h4 g4 f4 => ?_
        dsimp only
        refine Wanted.then (want_eq h4 g4 (by decide +kernel : Pack 0x6966 "fi") (by decide +kernel)) fun ts5 h5 g5 => ?_
        exact ⟨by rw [e4, e3, e1]; simp [put, Cmd.code], h5, g5, f1, f3, f4⟩
      · rw [if_neg q, if_neg q]
        refine Wanted.then (want_eq h3 g3 (by decide +kernel : Pack 0x6966 "fi") (by decide +kernel)) fun ts5 h5 g5 => ?_
        exact ⟨by rw [e3, e1]; simp [put, Cmd.code], h5, g5, f1, f3, trivial⟩
    · -- `&&` and `||`
      intro ts p o a h g fa
      have r9 : (rd t p == 9) = decide (first ts = 9) := at_tok h 9
      have r10 : (rd t p == 10) = decide (first ts = 10) := at_tok h 10
      rw [go, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by rfl), r9, r10]
      have no : first ts ≠ 9 → first ts ≠ 10 → Shell.chain (n + 1) a ts = .ok (a, ts) → Got t (if (decide (first ts = 9) || decide (first ts = 10)) = true then
          (match go n t 1 (lines (len' t) t (p + 1)) (put (o ++ a.code) (rd t p + 15)) with | (o, a) => if 4294967296 ≤ a then (o, a) else go n t 3 a (put o 27)) else (o ++ a.code, p)) Cmd.code o (Shell.chain (n + 1) a ts) := by
        intro q1 q2 q3; rw [if_neg (by simp [q1, q2]), q3]; exact ⟨rfl, h, g, fa⟩
      cases ts with
      | nil => exact no (by decide) (by decide) rfl
      | cons x ts =>
        cases x with
        | and =>
          have hd : rd t p = 9 := by simpa [first] using r9
          rw [if_pos (by rfl), Shell.chain, hd]
          refine Got.then' (i1 _ _ _ (lines_at (ts := ts) h.next) (drop_good (tail_good g) _)) fun b ts1 e1 h1 g1 f1 => ?_
          dsimp only
          have := i3 ts1 _ o (.and a b) h1 g1 ⟨fa, f1⟩
          rw [e1]; simpa [put, Cmd.code] using this
        | or =>
          have hd : rd t p = 10 := by simpa [first] using r10
          rw [if_pos (by rfl), Shell.chain, hd]
          refine Got.then' (i1 _ _ _ (lines_at (ts := ts) h.next) (drop_good (tail_good g) _)) fun b ts1 e1 h1 g1 f1 => ?_
          dsimp only
          have := i3 ts1 _ o (.or a b) h1 g1 ⟨fa, f1⟩
          rw [e1]; simpa [put, Cmd.code] using this
        | _ => exact no (by simp [first]) (by simp [first]) rfl
    · -- commands behind each other
      intro ts p o h g
      rw [go, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), Shell.list]; dsimp only
      refine Got.then' (i1 _ _ o (lines_at h) (drop_good g _)) fun a ts1 e1 h1 g1 f1 => ?_
      dsimp only
      rw [e1]
      refine Got.then' (i3 ts1 _ o a h1 g1 f1) fun a2 ts2 e2 h2 g2 f2 => ?_
      dsimp only
      have stop : ∀ (ts : List Tok) (q : UInt64), Rest t q (toks ts) → (∀ a ∈ ts, GoodT a) → (decide (len t ≤ q) || closes t q == 1) = decide (ts = [] ∨ Shell.closers.any (Shell.isWord · ts) = true) := by
        intro ts q h g; rw [closes_eq h g]; simp only [h.end', toks_nil]; rw [Bool.eq_iff_iff]; simp
      rw [stop ts2 _ h2 g2, e2]
      generalize (go n t 3 (go n t 1 (lines (len' t) t p) o).2 (o ++ a.code)).2 = b at h2 ⊢
      clear e2 h1 g1 e1
      have r6 : (rd t b == 6) = decide (first ts2 = 6) := at_tok h2 6
      have r7 : (rd t b == 7) = decide (first ts2 = 7) := at_tok h2 7
      rw [r6, r7]
      by_cases q : ts2 = [] ∨ Shell.closers.any (Shell.isWord · ts2) = true
      · rw [if_pos (by simpa using q), if_pos (c := decide (ts2 = [] ∨ Shell.closers.any (Shell.isWord · ts2) = true) = true) (by simpa using q)]; exact ⟨rfl, h2, g2, f2⟩
      rw [if_neg (by simpa using q), if_neg (c := decide (ts2 = [] ∨ Shell.closers.any (Shell.isWord · ts2) = true) = true) (by simpa using q)]
      by_cases q1 : ts2.head? = some .semi ∨ ts2.head? = some .line
      · obtain ⟨x, r, rfl, hx⟩ : ∃ x r, ts2 = x :: r ∧ (x = .semi ∨ x = .line) := by cases ts2 with | nil => simp at q1 | cons x r => exact ⟨x, r, rfl, by simpa using q1⟩
        have h3 : Rest t (b + 1) (toks r) := by rcases hx with rfl | rfl <;> exact h2.next
        have h4 := lines_at h3
        have g4 : ∀ a ∈ Shell.lines r, GoodT a := drop_good (tail_good g2) _
        rw [if_pos q1, if_pos (by rcases hx with rfl | rfl <;> simp [first])]
        rw [stop _ _ h4 g4]
        show Got t _ _ _ (if decide (Shell.lines r = [] ∨ Shell.closers.any (Shell.isWord · (Shell.lines r)) = true) = true then _ else _)
        by_cases q2 : Shell.lines r = [] ∨ Shell.closers.any (Shell.isWord · (Shell.lines r)) = true
        · rw [if_pos (by simpa using q2), if_pos (c := decide (Shell.lines r = [] ∨ Shell.closers.any (Shell.isWord · (Shell.lines r)) = true) = true) (by simpa using q2)]; exact ⟨rfl, h4, g4, f2⟩
        · rw [if_neg (by simpa using q2), if_neg (c := decide (Shell.lines r = [] ∨ Shell.closers.any (Shell.isWord · (Shell.lines r)) = true) = true) (by simpa using q2)]
          exact Got.map (fun b => .then' a2 b) (i4 _ _ _ h4 g4) (fun _ _ => rfl) (fun b => by simp [Cmd.code]) (fun b fb => ⟨f2, fb⟩)
      · rw [if_neg q1, if_neg (by cases ts2 with | nil => simp [first] | cons x r => cases x <;> simp_all [first])]
        exact (by decide +kernel : Why 85899345920 (txt "; is wanted between two commands"))
end Parse
