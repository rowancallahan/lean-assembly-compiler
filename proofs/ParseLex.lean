-- SPDX-License-Identifier: GPL-2.0-only
import ProgramParse
import ShellTape
import Drawn
/-! # nano/parse.lean, first part: the letters become words and signs, as `Shell.lex` says -/
namespace Parse
open Shell (Piece Word Tok Res Mode)
/-- from place `i` on stands `t`, up to the end -/
def Rest (x : List UInt8) (i : UInt64) (t : List UInt8) : Prop := x.length < 2 ^ 32 ∧ i.toNat ≤ x.length ∧ x.drop i.toNat = t
theorem add (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 40) : (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
theorem Rest.size {x i t} (h : Rest x i t) : i.toNat + t.length = x.length := by rw [← h.2.2, List.length_drop]; have := h.2.1; omega
theorem len_eq {x : List UInt8} (h : x.length < 2 ^ 32) : (len x).toNat = x.length := by simp only [_root_.len, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
theorem Rest.end' {x i t} (h : Rest x i t) : len x ≤ i ↔ t = [] := by
  rw [UInt64.le_iff_toNat_le, len_eq h.1, ← List.length_eq_zero_iff]; have := h.size; omega
theorem Rest.lt {x i t} (h : Rest x i t) : i < len x ↔ t ≠ [] := by
  rw [UInt64.lt_iff_toNat_lt, len_eq h.1, ← List.length_pos_iff]; have := h.size; omega
theorem Rest.head {x i t} (h : Rest x i t) : rd x i = (t.headD 0).toUInt64 := by
  unfold rd; congr 1; have := congrArg List.head? h.2.2
  rw [List.head?_drop] at this; rw [List.getD_eq_getElem?_getD, this]; cases t <;> rfl
theorem Rest.skip {x i t} (h : Rest x i t) (k : UInt64) (hk : k.toNat ≤ t.length) : Rest x (i + k) (t.drop k.toNat) := by
  have := h.size; have hx := h.1
  have e := add i k (by omega); exact ⟨h.1, by omega, by rw [e, ← List.drop_drop, h.2.2]⟩
theorem Rest.next {x i b t} (h : Rest x i (b :: t)) : Rest x (i + 1) t := by simpa using h.skip 1 (by simp)
theorem Rest.next2 {x i b c t} (h : Rest x i (b :: c :: t)) : Rest x (i + 2) t := by simpa using h.skip 2 (by simp)
theorem Rest.fuel {x i t} (h : Rest x i t) : t.length ≤ len' x := by have := h.size; unfold len'; omega
theorem Rest.of_eq {x i j t} (h : Rest x i t) (q : i = j) : Rest x j t := q ▸ h
/-! ## What is said -/
theorem lit_app (n : Nat) : ∀ (x : List UInt8) (s : UInt64) (o : List UInt8), lit n x s o = o ++ lit n [] s [] := by
  induction n with
  | zero => intro x s o; simp [lit]
  | succ n ih => intro x s o; rw [lit, lit]; split
                 · simp
                 · rw [ih, ih [] _ (put [] _)]; simp [put]
/-- the text of a message -/
def text (c : UInt64) : List UInt8 := say [] c []
theorem both {p : Prop} [Decidable p] {o a b a' b' : List UInt8} (h : a = o ++ a') (k : b = o ++ b') : (if p then a else b) = o ++ if p then a' else b' := by split <;> assumption
theorem wish_app (x : List UInt8) (c : UInt64) (o : List UInt8) : wish x c o = o ++ wish [] c [] := by
  unfold wish; repeat' (with_reducible apply both)
  all_goals first | exact lit_app _ x _ _ | simp
theorem say_app (x : List UInt8) (c : UInt64) (o : List UInt8) : say x c o = o ++ text c := by
  unfold text say; repeat' (with_reducible apply both)
  all_goals (repeat rw [lit_app 8 x])
  all_goals (try rw [wish_app x c o])
  all_goals (repeat rw [lit_app 8 [] _ (lit _ _ _ _)])
  all_goals (try rw [lit_app 8 [] _ (wish _ _ _)])
  all_goals (try rw [lit_app 8 [] _ (put _ _)])
  all_goals simp [put]
/-- `r` says that the text is refused, and why -/
def Why (r : UInt64) (why : Text) : Prop := 4294967296 ≤ r ∧ r ≠ 8589934592 ∧ text (r >>> 32) = why
instance (r why) : Decidable (Why r why) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem cut_at (p : UInt8 → Bool) (u : List UInt8) : u.takeWhile p ++ u.drop (u.takeWhile p).length = u := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.takeWhile_cons]; split
                   · simp [ih]
                   · rfl
/-! ## The letters -/
theorem lower_eq : ∀ b : UInt8, (lower b.toUInt64 == 1) = Shell.lower b := allBytes (by decide +kernel)
theorem digit_eq : ∀ b : UInt8, (digit b.toUInt64 == 1) = Shell.digit b := allBytes (by decide +kernel)
theorem letter_eq : ∀ b : UInt8, (letter b.toUInt64 == 1) = Shell.letter b := allBytes (by decide +kernel)
theorem plain_eq : ∀ b : UInt8, (plain b.toUInt64 == 1) = Shell.plain b := allBytes (by decide +kernel)
theorem small_eq : ∀ b : UInt8, (lower b.toUInt64 == 1 || digit b.toUInt64 == 1 || b.toUInt64 == 95) = decide (Shell.lower b = true ∨ Shell.digit b = true ∨ b = 95) := allBytes (by decide +kernel)
theorem same8 (a b : UInt8) : (a.toUInt64 == b.toUInt64) = decide (a = b) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
theorem run_eq (t : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i : UInt64), Rest x i t → t.length ≤ n → (run n x i).toNat = i.toNat + (t.takeWhile Shell.letter).length := by
  induction t with
  | nil =>
    intro n x i h _; cases n with
    | zero => rfl
    | succ n => rw [run, h.head, if_neg (by decide)]; simp
  | cons b t ih =>
    intro n x i h hn; cases n with
    | zero => simp at hn
    | succ n =>
      have l := h.size; have hx := h.1; simp only [List.length_cons] at l hn
      rw [run, h.head, List.headD_cons, letter_eq, List.takeWhile_cons]; split
      · rw [ih n x _ h.next (by omega), add i 1 (by simp; omega)]; simp; omega
      · simp
theorem nam_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (t : List UInt8), Rest x i (a ++ t) → e.toNat = i.toNat + a.length → a.length ≤ n → (nam n x i e == 1) = a.all fun b => Shell.lower b ∨ Shell.digit b ∨ b = 95 := by
  induction a with
  | nil => intro n x i e t h he _; have : ¬ i < e := by rw [lt64, he]; simp
           cases n <;> simp [nam, this]
  | cons b a ih =>
    intro n x i e t h he hn; cases n with
    | zero => simp at hn
    | succ n =>
      have l := h.size; have hx := h.1; simp only [List.length_cons, List.cons_append, List.length_append] at l hn he
      rw [nam, if_pos (by rw [lt64]; omega), h.head, List.cons_append, List.headD_cons, small_eq, List.all_cons]
      have r := ih n x (i + 1) e t (h.next) (by rw [add i 1 (by simp; omega)]; simp; omega) (by omega)
      by_cases q : Shell.lower b = true ∨ Shell.digit b = true ∨ b = 95
      · rw [if_pos (by simpa using q), r]; simp [q]
      · rw [if_neg (by simpa using q)]; simp [q]
theorem isName_eq {x i e a t} (h : Rest x i (a ++ t)) (he : e.toNat = i.toNat + a.length) (ht : a = [] → ∀ b, t.head? = some b → Shell.lower b = false) : (isName x i e == 0) = !Shell.isName a := by
  unfold isName Shell.isName; rw [h.head]
  cases a with
  | nil =>
    have : (lower ((([] : List UInt8) ++ t).headD 0).toUInt64 == 1) = false := by
      rw [lower_eq]; cases t with | nil => rfl | cons b t => exact ht rfl b rfl
    rw [if_neg (by rw [this]; decide)]; rfl
  | cons b a =>
    have l := h.size
    rw [List.cons_append, List.headD_cons, lower_eq]
    have r := nam_eq (b :: a) (len' x) x i e t h he (by have := h.fuel; simp at this ⊢; omega)
    cases q : Shell.lower b with
    | false => simp [q]
    | true =>
      rw [if_pos rfl]; simp only [List.head?_cons, Option.any_some, q, Bool.true_and]; rw [← r]
      have z : ∀ n i, nam n x i e = 0 ∨ nam n x i e = 1 := by
        intro n; induction n with
        | zero => intro i; exact .inr rfl
        | succ n ih => intro i; rw [nam]; split
                       · split; exact ih _; exact .inl rfl
                       · exact .inr rfl
      rcases z (len' x) i with w | w <;> rw [w] <;> rfl
theorem copy_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (t o : List UInt8), Rest x i (a ++ t) → e.toNat = i.toNat + a.length → a.length ≤ n → copy n x i e o = o ++ a := by
  induction a with
  | nil => intro n x i e t o h he _; have : ¬ i < e := by rw [lt64, he]; simp
           cases n <;> simp [copy, this]
  | cons b a ih =>
    intro n x i e t o h he hn; cases n with
    | zero => simp at hn
    | succ n =>
      have l := h.size; have hx := h.1; simp only [List.length_cons, List.cons_append, List.length_append] at l hn he
      rw [copy, if_pos (by rw [lt64]; omega), h.head, List.cons_append, List.headD_cons, ih n x (i + 1) e t _ h.next (by rw [add i 1 (by simp; omega)]; simp; omega) (by omega)]; simp [put]
/-! ## Words and signs as bytes -/
/-- a letter of a word on its way: also the quotes are seen, 16 -/
def pc : Piece → Text | .quote => [16] | p => p.code
def tc : Tok → Text
  | .semi => [6] | .line => [7] | .pipe => [8] | .and => [9] | .or => [10] | .less => [11]
  | .word w => 12 :: w.flatMap pc ++ [15]
/-- the word that is open -/
def opn : Option Word → Text | none => [] | some v => 12 :: v.flatMap pc
def fl (w : Option Word) : UInt64 := if w.isSome then 1 else 0
theorem shut_eq (w o) : shut (fl w) (o ++ opn w) = o ++ (Shell.flush w).flatMap tc := by cases w <;> simp [shut, fl, opn, Shell.flush, put, tc]
theorem opened_eq (w o p) : opened (fl w) (o ++ opn w) ++ pc p = o ++ opn (some (w.getD [] ++ [p])) := by cases w <;> simp [opened, fl, opn, put]
theorem star_eq : ∀ b : UInt8, (star b.toUInt64).toUInt8 = if b = 42 then 1 else if b = 63 then 2 else b := allBytes (by decide +kernel)
def mq : Mode → UInt64 | .plain => 0 | .single => 1 | .double => 2
/-- are these only digits, without quotes? -/
def digits (w : Word) : Bool := w.all fun p => match p with | .lit b false => Shell.digit b | _ => false
/-- the program has found what the specification says -/
def Lexed (base : Text) (r : List UInt8 × UInt64) : Res (List Tok) → Prop
  | .ok ts => r = (base ++ ts.flatMap tc, 0)
  | .more => r.2 = 8589934592
  | .no why => Why r.2 why
theorem Lexed.op {base r s} (w : Option Word) (ts : List Tok) (h : Lexed (base ++ (Shell.flush w).flatMap tc ++ ts.flatMap tc) r s) : Lexed base r (s >>= fun r => .ok (Shell.flush w ++ ts ++ r)) := by
  cases s with
  | ok a => show r = _; rw [h]; simp
  | more => exact h
  | no why => exact h
theorem signs : ∀ b : UInt8, let c := Char.ofNat b.toNat
    (c = ';' ↔ b = 59) ∧ (c = '|' ↔ b = 124) ∧ (c = '&' ↔ b = 38) ∧ (c = '<' ↔ b = 60) ∧ (c = '\'' ↔ b = 39) ∧ (c = '"' ↔ b = 34) ∧ (c = '$' ↔ b = 36) ∧ (c = '\\' ∨ c = '`' ∨ c = '!' ↔ b = 92 ∨ b = 96 ∨ b = 33) := allBytes (by decide +kernel)
theorem alone : ∀ b : UInt8, 32 ≤ b ∨ b = 10 → Why (b.toUInt64 * 1099511627776) (b :: txt " only inside of '..'") := allBytes (by decide +kernel)
/-- only the letters that the keyboard gives, and the new line -/
def Typed (t : List UInt8) : Prop := ∀ b ∈ t, 32 ≤ b ∨ b = 10
def dig (w : Option Word) : UInt64 := if w.any digits then 1 else 0
theorem digits_snoc (w : Word) (p : Piece) : digits (w ++ [p]) = (digits w && match p with | .lit b false => Shell.digit b | _ => false) := by simp [digits]
theorem at1 {x i t} (h : Rest x (i + 1) t) (c : UInt8) (hc : c ≠ 0) : (rd x (i + 1) == c.toUInt64) = decide (t.head? = some c) := by
  rw [h.head, same8]; cases t with
  | nil => simp [Ne.symm hc]
  | cons b t => simp
theorem Rest.tail {x i b c t} (h : Rest x (i + 1) t) (q : t.head? = some c) (_ : Rest x i (b :: t)) : Rest x (i + 2) t.tail := by
  cases t with
  | nil => simp at q
  | cons d t => have := h.next; rw [UInt64.add_assoc] at this; exact this
theorem tail_typed {b t} (h : Typed (b :: t)) : Typed t := fun c hc => h c (List.mem_cons_of_mem _ hc)
theorem Typed.tail {t} (h : Typed t) : Typed t.tail := fun c hc => h c (List.mem_of_mem_tail hc)
/-- one more letter in a word -/
theorem more_word (o : List UInt8) (w : Option Word) (p : Piece) (hw : w.isSome) : (o ++ opn w) ++ pc p = o ++ opn (some (w.getD [] ++ [p])) := by
  obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hw; simp [opn]
theorem var_code (o x) : put (put o 3 ++ x) 4 = o ++ pc (.var x) := by simp [put, pc, Piece.code]
theorem fl_or (w : Option Word) : fl w = 1 ∨ fl w = 0 := by cases w <;> simp [fl]
/-- **the letters become words and signs as the specification says** -/
theorem lex_eq (n : Nat) : ∀ (k : Nat) (m : Mode) (w : Option Word) (t : List UInt8) (x : List UInt8) (i : UInt64) (o : List UInt8),
    Rest x i t → Typed t → t.length < n → t.length < k → (mq m ≠ 0 → w.isSome ∧ dig w = 0) →
    Lexed o (lex n x i (mq m) (fl w) (dig w) (o ++ opn w)) (Shell.lex k m w t) := by
  induction n with
  | zero => intro k m w t x i o _ _ h; omega
  | succ n ih =>
    intro k m w t x i o h ty hn hk hm
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    cases t with
    | nil =>
      rw [lex, if_pos (h.end'.2 rfl)]
      cases m with
      | plain => rw [if_pos (by decide), shut_eq]; simp only [Shell.lex, Lexed]
      | single => rw [if_neg (by decide)]; simp only [Shell.lex, Lexed]
      | double => rw [if_neg (by decide)]; simp only [Shell.lex, Lexed]
    | cons b t =>
      have h1 := h.next; have hx := h.1; have hl := h.size
      have ty1 := tail_typed ty
      simp only [List.length_cons] at hn hk hl
      rw [lex, if_neg (fun q => by simpa using h.end'.1 q)]
      simp only [h.head, List.headD_cons]
      cases m with
      | single =>
        obtain ⟨hw, hd⟩ := hm (by decide)
        rw [if_pos (by decide), show ((b.toUInt64 == 39) = decide (b = 39)) from same8 b 39, Shell.lex]
        have f1 : fl w = 1 := by simp [fl, hw]
        by_cases q : b = 39
        · rw [if_pos (by simpa using q), if_pos q]
          have := ih k .plain w t x (i + 1) o h1 ty1 (by omega) (by omega) (fun z => absurd rfl z)
          rwa [f1, hd] at this
        · rw [if_neg (by simpa using q), if_neg q]
          have := ih k .single (some (w.getD [] ++ [.lit b true])) t x (i + 1) o h1 ty1 (by omega) (by omega) (fun _ => ⟨rfl, by simp [dig, digits_snoc]⟩)
          rw [← more_word o w _ hw, show dig (some (w.getD [] ++ [Piece.lit b true])) = 0 by simp [dig, digits_snoc]] at this
          simpa [put, pc, Piece.code, fl, mq] using this
      | double =>
        obtain ⟨hw, hd⟩ := hm (by decide)
        have f1 : fl w = 1 := by simp [fl, hw]
        obtain ⟨-, -, -, -, -, s6, s7, s8⟩ := signs b
        rw [if_neg (by decide), if_pos (by decide), show ((b.toUInt64 == 34) = decide (b = 34)) from same8 b 34, show ((b.toUInt64 == 92) = decide (b = 92)) from same8 b 92, show ((b.toUInt64 == 96) = decide (b = 96)) from same8 b 96, show ((b.toUInt64 == 33) = decide (b = 33)) from same8 b 33, show ((b.toUInt64 == 36) = decide (b = 36)) from same8 b 36, Shell.lex]
        simp only [s6, s7, s8]
        have go : ∀ (p : Piece) (t' : List UInt8) (j : UInt64), Rest x j t' → Typed t' → t'.length ≤ t.length → (match p with | .lit _ false => False | _ => True) →
            Lexed o (lex n x j 2 1 0 (o ++ opn w ++ pc p)) (Shell.lex k .double (some (w.getD [] ++ [p])) t') := by
          intro p t' j hj ht hl' hp
          have z : dig (some (w.getD [] ++ [p])) = 0 := by
            simp only [dig, Option.any_some, digits_snoc]; revert hp; cases p with
            | lit c q => cases q <;> simp
            | _ => simp
          have := ih k .double (some (w.getD [] ++ [p])) t' x j o hj ht (by omega) (by omega) (fun _ => ⟨rfl, z⟩)
          rw [← more_word o w _ hw, z] at this; exact this
        by_cases q : b = 34
        · rw [if_pos (by simpa using q), if_pos q]
          have := ih k .plain w t x (i + 1) o h1 ty1 (by omega) (by omega) (fun z => absurd rfl z)
          rwa [f1, hd] at this
        rw [if_neg (by simpa using q), if_neg q]
        by_cases q : b = 92 ∨ b = 96 ∨ b = 33
        · rw [if_pos (by simpa [or_assoc] using q), if_pos q]; exact alone b (ty b (by simp))
        rw [if_neg (by simpa [or_assoc] using q), if_neg q]
        by_cases q : b = 36
        · rw [if_pos (by simpa using q), if_pos q, show ((rd x (i + 1) == 63) = decide (t.head? = some 63)) from at1 h1 63 (by decide), show ((rd x (i + 1) == 123) = decide (t.head? = some 123)) from at1 h1 123 (by decide)]
          by_cases q1 : t.head? = some 63
          · rw [if_pos (by simpa using q1), if_pos q1]
            exact go .status _ _ (h1.tail q1 h) ty1.tail (by simp) trivial
          · rw [if_neg (by simpa using q1), if_neg q1]
            -- the name, behind a `{` or not
            have name : ∀ (r : UInt64) (br : Prop) [Decidable br] (u : List UInt8), Rest x (i + 1 + r) u → Typed u → u.length ≤ t.length → (r == 1) = decide br → r.toNat ≤ 1 → (br → r.toNat = 1) → (¬ br → r = 0) →
                Lexed o (if (isName x (i + 1 + r) (run (len' x) x (i + 1 + r)) == 0) = true then (o ++ opn w, 34359738368) else
                  if (r == 1 && rd x (run (len' x) x (i + 1 + r)) != 125) = true then (o ++ opn w, 38654705664) else
                  lex n x (run (len' x) x (i + 1 + r) + r) 2 1 0 (put (copy (len' x) x (i + 1 + r) (run (len' x) x (i + 1 + r)) (put (o ++ opn w) 3)) 4))
                (if ¬ Shell.isName (u.takeWhile Shell.letter) = true then Shell.said "after $ there must be a name in small letters, or ?"
                  else if br ∧ (u.drop (u.takeWhile Shell.letter).length).head? ≠ some 125 then Shell.said "only ${name}"
                  else Shell.lex k .double (some (w.getD [] ++ [.var (u.takeWhile Shell.letter)])) (if br then (u.drop (u.takeWhile Shell.letter).length).tail else u.drop (u.takeWhile Shell.letter).length)) := by
              intro r br _ u hu tu lu hr r1 r2 r3
              have e := run_eq u (len' x) x _ hu hu.fuel
              have sp : u = u.takeWhile Shell.letter ++ u.drop (u.takeWhile Shell.letter).length := by exact (cut_at _ u).symm
              generalize hA : u.takeWhile Shell.letter = a at *
              generalize hB : u.drop a.length = c at *
              have hu' : Rest x (i + 1 + r) (a ++ c) := sp ▸ hu
              have lz := hu'.size; simp only [List.length_append] at lz
              have al : a.length ≤ len' x := by unfold len'; omega
              have he : Rest x (run (len' x) x (i + 1 + r)) c := by
                have := hu'.skip (UInt64.ofNat a.length) (by rw [UInt64.toNat_ofNat']; simp; exact Nat.le_trans (Nat.mod_le _ _) (by omega))
                have m1 : (UInt64.ofNat a.length).toNat = a.length := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                rw [m1] at this; simp only [List.drop_left] at this
                exact this.of_eq (UInt64.toNat_inj.1 (by rw [e, add _ _ (by omega), m1]))
              have ht : a = [] → ∀ b, c.head? = some b → Shell.lower b = false := by
                intro z d hd; subst z
                have hc : c = u := by simpa using hB.symm
                subst hc
                cases c with
                | nil => simp at hd
                | cons d' c =>
                  simp at hd; subst hd
                  rw [List.takeWhile_cons] at hA
                  cases ql : Shell.letter d' with
                  | true => simp [ql] at hA
                  | false => simp only [Shell.letter, decide_eq_false_iff_not, not_or] at ql; simpa using ql.1
              rw [isName_eq hu' e ht]
              cases qn : Shell.isName a with
              | false => rw [if_pos (by simp), if_pos (by simp)]; exact (by decide +kernel : Why 34359738368 (txt "after $ there must be a name in small letters, or ?"))
              | true =>
                rw [if_neg (by simp), if_neg (c := ¬ true = true) (by simp), hr, he.head]
                have hh : ((c.headD 0).toUInt64 != 125) = decide (c.head? ≠ some 125) := by
                  rw [bne, show (((c.headD 0).toUInt64 == 125) = decide (c.headD 0 = 125)) from same8 _ 125]; cases c <;> simp
                rw [hh]
                by_cases qb : br ∧ c.head? ≠ some 125
                · rw [if_pos (by simpa using qb), if_pos qb]; exact (by decide +kernel : Why 38654705664 (txt "only ${name}"))
                rw [if_neg (by simpa using qb), if_neg qb, copy_eq a _ x _ _ c _ hu' e al, var_code]
                have tc : Typed c := fun d hd => tu d (by rw [sp]; exact List.mem_append_right _ hd)
                have lc : c.length ≤ t.length := by have := congrArg List.length sp; simp at this; omega
                by_cases q2 : br
                · rw [if_pos q2]
                  have h125 : c.head? = some 125 := Decidable.byContradiction fun z => qb ⟨q2, z⟩
                  cases c with
                  | nil => simp at h125
                  | cons d c =>
                    have hr1 : r = 1 := UInt64.toNat_inj.1 (by simpa using r2 q2)
                    rw [hr1] at he ⊢; exact go (.var a) c _ he.next (tail_typed tc) (by simp at lc ⊢; omega) trivial
                · rw [if_neg q2, r3 q2]
                  rw [r3 q2] at he; exact go (.var a) c _ (he.of_eq (by simp)) tc lc trivial
            by_cases q2 : t.head? = some 123
            · simp only [q2, decide_true, if_true]
              have := name 1 True t.tail (by have := h1.tail q2 h; rwa [show i + 1 + 1 = i + 2 from by rw [UInt64.add_assoc]; rfl]) ty1.tail (by simp) (by decide) (by decide) (by intro; rfl) (by simp)
              simpa only [if_true] using this
            · simp only [q2, decide_false, Bool.false_eq_true, if_false]
              have := name 0 False t (by simpa using h1) ty1 (Nat.le_refl _) (by decide) (by decide) (by simp) (by simp)
              simpa only [if_false] using this
        · rw [if_neg (by simpa using q), if_neg q]
          have := go (.lit b true) t (i + 1) h1 ty1 (Nat.le_refl _) trivial
          simpa [put, pc, Piece.code] using this
      | plain =>
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, -⟩ := signs b
        rw [if_neg (by decide), if_neg (by decide)]
        rw [show ((b.toUInt64 == 32) = decide (b = 32)) from same8 b 32, show ((b.toUInt64 == 10) = decide (b = 10)) from same8 b 10, show ((b.toUInt64 == 59) = decide (b = 59)) from same8 b 59, show ((b.toUInt64 == 124) = decide (b = 124)) from same8 b 124, show ((b.toUInt64 == 38) = decide (b = 38)) from same8 b 38, show ((b.toUInt64 == 60) = decide (b = 60)) from same8 b 60, show ((b.toUInt64 == 39) = decide (b = 39)) from same8 b 39, show ((b.toUInt64 == 34) = decide (b = 34)) from same8 b 34, show ((b.toUInt64 == 36) = decide (b = 36)) from same8 b 36,
          show ((rd x (i + 1) == 124) = decide (t.head? = some 124)) from at1 h1 124 (by decide), show ((rd x (i + 1) == 38) = decide (t.head? = some 38)) from at1 h1 38 (by decide), show ((rd x (i + 1) == 60) = decide (t.head? = some 60)) from at1 h1 60 (by decide), shut_eq, Shell.lex]
        simp only [s1, s2, s3, s4, s5, s6, s7, decide_eq_true_eq]
        have op : ∀ (ts : List Tok) (t' : List UInt8) (j : UInt64) (o' : List UInt8), Rest x j t' → Typed t' → t'.length ≤ t.length → o' = o ++ (Shell.flush w).flatMap tc ++ ts.flatMap tc →
            Lexed o (lex n x j 0 0 0 o') (Shell.lex k .plain none t' >>= fun r => .ok (Shell.flush w ++ ts ++ r)) := by
          intro ts t' j o' hj ht hl' ho
          have := ih k .plain none t' x j o' hj ht (by omega) (by omega) (fun z => absurd rfl z)
          simp only [opn, List.append_nil] at this
          exact Lexed.op w ts (ho ▸ this)
        by_cases q : b = 32
        · rw [if_pos q, if_pos q]; exact op [] t _ _ h1 ty1 (Nat.le_refl _) (by simp)
        rw [if_neg q, if_neg q]
        by_cases q : b = 10
        · rw [if_pos q, if_pos q]; exact op [.line] t _ _ h1 ty1 (Nat.le_refl _) (by simp [put, tc])
        rw [if_neg q, if_neg q]
        by_cases q : b = 59
        · rw [if_pos q, if_pos q]; exact op [.semi] t _ _ h1 ty1 (Nat.le_refl _) (by simp [put, tc])
        rw [if_neg q, if_neg q]
        by_cases q : b = 124
        · rw [if_pos q, if_pos q]; subst q
          by_cases q1 : t.head? = some 124
          · rw [if_pos q1, if_pos q1]; exact op [.or] _ _ _ (h1.tail q1 h) ty1.tail (by simp) (by simp [put, tc])
          · rw [if_neg q1, if_neg q1]; exact op [.pipe] t _ _ h1 ty1 (Nat.le_refl _) (by simp [put, tc])
        rw [if_neg q, if_neg q]
        by_cases q : b = 38
        · rw [if_pos q, if_pos q]; subst q
          by_cases q1 : t.head? = some 38
          · rw [if_pos q1, if_pos q1]; exact op [.and] _ _ _ (h1.tail q1 h) ty1.tail (by simp) (by simp [put, tc])
          · rw [if_neg q1, if_neg q1]; exact (by decide +kernel : Why 17179869184 (txt "& is not known here"))
        rw [if_neg q, if_neg q]
        by_cases q : b = 60
        · rw [if_pos q, if_pos q]; subst q
          by_cases q1 : t.head? = some 60
          · rw [if_pos q1, if_pos q1]; exact (by decide +kernel : Why 21474836480 (txt "<< is not known here"))
          rw [if_neg q1, if_neg q1]
          have dd : (fl w == 1 && dig w == 1) = w.any digits := by cases w with | none => rfl | some v => simp only [fl, dig, Option.isSome_some, if_true, Option.any_some]; rcases Bool.eq_false_or_eq_true (digits v) with z | z <;> simp [z]
          rw [dd]; show Lexed _ _ (if w.any digits = true then Shell.said _ else _)
          by_cases q2 : w.any digits = true
          · rw [if_pos q2, if_pos q2]; exact (by decide +kernel : Why 25769803776 (txt "a number in front of < is not known here"))
          · rw [if_neg q2, if_neg q2]; exact op [.less] t _ _ h1 ty1 (Nat.le_refl _) (by simp [put, tc])
        rw [if_neg q, if_neg q]
        have zq : dig (some (w.getD [] ++ [Piece.quote])) = 0 := by simp [dig, digits_snoc]
        have oq : put (opened (fl w) (o ++ opn w)) 16 = o ++ opn (some (w.getD [] ++ [Piece.quote])) := opened_eq w o .quote
        by_cases q : b = 39
        · rw [if_pos q, if_pos q, oq]
          have := ih k .single _ t x (i + 1) o h1 ty1 (by omega) (by omega) (fun _ => ⟨rfl, zq⟩)
          rwa [zq] at this
        rw [if_neg q, if_neg q]
        by_cases q : b = 34
        · rw [if_pos q, if_pos q, oq]
          have := ih k .double _ t x (i + 1) o h1 ty1 (by omega) (by omega) (fun _ => ⟨rfl, zq⟩)
          rwa [zq] at this
        rw [if_neg q, if_neg q, plain_eq, digit_eq]
        by_cases q : Shell.plain b = true
        · rw [if_pos q, if_pos q]
          have := ih k .plain (some (w.getD [] ++ [.lit b false])) t x (i + 1) o h1 ty1 (by omega) (by omega) (fun z => absurd rfl z)
          have e1 : put (opened (fl w) (o ++ opn w)) (star b.toUInt64) = o ++ opn (some (w.getD [] ++ [.lit b false])) := by
            rw [← opened_eq w o, put, star_eq]; congr 1; simp only [pc, Piece.code]; split <;> simp_all; split <;> simp_all
          have e2 : (if (Shell.digit b && (fl w == 0 || dig w == 1)) = true then (1 : UInt64) else 0) = dig (some (w.getD [] ++ [.lit b false])) := by
            simp only [dig, Option.any_some, digits_snoc]; congr 1
            cases w with
            | none => simp [fl, digits]
            | some v => simp only [fl, Option.isSome_some, if_true, Option.any_some, Option.getD_some]; rcases Bool.eq_false_or_eq_true (digits v) with z | z <;> simp [z]
          rw [e1, e2]; exact this
        rw [if_neg q, if_neg q]
        by_cases q : b = 36
        · rw [if_pos q, if_pos q]; exact (by decide +kernel : Why 30064771072 (txt "$ only inside of \"..\""))
        · rw [if_neg q, if_neg q]; exact alone b (ty b (by simp))
end Parse
