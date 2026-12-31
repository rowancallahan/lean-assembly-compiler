-- SPDX-License-Identifier: GPL-2.0-only
import ShowKey
import CallPipe
/-! # nano/next/step.lean: the line that says what ran, made of the words as `call` has them -/
namespace Show
open Script (codeW fuel')
open Call (Big code fileCode code_cons)
open Prompt (quoted)
/-- a letter that needs no quotes -/
def Easy (b : UInt8) : Prop := Shell.letter b ∨ b ∈ txt "-./:,+=%@^"
instance (b) : Decidable (Easy b) := inferInstanceAs (Decidable (_ ∨ _))
theorem easy_eq : ∀ b : UInt8, ((97 ≤ b.toUInt64 && b.toUInt64 ≤ 122) || (48 ≤ b.toUInt64 && b.toUInt64 ≤ 57) || (65 ≤ b.toUInt64 && b.toUInt64 ≤ 90) || (43 ≤ b.toUInt64 && b.toUInt64 ≤ 47) || b.toUInt64 == 95 || b.toUInt64 == 58 || b.toUInt64 == 61 || b.toUInt64 == 37 || b.toUInt64 == 64 || b.toUInt64 == 94) = decide (Easy b) := allBytes (by decide +kernel)
theorem big_not {b : UInt8} (h : Script.big b) : (b.toUInt64 == 15) = false ∧ (b.toUInt64 == 11) = false ∧ (b.toUInt64 == 21) = false := by
  have e : ∀ c : UInt8, ¬ Script.big c → b ≠ c := fun c hc q => hc (q ▸ h)
  have a := e 15 (by unfold Script.big; decide); have b' := e 11 (by unfold Script.big; decide); have c := e 21 (by unfold Script.big; decide)
  refine ⟨?_, ?_, ?_⟩ <;> simp [eqn, a, b', c]
theorem bare_eq (w : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} {r : Text}, Seg x i e (w ++ 15 :: r) → Big w → w.length < n → (bare n x i == 1) = w.all (fun b => decide (Easy b)) := by
  induction w with
  | nil => intro n x i e r h _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨-, h2, -, -⟩ := Seg.cons h; rw [bare, h2]; rfl
  | cons b w ih =>
    intro n x i e r h hw hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    rw [bare, h2]; try dsimp only
    rw [(big_not (hw b (by simp))).1, if_neg (by simp), easy_eq, List.all_cons]
    by_cases q : Easy b
    · rw [if_pos (by simpa using q), ih n h3 (fun c hc => hw c (by simp [hc])) (by simpa using hn)]; simp [q]
    · rw [if_neg (by simpa using q)]; simp [q]
theorem quote_eq (w : Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} {r : Text}, Seg x i e (w ++ 15 :: r) → Big w → w.length < n → quote n x i = if 39 ∈ w then 34 else 39 := by
  induction w with
  | nil => intro n x i e r h _ hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨-, h2, -, -⟩ := Seg.cons h; rw [quote, h2]; rfl
  | cons b w ih =>
    intro n x i e r h hw hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    rw [quote, h2, (big_not (hw b (by simp))).1, if_neg (by simp)]
    by_cases q : b = 39
    · rw [q]; simp
    · rw [if_neg (by simp [eqn, q]), ih n h3 (fun c hc => hw c (by simp [hc])) (by simpa using hn)]; simp [Ne.symm q]
/-- the letters of a word -/
theorem letters_eq (w : Text) : ∀ (m : Nat) {x : List UInt8} {i e q : UInt64} {r o : Text}, Seg x i e (w ++ r) → Big w → q ≠ 0 → ∃ i', Seg x i' e r ∧ ran (m + w.length) x i e q 1 o = ran m x i' e q 1 (o ++ w) := by
  induction w with
  | nil => intro m x i e q r o h _ _; exact ⟨i, h, by simp⟩
  | cons b w ih =>
    intro m x i e q r o h hw hq
    have hi := h.pos (by simp); obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    obtain ⟨i', a, c⟩ := ih m (o := o ++ [b]) h3 (fun c hc => hw c (by simp [hc])) hq
    refine ⟨i', a, ?_⟩
    rw [List.length_cons, ← Nat.add_assoc, ran]; dsimp only
    rw [if_neg (by rw [UInt64.not_le]; exact hi), if_neg (by simpa using hq), h2, (big_not (hw b (by simp))).1, if_neg (by simp), put_eq, u8, c]; simp
/-- **a word**, in quotes if it needs them, behind a space if it is not the first one -/
theorem word_eq (w : Text) (m : Nat) {x : List UInt8} {i e f : UInt64} {r o : Text} (h : Seg x i e (w ++ 15 :: r)) (hw : Big w) : ∃ i', Seg x i' e r ∧ ran (m + (w.length + 2)) x i e 0 f o = ran m x i' e 0 1 ((if f = 0 then o else o ++ [32]) ++ quoted w) := by
  have hi := h.pos (by simp)
  have fu : w.length < len' x := by have := h.fuel; simp at this; omega
  -- the first byte
  obtain ⟨b, t, hb⟩ : ∃ b t, w ++ 15 :: r = b :: t := by cases w <;> exact ⟨_, _, rfl⟩
  have h2 : rd x i = b.toUInt64 := by rw [hb] at h; exact (Seg.cons h).2.1
  have n1 : (b.toUInt64 == 21) = false ∧ (b.toUInt64 == 11) = false ∧ (b.toUInt64 != 15) = decide (w ≠ []) := by
    cases w with
    | nil => cases hb; exact ⟨by decide, by decide, by decide⟩
    | cons c w => cases hb; have := big_not (hw b (by simp)); exact ⟨this.2.2, this.2.1, by simp [bne, this.1]⟩
  -- its quote
  obtain ⟨k, k0, k1, kq⟩ : ∃ k : UInt64, k ≠ 0 ∧ (if (b.toUInt64 != 15 && bare (len' x) x i == 1) = true then 1 else quote (len' x) x i) = k ∧ ∀ o : Text, (if (k == 1) = true then (if (k == 1) = true then o else put o k) ++ w else put ((if (k == 1) = true then o else put o k) ++ w) k) = o ++ quoted w := by
    rw [n1.2.2, bare_eq w _ h hw fu, quote_eq w _ h hw fu]
    have Q : quoted w = if w ≠ [] ∧ w.all (fun b => decide (Easy b)) = true then w else (if 39 ∈ w then [34] else [39]) ++ w ++ (if 39 ∈ w then [34] else [39]) := rfl
    rw [Q]
    by_cases c : w ≠ [] ∧ w.all (fun b => decide (Easy b)) = true
    · refine ⟨1, by decide, by rw [if_pos (by simpa using c)], fun o => ?_⟩
      rw [if_pos (by rfl), if_pos (by rfl), if_pos c]
    · rw [if_neg (by simpa using c)]
      by_cases s : 39 ∈ w
      · refine ⟨34, by decide, by rw [if_pos s], fun o => ?_⟩; rw [if_neg (by decide), if_neg (by decide), if_neg c, if_pos s]; simp [put]
      · refine ⟨39, by decide, by rw [if_neg s], fun o => ?_⟩; rw [if_neg (by decide), if_neg (by decide), if_neg c, if_neg s]; simp [put]
  obtain ⟨j, j1, j2⟩ := letters_eq w (m + 1) (o := if (k == 1) = true then (if f = 0 then o else o ++ [32]) else put (if f = 0 then o else o ++ [32]) k) h hw k0
  have hj := j1.pos (by simp); obtain ⟨-, h4, h5, -⟩ := Seg.cons j1
  refine ⟨j + 1, h5, ?_⟩
  rw [show m + (w.length + 2) = (m + 1 + w.length) + 1 by omega, ran]; dsimp only
  rw [if_neg (by rw [UInt64.not_le]; exact hi), if_pos (by rfl), h2, n1.1, if_neg (by simp), n1.2.1, if_neg (by simp), k1]
  rw [show (if (f == 0) = true then o else put o 32) = (if f = 0 then o else o ++ [32]) by simp only [beq_iff_eq]; rfl, j2, ran]; dsimp only
  rw [if_neg (by rw [UInt64.not_le]; exact hj), if_neg (by simpa using k0), h4, if_pos (by rfl)]
  have := kq (if f = 0 then o else o ++ [32]); rw [this]
theorem between (s a : Text) (l : List Text) : s.intercalate (a :: l) = a ++ (if l = [] then [] else s ++ s.intercalate l) := by
  cases l with | nil => simp [List.intercalate] | cons b l => rw [if_neg (by simp)]; simp [List.intercalate, List.intersperse]
def rounds (ws : List Text) : Nat := Shell.size ws + ws.length
theorem rounds_cons (w : Text) (ws : List Text) : rounds (w :: ws) = rounds ws + (w.length + 2) := by simp [rounds, Shell.size]; omega
/-- the words of a tool -/
theorem words_eq (ws : List Text) : ∀ (m : Nat) {x : List UInt8} {i e f : UInt64} {r o : Text}, Seg x i e (codeW ws ++ r) → (∀ w ∈ ws, Big w) → ws ≠ [] →
    ∃ i', Seg x i' e r ∧ ran (m + rounds ws) x i e 0 f o = ran m x i' e 0 1 ((if f = 0 then o else o ++ [32]) ++ [32].intercalate (ws.map quoted)) := by
  induction ws with
  | nil => intro m x i e f r o _ _ h; exact absurd rfl h
  | cons w ws ih =>
    intro m x i e f r o h hw _
    rw [Call.codeW_cons, List.append_assoc, List.cons_append] at h
    obtain ⟨i', a, c⟩ := word_eq w (m + rounds ws) (o := o) (f := f) h (hw w (by simp))
    rw [rounds_cons, ← Nat.add_assoc, c, List.map_cons, between]
    by_cases q : ws = []
    · subst q; exact ⟨i', a, by simp [rounds, Shell.size]⟩
    · obtain ⟨i2, a2, c2⟩ := ih m (f := 1) (o := (if f = 0 then o else o ++ [32]) ++ quoted w) a (fun u hu => hw u (by simp [hu])) q
      exact ⟨i2, a2, by rw [c2, if_neg (show ¬ (1 : UInt64) = 0 by decide), if_neg (show ¬ ws.map quoted = [] by simpa using q)]; simp⟩
def toolText : List Text × Option Text → Text := fun (ws, f) => [32].intercalate (ws.map quoted) ++ (f.map fun f => txt " < " ++ quoted f).getD []
def fileRounds : Option Text → Nat | none => 0 | some g => g.length + 3
def roundsL : List (List Text × Option Text) → Nat | [] => 0 | (ws, f) :: l => roundsL l + (fileRounds f + rounds ws + 1)
/-- what `ran` can read: a tool has a name, and no word has a sign in it -/
def Plain' (l : List (List Text × Option Text)) : Prop := ∀ t ∈ l, t.1 ≠ [] ∧ (∀ w ∈ t.1, Big w) ∧ ∀ g, t.2 = some g → Big g
/-- **all tools of the pipeline** -/
theorem tools_eq (l : List (List Text × Option Text)) : ∀ (m : Nat) {x : List UInt8} {i e f : UInt64} {o : Text}, Seg x i e (code l) → Plain' l →
    ran (m + roundsL l) x i e 0 f o = o ++ (if f = 0 ∨ l = [] then [] else txt " | ") ++ (txt " | ").intercalate (l.map toolText) := by
  induction l with
  | nil => intro m x i e f o h _
           have : e ≤ i := by rw [← Seg.nil_eq h]; exact UInt64.le_refl _
           rw [show (txt " | ").intercalate (([] : List (List Text × Option Text)).map toolText) = [] by simp [List.intercalate]]
           cases m with | zero => simp [roundsL, ran] | succ m => simp [roundsL, ran, this]
  | cons t l ih =>
    intro m x i e f o h hp; obtain ⟨ws, g⟩ := t
    obtain ⟨p1, p2, p3⟩ := hp (ws, g) (by simp)
    rw [code_cons] at h
    have hi := h.pos (by simp); obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    obtain ⟨j, j1, j2⟩ := words_eq ws (m + roundsL l + fileRounds g) (f := 0) (o := if f = 0 then o else o ++ txt " | ") h3 p2 p1
    have s1 : ran (m + roundsL ((ws, g) :: l)) x i e 0 f o = ran (m + roundsL l + fileRounds g) x j e 0 1 ((if f = 0 then o else o ++ txt " | ") ++ [32].intercalate (ws.map quoted)) := by
      rw [show m + roundsL ((ws, g) :: l) = (m + roundsL l + fileRounds g + rounds ws) + 1 by simp only [roundsL]; omega, ran]; dsimp only
      rw [if_neg (by rw [UInt64.not_le]; exact hi), if_pos (by rfl), h2, if_pos (by decide), show (if (f == 0) = true then o else puts o " | ") = (if f = 0 then o else o ++ txt " | ") by simp only [beq_iff_eq]; rfl, j2, if_pos rfl]
    have q : ∀ o' : Text, o' ++ (if (1 : UInt64) = 0 ∨ l = [] then [] else txt " | ") ++ (txt " | ").intercalate (l.map toolText) = o' ++ (if l.map toolText = [] then [] else txt " | " ++ (txt " | ").intercalate (l.map toolText)) := fun o' => by
      by_cases z : l = []
      · subst z; simp [List.intercalate]
      · rw [if_neg (by simp [z]), if_neg (by simpa using z)]; simp
    have fin : ∀ o' : Text, o ++ (if f = 0 ∨ (ws, g) :: l = [] then [] else txt " | ") ++ (txt " | ").intercalate (((ws, g) :: l).map toolText) = (if f = 0 then o else o ++ txt " | ") ++ (toolText (ws, g) ++ (if l.map toolText = [] then [] else txt " | " ++ (txt " | ").intercalate (l.map toolText))) := fun _ => by
      rw [List.map_cons, between]; by_cases z : f = 0 <;> simp [z]
    rw [s1, fin []]
    cases g with
    | none =>
      have j1 : Seg x j e (code l) := j1
      dsimp only [fileRounds]; rw [Nat.add_zero, ih m j1 (fun t ht => hp t (by simp [ht])), q]; unfold toolText; simp
    | some g =>
      have j1 : Seg x j e (11 :: (g ++ 15 :: code l)) := j1.of_eq (by simp [fileCode])
      have hj := j1.pos (by simp); obtain ⟨-, j3, j4, -⟩ := Seg.cons j1
      obtain ⟨u, u1, u2⟩ := word_eq g (m + roundsL l) (f := 0) (o := (if f = 0 then o else o ++ txt " | ") ++ [32].intercalate (ws.map quoted) ++ txt " < ") j4 (p3 g rfl)
      dsimp only [fileRounds]
      rw [show m + roundsL l + (g.length + 3) = (m + roundsL l + (g.length + 2)) + 1 by omega, ran]; dsimp only
      rw [if_neg (by rw [UInt64.not_le]; exact hj), if_pos (by rfl), j3, if_neg (by decide), if_pos (by decide), show ∀ o, puts o " < " = o ++ txt " < " from fun _ => rfl, u2, if_pos rfl, ih m u1 (fun t ht => hp t (by simp [ht])), q]; unfold toolText; simp
theorem rounds_le (l : List (List Text × Option Text)) : roundsL l ≤ 2 * (code l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
    obtain ⟨ws, g⟩ := t; have := Call.size_ge ws
    rw [code_cons]; simp only [roundsL, rounds, List.length_cons, List.length_append, Call.codeW_len, fileCode]
    cases g with | none => simp [fileRounds]; omega | some g => simp [fileRounds]; omega
/-- **the line above an output** says what the specification says, but for the status -/
theorem ran_eq (l : List (List Text × Option Text)) {x : List UInt8} {i e : UInt64} (h : Seg x i e (code l)) (hp : Plain' l) (hl : (code l).length ≤ 60000) : ran 262144 x i e 0 0 [] = (txt " | ").intercalate (l.map toolText) := by
  have := rounds_le l
  rw [show 262144 = (262144 - roundsL l) + roundsL l by omega, tools_eq l _ h hp]; simp
end Show
