-- SPDX-License-Identifier: GPL-2.0-only
import ParseGo
/-! # nano/parse.lean, fifth part: the checks of the tape: tools, names, stars -/
namespace Parse
open Shell (Piece Word Tok Res Simple Cmd)
/-- like `Rest`, but the place may be behind the end -/
def At (x : List UInt8) (i : UInt64) (s : List UInt8) : Prop := x.length < 2 ^ 32 ∧ i.toNat < 2 ^ 33 ∧ x.drop i.toNat = s
theorem Rest.at {x i s} (h : Rest x i s) : At x i s := ⟨h.1, by have := h.1; have := h.2.1; omega, h.2.2⟩
theorem At.head {x i s} (h : At x i s) : rd x i = (s.headD 0).toUInt64 := by
  unfold rd; congr 1; have := congrArg List.head? h.2.2
  rw [List.head?_drop] at this; rw [List.getD_eq_getElem?_getD, this]; cases s <;> rfl
theorem At.next {x i b s} (h : At x i (b :: s)) : At x (i + 1) s := by
  have l := congrArg List.length h.2.2; simp at l; have := h.1
  have e := add i 1 (by simp; omega)
  exact ⟨h.1, by rw [e]; simp; omega, by rw [e, show (1 : UInt64).toNat = 1 from rfl, ← List.drop_drop, h.2.2]; rfl⟩
/-! ## Names in a row -/
def names (l : List (List UInt8)) : List UInt8 := l.flatMap (· ++ [0]) ++ [0]
def NameOk (a : List UInt8) : Prop := a ≠ [] ∧ ∀ b ∈ a, 32 ≤ b
theorem same_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (t : List UInt8) (p : UInt64) (z : UInt8) (u s : List UInt8), z ≠ 0 → (∀ b ∈ a, 32 ≤ b) → Rest x i (a ++ 0 :: u) → At t p s → a.length < n →
    (same n x i t p z.toUInt64 == 1) = (a ++ [z]).isPrefixOf s := by
  induction a with
  | nil =>
    intro n x i t p z u s hz _ h h' hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [same, h.head, if_pos (by rfl), h'.head, same8]
    cases s with
    | nil => simp [Ne.symm hz]
    | cons c s => rw [List.headD_cons]; by_cases q : c = z
                  · simp [q, List.isPrefixOf]
                  · simp [q, Ne.symm q, List.isPrefixOf]
  | cons b a ih =>
    intro n x i t p z u s hz ha h h' hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have b0 : b ≠ 0 := (big_ne b (.inl (ha b (by simp)))).2.2
    rw [same, h.head, List.cons_append, List.headD_cons, show ((b.toUInt64 == 0) = decide (b = 0)) from same8 b 0, if_neg (by simp [b0]), h'.head, same8]
    cases s with
    | nil => simp [b0]
    | cons c s =>
      rw [List.headD_cons, List.cons_append, List.isPrefixOf]
      by_cases q : b = c
      · rw [if_pos (by simp [q]), ih n x (i + 1) t (p + 1) z u s hz (fun b hb => ha b (by simp [hb])) h.next h'.next (by simpa using hn)]; simp [q]
      · rw [if_neg (by simp [q])]; simp [q]
theorem zero_eq (a : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (u : List UInt8), (∀ b ∈ a, 32 ≤ b) → Rest x i (a ++ 0 :: u) → a.length < n → Rest x (zero n x i) u := by
  induction a with
  | nil => intro n x i u _ h hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
           rw [zero, h.head, if_pos (by rfl)]; exact h.next
  | cons b a ih =>
    intro n x i u ha h hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have b0 : b ≠ 0 := (big_ne b (.inl (ha b (by simp)))).2.2
    rw [zero, h.head, List.cons_append, List.headD_cons, show ((b.toUInt64 == 0) = decide (b = 0)) from same8 b 0, if_neg (by simp [b0])]
    exact ih n x (i + 1) u (fun b hb => ha b (by simp [hb])) h.next (by simpa using hn)
theorem names_cons (a l) : names (a :: l) = a ++ 0 :: names l := by simp [names]
theorem names_len (l) : l.length < (names l).length := by
  induction l with | nil => simp [names] | cons a l ih => rw [names_cons]; simp; omega
theorem name_front {a : List UInt8} {u} (h : NameOk a) : ((a ++ u).headD 0 == 0) = false := by
  cases a with | nil => exact absurd rfl h.1 | cons b a => have := (big_ne b (.inl (h.2 b (by simp)))).2.2; simp [this]
theorem known_eq (l : List (List UInt8)) : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (t : List UInt8) (p : UInt64) (z : UInt8) (u s : List UInt8), z ≠ 0 → (∀ a ∈ l, NameOk a) → Rest x i (names l ++ u) → At t p s → l.length < n →
    (known n x i t p z.toUInt64 == 1) = l.any fun a => (a ++ [z]).isPrefixOf s := by
  induction l with
  | nil => intro n x i t p z u s _ _ h _ hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
           rw [known, h.head, if_pos (by rfl)]; rfl
  | cons a l ih =>
    intro n x i t p z u s hz ha h h' hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [names_cons, List.append_assoc] at h
    have na := ha a (by simp); have f := h.fuel; simp only [List.length_append, List.length_cons, List.cons_append] at f
    have hd : (rd x i == 0) = false := by rw [h.head, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, same8]; exact name_front na
    have S := same_eq a (len' x) x i t p z _ s hz na.2 h h' (by omega)
    rw [known, if_neg (by simp [hd]), S, List.any_cons]
    split
    · rename_i q; simp [q]
    · rename_i q; rw [ih n x _ t p z u s hz (fun a hb => ha a (by simp [hb])) (zero_eq a _ x i _ na.2 h (by omega)) h' (by simpa using hn)]; simp [q]
theorem ends_eq (l : List (List UInt8)) : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (u : List UInt8), (∀ a ∈ l, NameOk a) → Rest x i (names l ++ u) → l.length < n → Rest x (ends n x i) u := by
  induction l with
  | nil => intro n x i u _ h hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
           rw [ends, h.head, if_pos (by rfl)]; exact h.next
  | cons a l ih =>
    intro n x i u ha h hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [names_cons, List.append_assoc] at h
    have na := ha a (by simp); have f := h.fuel; simp only [List.length_append, List.length_cons, List.cons_append] at f
    have hd : (rd x i == 0) = false := by rw [h.head, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, same8]; exact name_front na
    rw [ends, if_neg (by simp [hd])]
    exact ih n x _ u (fun a hb => ha a (by simp [hb])) (zero_eq a _ x i _ na.2 h (by omega)) (by simpa using hn)
/-! ## The same checks on the list -/
def toolsL (kn : List UInt8 → Bool) : List UInt8 → Bool | [] => true | b :: r => (b ≠ 21 || kn (r.drop 1)) && toolsL kn r
def al : List UInt8 → List UInt8 → Bool | b :: r, c :: s => b = c && (b = 4 || al r s) | _, _ => false
def givesL (s : List UInt8) : List UInt8 → Bool | [] => false | b :: r => ((b = 23 || b = 30) && al r s) || givesL s r
def varsL (ok : List UInt8 → Bool) : List UInt8 → Bool | [] => true | b :: r => (b ≠ 3 || ok r) && varsL ok r
def starsL : Bool → List UInt8 → Bool
  | _, [] => true
  | s, b :: r => if b = 15 then starsL false r else if b = 1 ∨ b = 2 then starsL true r else if s = true ∧ (b = 47 ∨ b = 3 ∨ b = 5) then false else starsL s r
theorem tools_eq (r : List UInt8) (kn) : ∀ (n : Nat) (x t : List UInt8) (p : UInt64), Rest t p r → r.length ≤ n → (∀ q s, At t q s → (known (len' x) x 0 t q 15 == 1) = kn s) → (tools n x t p == 0) = !toolsL kn r := by
  induction r with
  | nil => intro n x t p h _ _; cases n with
           | zero => rfl
           | succ n => rw [tools, if_neg (fun z => absurd rfl (h.lt.1 z))]; rfl
  | cons b r ih =>
    intro n x t p h hn K; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have a2 : At t (p + 2) (r.drop 1) := by
      have s := h.size; have := h.1; simp at s
      have e := add p 2 (by simp; omega)
      exact ⟨h.1, by rw [e]; simp; omega, by rw [e, show (2 : UInt64).toNat = 1 + 1 from rfl, ← List.drop_drop, ← List.drop_drop, h.2.2]; rfl⟩
    have K1 := K _ _ a2
    have z : (known (len' x) x 0 t (p + 2) 15 == 0) = !kn (r.drop 1) := by
      rw [← K1]; have : ∀ n i, known n x i t (p + 2) 15 = 0 ∨ known n x i t (p + 2) 15 = 1 := by
        intro n; induction n with
        | zero => intro i; exact .inl rfl
        | succ n ih => intro i; rw [known]; split; exact .inl rfl; split; exact .inr rfl; exact ih _
      rcases this (len' x) 0 with w | w <;> rw [w] <;> rfl
    rw [tools, if_pos (h.lt.2 (by simp)), h.head, List.headD_cons, show ((b.toUInt64 == 21) = decide (b = 21)) from same8 b 21, z, toolsL]
    split
    · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at q; rw [q.2]; simp [q.1]
    · rename_i q; rw [ih n x t (p + 1) h.next (by simpa using hn) K]
      by_cases q1 : b = 21
      · cases q2 : kn (r.drop 1) with
        | true => simp
        | false => exact absurd (by rw [q2, q1]; rfl) q
      · simp [q1]
theorem alike0 (n : Nat) : ∀ (t : List UInt8) (i p : UInt64) (s : List UInt8), t.length ≤ i.toNat → i.toNat + n < 2 ^ 34 → alike n t i p = 0 := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t i p s h hn
    have e : rd t i = 0 := by unfold rd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
    rw [alike, e]; split
    · rw [if_neg (by decide)]; exact ih t _ _ s (by rw [add i 1 (by simp; omega)]; omega) (by rw [add i 1 (by simp; omega)]; simp; omega)
    · rfl
theorem alike1 (r : List UInt8) : ∀ (n : Nat) (t : List UInt8) (i p : UInt64), Rest t i r → t.length ≤ p.toNat → p.toNat + n < 2 ^ 34 → i.toNat + n < 2 ^ 34 → alike n t i p = 0 := by
  induction r with
  | nil => intro n t i p h _ _ hi; exact alike0 n t i p [] (by have := h.size; simp at this; omega) hi
  | cons b r ih =>
    intro n t i p h hp hn hi; cases n with
    | zero => rfl
    | succ n =>
      have e : rd t p = 0 := by unfold rd; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]; rfl
      rw [alike, e]; split
      · rename_i q; rw [eq_of_beq q, if_neg (by decide)]
        exact ih n t _ _ h.next (by rw [add p 1 (by simp; omega)]; omega) (by rw [add p 1 (by simp; omega)]; simp; omega) (by rw [add i 1 (by simp; omega)]; simp; omega)
      · rfl
theorem alike_eq (r : List UInt8) : ∀ (n : Nat) (t : List UInt8) (i p : UInt64) (s : List UInt8), Rest t i r → Rest t p s → r.length ≤ n → n < 2 ^ 32 → (alike n t i p == 1) = al r s := by
  induction r with
  | nil => intro n t i p s h h' hn hb; rw [alike0 n t i p s (by have := h.size; simp at this; omega) (by have := h.size; have := h.1; omega)]; rfl
  | cons b r ih =>
    intro n t i p s h h' hn hb
    have hx := h.1; have s1 := h.size; have s2 := h'.size
    cases s with
    | nil => rw [alike1 (b :: r) n t i p h (by simp at s2; omega) (by omega) (by omega)]; rfl
    | cons c s =>
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
      rw [alike, h.head, h'.head, List.headD_cons, List.headD_cons, same8, show ((b.toUInt64 == 4) = decide (b = 4)) from same8 b 4, al]
      by_cases q : b = c
      · subst q; rw [if_pos (by simp)]; by_cases q1 : b = 4
        · rw [if_pos (by simp [q1])]; simp [q1]
        · rw [if_neg (by simp [q1]), ih n t _ _ s h.next h'.next (by simpa using hn) (by omega)]; simp [q1]
      · rw [if_neg (by simp [q])]; simp [q]
theorem alike01 (n) : ∀ t i p, alike n t i p = 0 ∨ alike n t i p = 1 := by
  induction n with
  | zero => intros; exact .inl rfl
  | succ n ih => intro t i p; rw [alike]; split; split; exact .inr rfl; exact ih _ _ _; exact .inl rfl
theorem gives_eq (r : List UInt8) : ∀ (n : Nat) (t : List UInt8) (i p : UInt64) (s : List UInt8), Rest t i r → Rest t p s → r.length ≤ n → (gives n t i p == 0) = !givesL s r := by
  induction r with
  | nil => intro n t i p s h _ _; cases n with
           | zero => rfl
           | succ n => rw [gives, if_neg (fun z => absurd rfl (h.lt.1 z))]; rfl
  | cons b r ih =>
    intro n t i p s h h' hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have L : len' t < 2 ^ 32 := by have := h.1; unfold len'; omega
    rw [gives, if_pos (h.lt.2 (by simp)), h.head, List.headD_cons, show ((b.toUInt64 == 23) = decide (b = 23)) from same8 b 23, show ((b.toUInt64 == 30) = decide (b = 30)) from same8 b 30,
      alike_eq r _ t (i + 1) p s h.next h' h.next.fuel L, givesL]
    split
    · rename_i q; rw [q]; rfl
    · rename_i q; rw [ih n t _ p s h.next h' (by simpa using hn)]; simp only [Bool.not_eq_true] at q; rw [q]; rfl
theorem vars_eq (r : List UInt8) (ok) (x : List UInt8) (i : UInt64) : ∀ (n : Nat) (t : List UInt8) (p : UInt64), Rest t p r → r.length ≤ n →
    (∀ q s, Rest t q s → (known (len' x) x i t q 4 == 0 && gives (len' t) t 0 q == 0) = !ok s) → (vars n x i t p == 0) = !varsL ok r := by
  induction r with
  | nil => intro n t p h _ _; cases n with
           | zero => rfl
           | succ n => rw [vars, if_neg (fun z => absurd rfl (h.lt.1 z))]; rfl
  | cons b r ih =>
    intro n t p h hn K; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [vars, if_pos (h.lt.2 (by simp)), h.head, List.headD_cons, show ((b.toUInt64 == 3) = decide (b = 3)) from same8 b 3, Bool.and_assoc, K _ _ h.next, varsL]
    split
    · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at q; rw [q.2]; simp [q.1]
    · rename_i q; rw [ih n t (p + 1) h.next (by simpa using hn) K]
      by_cases q1 : b = 3
      · cases q2 : ok r with
        | true => simp
        | false => simp [q1, q2] at q
      · simp [q1]
theorem stars_eq (r : List UInt8) : ∀ (n : Nat) (t : List UInt8) (p : UInt64) (s : Bool), Rest t p r → r.length ≤ n → (stars n t p (if s then 1 else 0) == 0) = !starsL s r := by
  induction r with
  | nil => intro n t p s h _; cases n with
           | zero => cases s <;> rfl
           | succ n => rw [stars, if_neg (fun z => absurd rfl (h.lt.1 z)), starsL]; rfl
  | cons b r ih =>
    intro n t p s h hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hn : r.length ≤ n := by simpa using hn
    rw [stars, if_pos (h.lt.2 (by simp)), h.head]; dsimp only [List.headD_cons]
    rw [show ((b.toUInt64 == 15) = decide (b = 15)) from same8 b 15, show ((b.toUInt64 == 1) = decide (b = 1)) from same8 b 1, show ((b.toUInt64 == 2) = decide (b = 2)) from same8 b 2, show ((b.toUInt64 == 47) = decide (b = 47)) from same8 b 47, show ((b.toUInt64 == 3) = decide (b = 3)) from same8 b 3, show ((b.toUInt64 == 5) = decide (b = 5)) from same8 b 5, starsL]
    by_cases q : b = 15
    · rw [if_pos (by simp [q]), if_pos q]; exact ih n t _ false h.next hn
    rw [if_neg (by simp [q]), if_neg q]
    by_cases q : b = 1 ∨ b = 2
    · rw [if_pos (by simpa using q), if_pos q]; exact ih n t _ true h.next hn
    rw [if_neg (by simpa using q), if_neg q]
    by_cases q : s = true ∧ (b = 47 ∨ b = 3 ∨ b = 5)
    · rw [if_pos q, if_pos (by rw [q.1]; simpa [or_assoc] using q.2)]; rfl
    · rw [if_neg q, if_neg (by cases s with | false => simp | true => simpa [or_assoc] using q)]; exact ih n t _ s h.next hn
/-! ## The tape of a command under these checks -/
theorem tools_skip (kn) (a : List UInt8) (h : 21 ∉ a) (r) : toolsL kn (a ++ r) = toolsL kn r := by
  induction a with | nil => rfl | cons b a ih => simp only [List.mem_cons, not_or] at h; rw [List.cons_append, toolsL, ih h.2]; simp [Ne.symm h.1]
theorem vars_skip (ok) (a : List UInt8) (h : 3 ∉ a) (r) : varsL ok (a ++ r) = varsL ok r := by
  induction a with | nil => rfl | cons b a ih => simp only [List.mem_cons, not_or] at h; rw [List.cons_append, varsL, ih h.2]; simp [Ne.symm h.1]
theorem gives_skip (s) (a : List UInt8) (h : 23 ∉ a) (h' : 30 ∉ a) (r) : givesL s (a ++ r) = givesL s r := by
  induction a with | nil => rfl | cons b a ih => simp only [List.mem_cons, not_or] at h h'; rw [List.cons_append, givesL, ih h.2 h'.2]; simp [Ne.symm h.1, Ne.symm h'.1]
theorem name_not {x : List UInt8} (h : Shell.isName x = true) (b : UInt8) (hb : ¬ 32 ≤ b) : b ∉ x := fun q => hb (name_all h b q).1
/-- which bytes stand in the letters of a word -/
theorem code_mem {p} (h : Ok p) (b : UInt8) (hb : b ∈ p.code) : 32 ≤ b ∨ b = 10 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by
  cases p with
  | quote => cases hb
  | status => simp [Piece.code] at hb; simp [hb]
  | var x => simp only [Piece.code, List.mem_cons, List.mem_append, List.cons_append] at hb
             rcases hb with hb | hb | hb | hb; simp [hb]; exact .inl (name_all h b hb).1; simp [hb]; cases hb
  | lit c q =>
    cases q with
    | true => simp only [Piece.code, if_true, List.mem_singleton] at hb; subst hb; rcases h with h | h <;> simp [h]
    | false => have c32 := plain1 c h
               simp only [Piece.code, Bool.false_eq_true, if_false] at hb; split at hb; simp at hb; simp [hb]; split at hb; simp at hb; simp [hb]; simp at hb; subst hb; exact .inl c32
theorem no5 {b : UInt8} (h1 : ¬ 32 ≤ b) (h2 : b ≠ 10 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5) (h : 32 ≤ b ∨ b = 10 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) : False := by
  obtain ⟨a, b, c, d, e, f⟩ := h2; rcases h with z | z | z | z | z | z | z <;> contradiction
theorem word_not {w} (h : OkW w) (b : UInt8) (h1 : ¬ 32 ≤ b) (h2 : b ≠ 10 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5) (h3 : b ≠ 12 ∧ b ≠ 15) : b ∉ Shell.wordCode w := by
  simp only [Shell.wordCode, List.mem_cons, List.mem_append, List.mem_flatMap, List.cons_append, not_or, List.not_mem_nil, not_false_eq_true, and_true]
  exact ⟨h3.1, fun ⟨p, hp, hb⟩ => no5 h1 h2 (code_mem (h p hp) b hb), h3.2⟩
theorem flat_not {w} (h : OkW w) (b : UInt8) (h1 : ¬ 32 ≤ b) (h2 : b ≠ 10 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5) (h3 : b ≠ 12 ∧ b ≠ 15) : b ∉ Shell.flatCode w := by
  have fp : ∀ p, Ok p → b ∈ flatPiece p → False := by
    intro p hp hb; cases p with
    | lit c q => simp only [flatPiece, List.mem_singleton] at hb; subst hb; cases q with
      | true => rcases hp with hp | hp; exact h1 hp; exact h2.1 hp
      | false => exact h1 (plain1 b hp)
    | _ => exact no5 h1 h2 (code_mem hp b hb)
  rw [flat_code]; simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.cons_append, not_or, List.not_mem_nil, not_false_eq_true, and_true]
  exact ⟨h3.1, fun ⟨p, hp, hb⟩ => fp p (h p hp) hb, h3.2⟩
theorem words_not {l : List Word} (h : ∀ w ∈ l, OkW w) (b : UInt8) (h1 : ¬ 32 ≤ b) (h2 : b ≠ 10 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5) (h3 : b ≠ 12 ∧ b ≠ 15) : b ∉ l.flatMap Shell.wordCode := by
  simp only [List.mem_flatMap, not_exists, not_and]; exact fun w hw => word_not (h w hw) b h1 h2 h3
/-! ### Tools -/
def ToolOk (a : List UInt8) : Prop := a ≠ [] ∧ ∀ b ∈ a, Shell.letter b = true
theorem letter32 : ∀ b : UInt8, Shell.letter b = true → 32 ≤ b ∧ b ≠ 42 ∧ b ≠ 63 := allBytes (by decide +kernel)
theorem ToolOk.name {a} (h : ToolOk a) : NameOk a := ⟨h.1, fun b hb => (letter32 b (h.2 b hb)).1⟩
def asL : Piece → Option (Option UInt8) | .quote => none | .lit b _ => some (some b) | _ => some none
def isNamed (tools : List (List UInt8)) (w : Word) : Bool := tools.any fun n => w.filterMap asL = n.map some
theorem named_word (a : List UInt8) (ha : ∀ b ∈ a, Shell.letter b = true) (r : List UInt8) (w : Word) : OkW w →
    ((a ++ [15]).isPrefixOf (w.flatMap Piece.code ++ 15 :: r) = true ↔ w.filterMap asL = a.map some) := by
  induction w generalizing a with
  | nil => intro _; cases a with
           | nil => simp [List.isPrefixOf]
           | cons b a => have := letter32 b (ha b (by simp)); have : b ≠ 15 := by rintro rfl; simp at this
                         simp [List.isPrefixOf, this]
  | cons p w ih =>
    intro h; have hp := h p (by simp); have hw : OkW w := fun q hq => h q (by simp [hq])
    have other : ∀ (c : UInt8) (u : List UInt8), Shell.letter c = false → c ≠ 15 → ¬ (a ++ [15]).isPrefixOf (c :: u) = true := by
      intro c u hc h15; cases a with
      | nil => simp [List.isPrefixOf, Ne.symm h15]
      | cons b a => have : b ≠ c := by rintro rfl; rw [ha b (by simp)] at hc; cases hc
                    simp [List.isPrefixOf, this]
    have one : ∀ (c : UInt8), c ≠ 15 → ((a ++ [15]).isPrefixOf (c :: (w.flatMap Piece.code ++ 15 :: r)) = true ↔ some c :: w.filterMap asL = a.map some) := by
      intro c hc; cases a with
      | nil => simp [List.isPrefixOf, Ne.symm hc]
      | cons b a =>
        rw [List.cons_append, List.isPrefixOf, Bool.and_eq_true, ih a (fun b hb => ha b (by simp [hb])) hw, List.map_cons, List.cons.injEq, beq_iff_eq, Option.some.injEq]
        exact ⟨fun z => ⟨z.1.symm, z.2⟩, fun z => ⟨z.1.symm, z.2⟩⟩
    have none' : ∀ l, ¬ (none :: l : List (Option UInt8)) = a.map some := by intro l; cases a <;> simp
    cases p with
    | quote => exact ih a ha hw
    | status => exact ⟨fun z => absurd z (other 5 _ (by decide) (by decide)), fun z => absurd z (none' _)⟩
    | var x => exact ⟨fun z => absurd z (other 3 _ (by decide) (by decide)), fun z => absurd z (none' _)⟩
    | lit c q =>
      show (_ ↔ some c :: w.filterMap asL = a.map some)
      rw [List.flatMap_cons, List.append_assoc]
      cases q with
      | true => exact one c (big_ne c hp).1
      | false =>
        have c32 := plain1 c hp
        have ns : c = 42 ∨ c = 63 → ¬ some c :: w.filterMap asL = a.map some := by
          intro z e; cases a with
          | nil => cases e
          | cons b a => simp at e; have := letter32 b (ha b (by simp)); rw [← e.1] at this; rcases z with z | z; exact this.2.1 z; exact this.2.2 z
        simp only [Piece.code, Bool.false_eq_true, if_false]
        split
        · rename_i q; exact ⟨fun z => absurd z (other 1 _ (by decide) (by decide)), fun z => absurd z (ns (.inl q))⟩
        split
        · rename_i q; exact ⟨fun z => absurd z (other 2 _ (by decide) (by decide)), fun z => absurd z (ns (.inr q))⟩
        · exact one c (big_ne c (.inl c32)).1
/-- does a tool with this name stand here? -/
def knT (tools : List (List UInt8)) (s : List UInt8) : Bool := tools.any fun n => (n ++ [15]).isPrefixOf s
theorem knT_eq {tools} (ht : ∀ a ∈ tools, ToolOk a) {w} (h : OkW w) (r) : knT tools (w.flatMap Piece.code ++ 15 :: r) = isNamed tools w := by
  unfold knT isNamed; induction tools with
  | nil => rfl
  | cons a l ih => rw [List.any_cons, List.any_cons, ih fun a ha => ht a (by simp [ha]), Bool.eq_iff_iff.2 ((named_word a (ht a (by simp)).2 r w h).trans decide_eq_true_iff.symm)]
theorem tools_simple {tools} (ht : ∀ a ∈ tools, ToolOk a) {c : Simple} (h : FineS c) (r) : toolsL (knT tools) (c.code ++ r) = ((c.words.head?.toList).all (isNamed tools) && toolsL (knT tools) r) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil h2
  have fin : ∀ r, toolsL (knT tools) (ws.flatMap Shell.wordCode ++ ((match c.file with | none => [] | some f => 11 :: Shell.wordCode f) ++ r)) = toolsL (knT tools) r := by
    intro r; rw [tools_skip _ _ (words_not (fun x hx => h1 x (by rw [hw]; simp [hx])) 21 (by decide) (by decide) (by decide)), tools_skip]
    cases hf : c.file with
    | none => simp
    | some f => simp only [List.mem_cons, not_or]; exact ⟨by decide, word_not (h3 f hf).1 21 (by decide) (by decide) (by decide)⟩
  have ow := h1 w (by rw [hw]; simp)
  have e : c.code ++ r = 21 :: (Shell.wordCode w ++ (ws.flatMap Shell.wordCode ++ ((match c.file with | none => [] | some f => 11 :: Shell.wordCode f) ++ r))) := by rw [Simple.code, hw]; cases c.file <;> simp
  rw [e, toolsL, tools_skip _ _ (word_not ow 21 (by decide) (by decide) (by decide)), fin, hw]
  rw [show (Shell.wordCode w ++ (ws.flatMap Shell.wordCode ++ ((match c.file with | none => [] | some f => 11 :: Shell.wordCode f) ++ r))).drop 1 = w.flatMap Piece.code ++ 15 :: (ws.flatMap Shell.wordCode ++ ((match c.file with | none => [] | some f => 11 :: Shell.wordCode f) ++ r)) by simp [Shell.wordCode], knT_eq ht ow]
  simp
theorem tools_code {tools} (ht : ∀ a ∈ tools, ToolOk a) (c : Cmd) : ∀ r, FineC c → toolsL (knT tools) (c.code ++ r) = (c.tools.all (isNamed tools) && toolsL (knT tools) r) := by
  have s1 : ∀ (b : UInt8) r, b ≠ 21 → toolsL (knT tools) (b :: r) = toolsL (knT tools) r := fun b r h => tools_skip _ [b] (by simpa using Ne.symm h) r
  induction c with
  | pipe l =>
    intro r h; replace h := h.2; simp only [Cmd.code, Cmd.tools, List.append_assoc]
    induction l with
    | nil => simpa using s1 22 r (by decide)
    | cons c l ih => rw [List.flatMap_cons, List.append_assoc, tools_simple ht (h c (by simp)), ih fun x hx => h x (by simp [hx]), List.filterMap_cons]
                     cases c.words <;> simp [Bool.and_assoc]
  | set x w =>
    intro r h; rw [Cmd.code, tools_skip]; rfl
    simp only [List.mem_cons, List.mem_append, List.cons_append, not_or]
    exact ⟨by decide, name_not h.1 21 (by decide), by decide, flat_not h.2 21 (by decide) (by decide) (by decide)⟩
  | then' a b ha hb => intro r h; simp only [Cmd.code, Cmd.tools, List.append_assoc, List.all_append]; rw [ha _ h.1, hb _ h.2, Bool.and_assoc]
  | and a b ha hb | or a b ha hb => intro r h; simp only [Cmd.code, Cmd.tools, List.append_assoc, List.all_append, List.cons_append, List.nil_append]; rw [ha _ h.1, s1 _ _ (by decide), hb _ h.2, s1 _ _ (by decide), Bool.and_assoc]
  | cond c a b hc ha hb => intro r h; simp only [Cmd.code, Cmd.tools, List.append_assoc, List.all_append, List.cons_append, List.nil_append]; rw [hc _ h.1, s1 _ _ (by decide), ha _ h.2.1, s1 _ _ (by decide), hb _ h.2.2, s1 _ _ (by decide), Bool.and_assoc, Bool.and_assoc]
  | each x l a ha =>
    intro r h; simp only [Cmd.code, Cmd.tools, List.append_assoc, List.cons_append, List.nil_append]
    rw [s1 _ _ (by decide), tools_skip _ _ (name_not h.1 21 (by decide)), s1 _ _ (by decide), tools_skip _ _ (words_not h.2.1 21 (by decide) (by decide) (by decide)), s1 _ _ (by decide), ha _ h.2.2, s1 _ _ (by decide)]
  | nothing => intro r _; exact s1 29 r (by decide)
  | blank => intro r _; rfl
/-! ### Names -/
theorem pre4 (a x r : List UInt8) (h : 4 ∉ a) (h' : 4 ∉ x) : (a ++ [4]).isPrefixOf (x ++ 4 :: r) = decide (x = a) := by
  induction a generalizing x with
  | nil => cases x with
           | nil => simp [List.isPrefixOf]
           | cons c x => simp only [List.mem_cons, not_or] at h'; simp [List.isPrefixOf, h'.1]
  | cons b a ih =>
    simp only [List.mem_cons, not_or] at h
    cases x with
    | nil => simp [List.isPrefixOf, Ne.symm h.1]
    | cons c x =>
      simp only [List.mem_cons, not_or] at h'
      rw [List.cons_append, List.cons_append, List.isPrefixOf, ih x h.2 h'.2]
      by_cases q : b = c
      · simp [q]
      · simp [q, Ne.symm q]
theorem al4 (a x u r : List UInt8) (h : 4 ∉ a) (h' : 4 ∉ x) : al (a ++ 4 :: u) (x ++ 4 :: r) = decide (x = a) := by
  induction a generalizing x with
  | nil => cases x with
           | nil => simp [al]
           | cons c x => simp only [List.mem_cons, not_or] at h'; simp [al, h'.1]
  | cons b a ih =>
    simp only [List.mem_cons, not_or] at h
    cases x with
    | nil => simp [al, Ne.symm h.1]
    | cons c x =>
      simp only [List.mem_cons, not_or] at h'
      rw [List.cons_append, List.cons_append, al, ih x h.2 h'.2]
      by_cases q : b = c
      · subst q; simp [Ne.symm h.1]
      · simp [q, Ne.symm q]
theorem gives_simple (s) {c : Simple} (h : FineS c) (r) : givesL s (c.code ++ r) = givesL s r := by
  obtain ⟨h1, -, h3⟩ := h
  have n : ∀ b : UInt8, b = 23 ∨ b = 30 → b ∉ c.code := by
    intro b hb; have k : ¬ 32 ≤ b ∧ (b ≠ 10 ∧ b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5) ∧ (b ≠ 12 ∧ b ≠ 15) ∧ b ≠ 21 ∧ b ≠ 11 := by rcases hb with rfl | rfl <;> decide
    simp only [Simple.code, List.mem_cons, List.mem_append, List.cons_append, not_or]
    refine ⟨k.2.2.2.1, words_not h1 b k.1 k.2.1 k.2.2.1, ?_⟩
    cases hf : c.file with
    | none => simp
    | some f => simp only [List.mem_cons, not_or]; exact ⟨k.2.2.2.2, word_not (h3 f hf).1 b k.1 k.2.1 k.2.2.1⟩
  exact gives_skip s _ (n 23 (.inl rfl)) (n 30 (.inr rfl)) r
theorem gives_code (x u : List UInt8) (hx : Shell.isName x = true) (c : Cmd) : ∀ r, FineC c → givesL (x ++ 4 :: u) (c.code ++ r) = (decide (x ∈ c.sets) || givesL (x ++ 4 :: u) r) := by
  have s1 : ∀ (b : UInt8) r, b ≠ 23 → b ≠ 30 → givesL (x ++ 4 :: u) (b :: r) = givesL (x ++ 4 :: u) r := fun b r h h' => gives_skip _ [b] (by simpa using Ne.symm h) (by simpa using Ne.symm h') r
  have x4 := name_not hx 4 (by decide)
  have one : ∀ (b : UInt8) y r, b = 23 ∨ b = 30 → Shell.isName y = true → givesL (x ++ 4 :: u) (b :: (y ++ 4 :: r)) = (decide (x = y) || givesL (x ++ 4 :: u) r) := by
    intro b y r hb hy
    rw [givesL, al4 y x r u (name_not hy 4 (by decide)) x4, gives_skip _ y (name_not hy 23 (by decide)) (name_not hy 30 (by decide)), s1 4 r (by decide) (by decide)]
    rcases hb with rfl | rfl <;> simp
  induction c with
  | pipe l =>
    intro r h; replace h := h.2; simp only [Cmd.code, Cmd.sets, List.append_assoc]
    induction l with
    | nil => simpa using s1 22 r (by decide) (by decide)
    | cons c l ih => rw [List.flatMap_cons, List.append_assoc, gives_simple _ (h c (by simp)), ih fun x hx => h x (by simp [hx])]; rfl
  | set y w =>
    intro r h; simp only [Cmd.code, Cmd.sets, List.append_assoc, List.cons_append]
    rw [one 23 y _ (.inl rfl) h.1, gives_skip _ _ (flat_not h.2 23 (by decide) (by decide) (by decide)) (flat_not h.2 30 (by decide) (by decide) (by decide))]; simp
  | then' a b ha hb => intro r h; simp only [Cmd.code, Cmd.sets, List.append_assoc]; rw [ha _ h.1, hb _ h.2]; simp [Bool.or_assoc]
  | and a b ha hb | or a b ha hb => intro r h; simp only [Cmd.code, Cmd.sets, List.append_assoc, List.cons_append, List.nil_append]; rw [ha _ h.1, s1 _ _ (by decide) (by decide), hb _ h.2, s1 _ _ (by decide) (by decide)]; simp [Bool.or_assoc]
  | cond c a b hc ha hb => intro r h; simp only [Cmd.code, Cmd.sets, List.append_assoc, List.cons_append, List.nil_append]; rw [hc _ h.1, s1 _ _ (by decide) (by decide), ha _ h.2.1, s1 _ _ (by decide) (by decide), hb _ h.2.2, s1 _ _ (by decide) (by decide)]; simp [Bool.or_assoc]
  | each y l a ha =>
    intro r h; simp only [Cmd.code, Cmd.sets, List.append_assoc, List.cons_append, List.nil_append]
    rw [one 30 y _ (.inr rfl) h.1, gives_skip _ _ (words_not h.2.1 23 (by decide) (by decide) (by decide)) (words_not h.2.1 30 (by decide) (by decide) (by decide)), s1 _ _ (by decide) (by decide), ha _ h.2.2, s1 _ _ (by decide) (by decide)]; simp [Bool.or_assoc]
  | nothing => intro r _; show givesL _ (29 :: r) = _; simpa [Cmd.sets] using s1 29 r (by decide) (by decide)
  | blank => intro r _; simp [Cmd.sets, Cmd.code]
section
variable {ok : List UInt8 → Bool} {Q : List UInt8 → Bool} (hQ : ∀ x r, Shell.isName x = true → ok (x ++ 4 :: r) = Q x)
include hQ
theorem vars_pieces (w : Word) (h : OkW w) (r) : varsL ok (w.flatMap Piece.code ++ r) = ((Shell.reads w).all Q && varsL ok r) ∧ varsL ok (w.flatMap flatPiece ++ r) = ((Shell.reads w).all Q && varsL ok r) := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons p w ih =>
    obtain ⟨i1, i2⟩ := ih fun q hq => h q (by simp [hq])
    have hp := h p (by simp)
    have var : ∀ x r, Shell.isName x = true → varsL ok (3 :: (x ++ 4 :: r)) = (Q x && varsL ok r) := by
      intro x r hx; rw [varsL, hQ x r hx, vars_skip _ x (name_not hx 3 (by decide)), show (4 :: r) = [4] ++ r from rfl, vars_skip _ [4] (by decide)]; simp
    simp only [List.flatMap_cons, List.append_assoc]
    cases p with
    | quote => exact ⟨i1, i2⟩
    | status => exact ⟨by rw [Piece.code, vars_skip _ [5] (by decide)]; exact i1, by rw [flatPiece, Piece.code, vars_skip _ [5] (by decide)]; exact i2; all_goals (intros; contradiction)⟩
    | var x =>
      have e : ∀ r, (3 :: x ++ [4]) ++ r = 3 :: (x ++ 4 :: r) := by simp
      constructor
      · rw [Piece.code, e, var x _ hp, i1]; simp [Shell.reads, Bool.and_assoc]
      · rw [show flatPiece (.var x) = 3 :: x ++ [4] from rfl, e, var x _ hp, i2]; simp [Shell.reads, Bool.and_assoc]
    | lit b q =>
      have n3 : (3 : UInt8) ∉ [b] := by
        have : 32 ≤ b ∨ b = 10 := by cases q with | true => exact hp | false => exact .inl (plain1 b hp)
        rintro z; rw [← List.mem_singleton.1 z] at this; revert this; decide
      constructor
      · rw [vars_skip, i1]; rfl
        rw [Piece.code]; split; exact n3; split; decide; split; decide; exact n3
      · rw [show flatPiece (.lit b q) = [b] from rfl, vars_skip _ [b] n3, i2]; rfl
theorem vars_word (w : Word) (h : OkW w) (r) : varsL ok (Shell.wordCode w ++ r) = ((Shell.reads w).all Q && varsL ok r) := by
  rw [Shell.wordCode, show (12 :: w.flatMap Piece.code ++ [15]) ++ r = [12] ++ (w.flatMap Piece.code ++ ([15] ++ r)) by simp, vars_skip _ [12] (by decide), (vars_pieces hQ w h _).1, vars_skip _ [15] (by decide)]
theorem vars_words (l : List Word) (h : ∀ w ∈ l, OkW w) (r) : varsL ok (l.flatMap Shell.wordCode ++ r) = ((l.flatMap Shell.reads).all Q && varsL ok r) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.flatMap_cons, List.append_assoc, vars_word hQ w (h w (by simp)), ih fun w hw => h w (by simp [hw])]; simp [Bool.and_assoc]
theorem vars_simple {c : Simple} (h : FineS c) (r) : varsL ok (c.code ++ r) = (((c.words ++ c.file.toList).flatMap Shell.reads).all Q && varsL ok r) := by
  obtain ⟨h1, -, h3⟩ := h
  rw [Simple.code, List.cons_append, List.cons_append, show ∀ l, (21 : UInt8) :: l = [21] ++ l from fun _ => rfl, vars_skip _ [21] (by decide), List.append_assoc, vars_words hQ _ h1]
  cases hf : c.file with
  | none => simp
  | some f => dsimp only; rw [List.cons_append, show ∀ l, (11 : UInt8) :: l = [11] ++ l from fun _ => rfl, vars_skip _ [11] (by decide), vars_word hQ f (h3 f hf).1]; simp [Bool.and_assoc]
theorem vars_code (c : Cmd) : ∀ r, FineC c → varsL ok (c.code ++ r) = (c.reads.all Q && varsL ok r) := by
  have s1 : ∀ (b : UInt8) r, b ≠ 3 → varsL ok (b :: r) = varsL ok r := fun b r h => vars_skip _ [b] (by simpa using Ne.symm h) r
  induction c with
  | pipe l =>
    intro r h; replace h := h.2; simp only [Cmd.code, Cmd.reads, List.append_assoc]
    induction l with
    | nil => simpa using s1 22 r (by decide)
    | cons c l ih => rw [List.flatMap_cons, List.append_assoc, vars_simple hQ (h c (by simp)), ih fun x hx => h x (by simp [hx])]; simp [Bool.and_assoc]
  | set y w =>
    intro r h; simp only [Cmd.code, Cmd.reads, List.append_assoc, List.cons_append, flat_code, List.nil_append]
    rw [s1 _ _ (by decide), vars_skip _ _ (name_not h.1 3 (by decide)), s1 _ _ (by decide), s1 _ _ (by decide), (vars_pieces hQ w h.2 _).2, s1 _ _ (by decide)]
  | then' a b ha hb => intro r h; simp only [Cmd.code, Cmd.reads, List.append_assoc, List.all_append]; rw [ha _ h.1, hb _ h.2, Bool.and_assoc]
  | and a b ha hb | or a b ha hb => intro r h; simp only [Cmd.code, Cmd.reads, List.append_assoc, List.all_append, List.cons_append, List.nil_append]; rw [ha _ h.1, s1 _ _ (by decide), hb _ h.2, s1 _ _ (by decide), Bool.and_assoc]
  | cond c a b hc ha hb => intro r h; simp only [Cmd.code, Cmd.reads, List.append_assoc, List.all_append, List.cons_append, List.nil_append]; rw [hc _ h.1, s1 _ _ (by decide), ha _ h.2.1, s1 _ _ (by decide), hb _ h.2.2, s1 _ _ (by decide), Bool.and_assoc, Bool.and_assoc]
  | each x l a ha =>
    intro r h; simp only [Cmd.code, Cmd.reads, List.append_assoc, List.cons_append, List.nil_append, List.all_append]
    rw [s1 _ _ (by decide), vars_skip _ _ (name_not h.1 3 (by decide)), s1 _ _ (by decide), vars_words hQ l h.2.1, s1 _ _ (by decide), ha _ h.2.2, s1 _ _ (by decide), Bool.and_assoc]
  | nothing => intro r _; show varsL _ (29 :: r) = _; simpa [Cmd.reads] using s1 29 r (by decide)
  | blank => intro r _; rfl
end
/-! ### Stars -/
def calm (b : UInt8) : Prop := b ≠ 15 ∧ b ≠ 1 ∧ b ≠ 2
theorem stars_skip (a : List UInt8) (h : ∀ b ∈ a, calm b) (r) : starsL false (a ++ r) = starsL false r := by
  induction a with
  | nil => rfl
  | cons b a ih => have := h b (by simp); rw [List.cons_append, starsL, if_neg this.1, if_neg (by simp [this.2.1, this.2.2]), if_neg (by simp), ih fun c hc => h c (by simp [hc])]
theorem stars_loud (a : List UInt8) (h : ∀ b ∈ a, calm b ∧ b ≠ 47 ∧ b ≠ 3 ∧ b ≠ 5) (r) : starsL true (a ++ r) = starsL true r := by
  induction a with
  | nil => rfl
  | cons b a ih => have := h b (by simp); rw [List.cons_append, starsL, if_neg this.1.1, if_neg (by simp [this.1.2.1, this.1.2.2]), if_neg (by simp [this.2]), ih fun c hc => h c (by simp [hc])]
theorem calm_big : ∀ b : UInt8, 32 ≤ b ∨ b = 10 → calm b ∧ b ≠ 3 ∧ b ≠ 5 := by
  have : ∀ b : UInt8, 32 ≤ b ∨ b = 10 → (b ≠ 15 ∧ b ≠ 1 ∧ b ≠ 2) ∧ b ≠ 3 ∧ b ≠ 5 := allBytes (by decide +kernel)
  exact this
/-- behind a star -/
def after (p : Piece) : Bool := match p with | .lit b _ => b ≠ 47 | .quote => true | _ => false
theorem starOk_eq (w : Word) : Cmd.starOk.ok w = (w.dropWhile fun p => Shell.noStar [p]).all after := by
  unfold Cmd.starOk.ok; congr 1
theorem stars_after (w : Word) (h : OkW w) (r) : starsL true (w.flatMap Piece.code ++ 15 :: r) = (w.all after && starsL false r) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have ih := ih fun q hq => h q (by simp [hq]); have hp := h p (by simp)
    rw [List.flatMap_cons, List.append_assoc, List.all_cons]
    cases p with
    | quote => simpa [Piece.code, after] using ih
    | status => rfl
    | var x => rfl
    | lit b q =>
      have hb : 32 ≤ b ∨ b = 10 := by cases q with | true => exact hp | false => exact .inl (plain1 b hp)
      have c := calm_big b hb
      have plainly : starsL true (b :: (w.flatMap Piece.code ++ 15 :: r)) = (after (.lit b q) && w.all after && starsL false r) := by
        rw [starsL, if_neg c.1.1, if_neg (by simp [c.1.2.1, c.1.2.2]), ih]
        by_cases z : b = 47
        · simp [z, after]
        · rw [if_neg (by simp [z, c.2.1, c.2.2])]; simp [z, after]
      cases q with
      | true => exact plainly
      | false =>
        simp only [Piece.code, Bool.false_eq_true, if_false]
        split
        · rename_i z; subst z; simpa [starsL, after] using ih
        split
        · rename_i z; subst z; simpa [starsL, after] using ih
        · exact plainly
theorem stars_letters (w : Word) (h : OkW w) (r) : starsL false (w.flatMap Piece.code ++ 15 :: r) = (Cmd.starOk.ok w && starsL false r) := by
  rw [starOk_eq]; induction w with
  | nil => rfl
  | cons p w ih =>
    have ih := ih fun q hq => h q (by simp [hq]); have hp := h p (by simp); have hw : OkW w := fun q hq => h q (by simp [hq])
    rw [List.flatMap_cons, List.append_assoc]
    cases q : Shell.noStar [p] with
    | true =>
      rw [List.dropWhile_cons, if_pos q, stars_skip, ih]
      intro b hb
      have n12 : b ≠ 1 ∧ b ≠ 2 := by
        have k := star_piece hp; rw [q] at k
        have pcb : ∀ c, c ∈ p.code → c ∈ pc p := by intro c hc; cases p with | quote => cases hc | _ => exact hc
        exact ⟨fun z => absurd (k.1 (.inl (pcb 1 (z ▸ hb)))) (by simp), fun z => absurd (k.1 (.inr (pcb 2 (z ▸ hb)))) (by simp)⟩
      refine ⟨?_, n12.1, n12.2⟩
      rintro rfl; exact absurd (code_mem hp 15 hb) (by decide)
    | false =>
      rw [List.dropWhile_cons, if_neg (by simp [q]), ← stars_after (p :: w) h r, List.flatMap_cons, List.append_assoc]
      cases p with
      | lit b z =>
        cases z with
        | true => simp [Shell.noStar] at q
        | false =>
          simp only [Piece.code, Bool.false_eq_true, if_false]
          split
          · rfl
          split
          · rfl
          · rename_i z1 z2; simp [Shell.noStar, z1, z2] at q
      | _ => simp [Shell.noStar] at q
theorem stars_word (w : Word) (h : OkW w) (r) : starsL false (Shell.wordCode w ++ r) = (Cmd.starOk.ok w && starsL false r) := by
  rw [Shell.wordCode, show (12 :: w.flatMap Piece.code ++ [15]) ++ r = [12] ++ (w.flatMap Piece.code ++ (15 :: r)) by simp, stars_skip [12] (by simp [calm]), stars_letters w h]
theorem stars_words (l : List Word) (h : ∀ w ∈ l, OkW w) (r) : starsL false (l.flatMap Shell.wordCode ++ r) = (l.all Cmd.starOk.ok && starsL false r) := by
  induction l with
  | nil => rfl
  | cons w l ih => rw [List.flatMap_cons, List.append_assoc, stars_word w (h w (by simp)), ih fun w hw => h w (by simp [hw])]; simp [Bool.and_assoc]
theorem calm_name {x : List UInt8} (h : Shell.isName x = true) : ∀ b ∈ x, calm b := fun b hb => (calm_big b (.inl (name_all h b hb).1)).1
theorem ok_noStar {w} (h : Shell.noStar w = true) : Cmd.starOk.ok w = true := by
  rw [starOk_eq]; have : w.dropWhile (fun p => Shell.noStar [p]) = [] := by
    induction w with
    | nil => rfl
    | cons p w ih => rw [noStar_cons, Bool.and_eq_true] at h; rw [List.dropWhile_cons, if_pos h.1]; exact ih h.2
  rw [this]; rfl
theorem stars_simple {c : Simple} (h : FineS c) (r) : starsL false (c.code ++ r) = (c.words.all Cmd.starOk.ok && starsL false r) := by
  obtain ⟨h1, -, h3⟩ := h
  rw [Simple.code, List.cons_append, List.cons_append, show ∀ l, (21 : UInt8) :: l = [21] ++ l from fun _ => rfl, stars_skip [21] (by simp [calm]), List.append_assoc, stars_words _ h1]
  cases hf : c.file with
  | none => simp
  | some f => dsimp only; rw [List.cons_append, show ∀ l, (11 : UInt8) :: l = [11] ++ l from fun _ => rfl, stars_skip [11] (by simp [calm]), stars_word f (h3 f hf).1, ok_noStar (h3 f hf).2]; simp
theorem calm_flat {w} (h : OkW w) : ∀ b ∈ w.flatMap flatPiece, calm b := by
  simp only [List.mem_flatMap]; rintro b ⟨p, hp, hb⟩
  have o := h p hp
  cases p with
  | quote => cases hb
  | status => rw [List.mem_singleton.1 hb]; simp [calm]
  | var x =>
    have : b ∈ 3 :: x ++ [4] := hb
    simp only [List.mem_cons, List.mem_append, List.cons_append, List.not_mem_nil, or_false] at this
    rcases this with z | z | z; simp [calm, z]; exact calm_name o b z; simp [calm, z]
  | lit c q =>
    have : b = c := List.mem_singleton.1 hb
    subst this; cases q with | true => exact (calm_big b o).1 | false => exact (calm_big b (.inl (plain1 b o))).1
theorem stars_code (c : Cmd) : ∀ r, FineC c → starsL false (c.code ++ r) = (c.starOk && starsL false r) := by
  have s1 : ∀ (b : UInt8) r, calm b → starsL false (b :: r) = starsL false r := fun b r h => stars_skip [b] (by simpa using h) r
  induction c with
  | pipe l =>
    intro r h; replace h := h.2; simp only [Cmd.code, Cmd.starOk, List.append_assoc]
    induction l with
    | nil => simpa using s1 22 r (by simp [calm])
    | cons c l ih => rw [List.flatMap_cons, List.append_assoc, stars_simple (h c (by simp)), ih fun x hx => h x (by simp [hx])]; simp [Bool.and_assoc]
  | set y w =>
    intro r h; simp only [Cmd.code, Cmd.starOk, List.append_assoc, List.cons_append, flat_code, List.nil_append]
    rw [s1 _ _ (by simp [calm]), stars_skip _ (calm_name h.1), s1 _ _ (by simp [calm]), s1 _ _ (by simp [calm]), stars_skip _ (calm_flat h.2)]; simp [starsL]
  | then' a b ha hb => intro r h; simp only [Cmd.code, Cmd.starOk, List.append_assoc]; rw [ha _ h.1, hb _ h.2, Bool.and_assoc]
  | and a b ha hb | or a b ha hb => intro r h; simp only [Cmd.code, Cmd.starOk, List.append_assoc, List.cons_append, List.nil_append]; rw [ha _ h.1, s1 _ _ (by simp [calm]), hb _ h.2, s1 _ _ (by simp [calm]), Bool.and_assoc]
  | cond c a b hc ha hb => intro r h; simp only [Cmd.code, Cmd.starOk, List.append_assoc, List.cons_append, List.nil_append]; rw [hc _ h.1, s1 _ _ (by simp [calm]), ha _ h.2.1, s1 _ _ (by simp [calm]), hb _ h.2.2, s1 _ _ (by simp [calm]), Bool.and_assoc, Bool.and_assoc]
  | each x l a ha =>
    intro r h; simp only [Cmd.code, Cmd.starOk, List.append_assoc, List.cons_append, List.nil_append]
    rw [s1 _ _ (by simp [calm]), stars_skip _ (calm_name h.1), s1 _ _ (by simp [calm]), stars_words l h.2.1, s1 _ _ (by simp [calm]), ha _ h.2.2, s1 _ _ (by simp [calm]), Bool.and_assoc]
  | nothing => intro r _; show starsL _ (29 :: r) = _; simpa [Cmd.starOk] using s1 29 r (by simp [calm])
  | blank => intro r _; rfl
end Parse
