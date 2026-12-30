-- uses: Cache
/-! ### The list of words
`names`: awk's own names, then those of the program in the order in which they came. A name is its number in this list. -/
def opCodes : List (String × UInt64) := ("\n", 16) :: (wordCodes ++ signCodes)
theorem opCodes_ok : ∀ p ∈ opCodes, 16 ≤ p.2.toNat ∧ ∀ q ∈ opCodes, p.2 = q.2 ↔ p.1 = q.1 := by decide +kernel
/-- the three numbers c a b are the word -/
def IsWord (names : List Bytes) (h : Buf) (c a b : UInt64) : Word → Prop
  | .num k => c = 1 ∧ IsNum a k
  | .str s => c = 2 ∧ Str h a b s
  | .ere s => c = 5 ∧ Str h a b s ∧ (awkPattern s).isSome
  | .name x => c = 3 ∧ names[a.toNat]? = some x
  | .fn f => c = 4 ∧ fnCodes[a.toNat]? = some f ∧ a.toNat < 10
  | .op s => (s, c) ∈ opCodes
/-- the words `ws` stand in w -/
def Words (names : List Bytes) (h w : Buf) (ws : List Word) : Prop := w.length = 3 * ws.length ∧ ∀ (j : Nat) (hj : j < ws.length), IsWord names h (w.getD (3 * j) 0) (w.getD (3 * j + 1) 0) (w.getD (3 * j + 2) 0) ws[j]
/-- the names of the program's own stand in nm, two numbers each, all of them below t -/
def Names (own : List Bytes) (h nm : Buf) (t : Nat) : Prop := nm.length = 2 * own.length ∧ (∀ (j : Nat) (hj : j < own.length), Str h (nm.getD (2 * j) 0) (nm.getD (2 * j + 1) 0) own[j] ∧ (nm.getD (2 * j + 1) 0).toNat ≤ t) ∧ (ownVars ++ own).Nodup
/-- all texts of the words are below t -/
def Below (w : Buf) (t : Nat) : Prop := ∀ j, w.getD (3 * j) 0 = 2 ∨ w.getD (3 * j) 0 = 5 → (w.getD (3 * j + 2) 0).toNat ≤ t
theorem getD_append (a b : Buf) (i : Nat) : (a ++ b).getD i 0 = if i < a.length then a.getD i 0 else b.getD (i - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD]; split
  · rw [List.getElem?_append_left ‹_›]
  · rw [List.getElem?_append_right (by omega)]
theorem IsWord.keep {names more : List Bytes} {h h' : Buf} {c a b x t T} (p : IsWord names h c a b x) (k : Keep h h' t T) (hb : c = 2 ∨ c = 5 → b.toNat ≤ t) : IsWord (names ++ more) h' c a b x := by
  cases x with
  | num k => exact p
  | str s => exact ⟨p.1, k.str p.2 (.inl (hb (.inl p.1)))⟩
  | ere s => exact ⟨p.1, k.str p.2.1 (.inl (hb (.inr p.1))), p.2.2⟩
  | name x => exact ⟨p.1, by rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.1 p.2).1; exact this)]; exact p.2⟩
  | fn f => exact p
  | op s => exact p
theorem word3_eq (w : Buf) (c a b : UInt64) : word3 w c a b = w ++ [c, a, b] := by simp [word3, bpush_eq]
/-- one word more -/
theorem Words.push {names more : List Bytes} {h h' w : Buf} {ws : List Word} {t T} (p : Words names h w ws) (bl : Below w t) (k : Keep h h' t T) (c a b : UInt64) (x : Word) (hx : IsWord (names ++ more) h' c a b x) :
    Words (names ++ more) h' (word3 w c a b) (ws ++ [x]) := by
  rw [word3_eq]
  refine ⟨by simp [p.1]; omega, fun j hj => ?_⟩
  simp at hj
  by_cases q : j < ws.length
  · rw [getD_append, getD_append, getD_append, if_pos (by rw [p.1]; omega), if_pos (by rw [p.1]; omega), if_pos (by rw [p.1]; omega), List.getElem_append_left q]
    exact (p.2 j q).keep k (bl j)
  · have : j = ws.length := by omega
    subst this
    rw [getD_append, getD_append, getD_append, if_neg (by rw [p.1]; omega), if_neg (by rw [p.1]; omega), if_neg (by rw [p.1]; omega), p.1]
    simpa using hx
theorem Below.push {w : Buf} {t T : Nat} {n : Nat} (p : Below w t) (hw : w.length = 3 * n) (ht : t ≤ T) (c a b : UInt64) (hb : c = 2 ∨ c = 5 → b.toNat ≤ T) : Below (word3 w c a b) T := by
  rw [word3_eq]; intro j
  rw [getD_append, getD_append]
  by_cases q : j < n
  · rw [if_pos (by omega), if_pos (by omega)]; exact fun r => Nat.le_trans (p j r) ht
  · by_cases q' : j = n
    · subst q'; rw [if_neg (by omega), if_neg (by omega), hw]; simpa using hb
    · rw [if_neg (by omega), show ([c, a, b] : Buf).getD (3 * j - w.length) 0 = 0 by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl]
      intro r; exact absurd r (by decide)
theorem Below.up {w : Buf} {t T : Nat} (p : Below w t) (h : t ≤ T) : Below w T := fun j r => Nat.le_trans (p j r) h
theorem Names.keep {own h h' nm t T T'} (p : Names own h nm t) (k : Keep h h' t T) (ht : t ≤ T') : Names own h' nm T' := ⟨p.1, fun j hj => ⟨k.str (p.2.1 j hj).1 (.inl (p.2.1 j hj).2), Nat.le_trans (p.2.1 j hj).2 ht⟩, p.2.2⟩
/-- the search for a name -/
theorem nameAt_eq {own h nm t x i e} (p : Names own h nm t) (hh : h.length < 2 ^ 32) (hn : nm.length < 2 ^ 32) (s : Str h i e x) (m : Nat) : ∀ (n : Nat) (k : UInt64) (j : Nat), k.toNat = 2 * j → j + m = own.length → m < n → x ∉ own.take j →
    ∃ j', (nameAt n h i e k nm).toNat = 2 * j' ∧ ((j' < own.length ∧ own[j']? = some x) ∨ (j' = own.length ∧ x ∉ own)) := by
  have sz := size_at nm (by omega)
  induction m with
  | zero =>
    intro n k j hk hj hm hx
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [nameAt, if_neg (by rw [lt64, sz, p.1]; omega)]
    exact ⟨j, hk, .inr ⟨by omega, by rw [List.take_of_length_le (by omega)] at hx; exact hx⟩⟩
  | succ m ih =>
    intro n k j hk hj hm hx
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hj' : j < own.length := by omega
    have k1 : (k + 1).toNat = 2 * j + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; rw [p.1] at hn; omega), hk]; rfl
    have k2 : (k + 2).toNat = 2 * (j + 1) := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; rw [p.1] at hn; omega), hk]; simp only [UInt64.reduceToNat]; omega
    have g : ∀ u : UInt64, bget nm u = nm.getD u.toNat 0 := fun _ => rfl
    rw [nameAt, if_pos (by rw [lt64, sz, p.1]; omega), g, g, hk, k1, equalAt_eq s (p.2.1 j hj').1 hh]
    by_cases q : x = own[j]
    · rw [if_pos (by simp [q])]; exact ⟨j, hk, .inl ⟨hj', by rw [List.getElem?_eq_getElem hj', q]⟩⟩
    · rw [if_neg (by simp [q])]
      exact ih n (k + 2) (j + 1) k2 (by omega) (by omega) (by rw [List.take_succ_eq_append_getElem hj']; simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hx, q⟩)
theorem nameEnd_eq {h i e l} (N : Nat) (s : Str h i e l) (hN : l.length ≤ N) : Str h i (nameEnd N h i e) (l.takeWhile nameChar) ∧ Str h (nameEnd N h i e) e (l.dropWhile nameChar) := by
  have f : ∀ c : UInt8, (isName c.toUInt64 == 1) = nameChar c := by
    intro c; rw [isName, nameChar, isDig_eq]
    have : (isLet c.toUInt64 == 1) = isLetter c := by
      rw [isLet, isLetter, byte_is c 95 (by decide), show (65 : UInt64) = (65 : UInt8).toUInt64 from rfl, show (90 : UInt64) = (90 : UInt8).toUInt64 from rfl, show (97 : UInt64) = (97 : UInt8).toUInt64 from rfl, show (122 : UInt64) = (122 : UInt8).toUInt64 from rfl]
      simp only [le8, show (95 : UInt64).toUInt8 = 95 from rfl, Bool.beq_eq_decide_eq]
      cases q : (decide (65 ≤ c) && decide (c ≤ 90) || decide (97 ≤ c) && decide (c ≤ 122) || decide (c = 95)) <;> simp
    rw [this]; cases (isLetter c || isDigit c) <;> simp
  refine passing nameChar (fun n i => nameEnd n h i e) (fun _ => by simp only [nameEnd]) (fun n i q => by simp only [nameEnd]; rw [if_neg (by simp [q])]) (fun n i c q g => ?_) l N i s hN
  simp only [nameEnd]; rw [g, f]; cases q' : nameChar c <;> simp [q]
theorem isLet_eq (c : UInt8) : (isLet c.toUInt64 == 1) = isLetter c := by
  rw [isLet, isLetter, byte_is c 95 (by decide), show (65 : UInt64) = (65 : UInt8).toUInt64 from rfl, show (90 : UInt64) = (90 : UInt8).toUInt64 from rfl, show (97 : UInt64) = (97 : UInt8).toUInt64 from rfl, show (122 : UInt64) = (122 : UInt8).toUInt64 from rfl]
  simp only [le8, show (95 : UInt64).toUInt8 = 95 from rfl]
  have : (c == 95) = decide (c = 95) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  rw [this]; cases q : (decide (65 ≤ c) && decide (c ≤ 90) || decide (97 ≤ c) && decide (c ≤ 122) || decide (c = 95)) <;> simp
theorem lineStop_eq {h i e l} (N : Nat) (s : Str h i e l) (hN : l.length ≤ N) : Str h (lineStop N h i e) e (l.dropWhile (· ≠ 10)) := by
  refine (passing (fun c => decide (c ≠ 10)) (fun n i => lineStop n h i e) (fun _ => by simp only [lineStop]) (fun n i q => by simp only [lineStop]; rw [if_neg (by simp [q])]) (fun n i c q g => ?_) l N i s hN).2
  simp only [lineStop]; rw [g, show (c.toUInt64 != 10) = decide (c ≠ 10) by rw [bne, byte_is c 10 (by decide)]; simp [show (10 : UInt64).toUInt8 = 10 from rfl]]
  cases q' : decide (c ≠ 10) <;> simp [q]
