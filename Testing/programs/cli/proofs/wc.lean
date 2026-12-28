-- uses: Text Opts Print
/-- a blank ends a word; a word needs at least one visible character -/
def isBlank (b : UInt8) : Bool := b == 32 || 9 ≤ b && b ≤ 13
def isVisible (b : UInt8) : Bool := 32 < b && b < 127
/-- the number of words; `inside`: one was already counted here -/
def wordsIn (inside : Bool) : List UInt8 → Nat
  | [] => 0
  | b :: t => if isBlank b then wordsIn false t else if isVisible b then (if inside then 0 else 1) + wordsIn true t else wordsIn inside t
/-- the numbers with a space between them; more than one: each at least 7 wide -/
def row (l : List Nat) : List UInt8 := [32].intercalate (l.map (padded (if l.length = 1 then 1 else 7)))
/-- 108 is `l`, 119 `w`, 109 `m`, 99 `c` -/
def countOf (inp : List UInt8) (c : UInt8) : Nat := if c = 108 then inp.count 10 else if c = 119 then wordsIn false inp else inp.length
/-- without options it is `-lwc` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [108, 119, 99, 109] [] [] args with
  | some (l, []) =>
    let asked := [108, 119, 109, 99].filter fun c => (valueOf c l).isSome
    (0, row ((if asked = [] then [108, 119, 99] else asked).map (countOf inp)) ++ [10])
  | _ => (1, [])
theorem blank_eq : ∀ b : UInt8, (b.toUInt64 == 32 || decide (9 ≤ b.toUInt64) && decide (b.toUInt64 ≤ 13)) = isBlank b := allBytes (by decide)
theorem visible_eq : ∀ b : UInt8, (decide (32 < b.toUInt64) && decide (b.toUInt64 < 127)) = isVisible b := allBytes (by decide)
theorem newlines_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 32 → (newlines n x i e a).toNat = a.toNat + l.count 10 := by
  induction l with
  | nil => intro n x i e a h _ _; cases n <;> simp [newlines, h.nil]
  | cons b l ih =>
    intro n x i e a h hn ha
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at ha
      have e1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [newlines, if_pos h1, h2]
      by_cases hb : b = 10
      · subst hb; rw [if_pos (by rfl), ih n x _ e _ h3 (by simpa using hn) (by omega), e1, List.count_cons_self]; omega
      · rw [if_neg (by simp [eqn, hb]), ih n x _ e _ h3 (by simpa using hn) (by omega), List.count_cons_of_ne hb]
theorem wordCount_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64) (w : Bool), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 32 → (wordCount n x i e (if w then 1 else 0) a).toNat = a.toNat + wordsIn w l := by
  induction l with
  | nil => intro n x i e a w h _ _; cases n <;> simp [wordCount, h.nil, wordsIn]
  | cons b l ih =>
    intro n x i e a w h hn ha
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at ha hn
      have e1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [wordCount, if_pos h1, h2, blank_eq, visible_eq, wordsIn]
      by_cases hb : isBlank b
      · rw [if_pos hb, if_pos hb]; exact ih n x _ e a false h3 (by omega) (by omega)
      · rw [if_neg hb, if_neg hb]
        by_cases hv : isVisible b
        · rw [if_pos hv, if_pos hv]
          cases w
          · have := ih n x _ e (a + 1) true h3 (by omega) (by omega)
            simp only [Bool.false_eq_true, if_false, if_true, UInt64.sub_zero] at this ⊢; rw [this, e1]; omega
          · have := ih n x _ e a true h3 (by omega) (by omega)
            simp only [if_true, UInt64.add_sub_cancel] at this ⊢; rw [this]; omega
        · rw [if_neg hv, if_neg hv]; exact ih n x _ e a w h3 (by omega) (by omega)
theorem col_eq (x : List UInt8) (want f w k : UInt64) (o : List UInt8) (hw : w.toNat ≤ 20) :
    col x want f w k o = if want = 0 then o else o ++ (if f = 1 then [] else [32]) ++ padded w.toNat k.toNat := by
  unfold col; by_cases h : want = 0
  · simp [h]
  · by_cases hf : f = 1 <;> simp [h, hf, decPad_eq x k w _ (show w.toNat ≤ 4096 by omega), put]
theorem wc_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x6d63776c) (w := 0) (F := [108, 119, 99, 109]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h1 := (op 0).bad hb (by decide)
  have hs := hi.le
  have hl := newlines_eq inp (len' x) x _ _ 0 hi hi.fuel (by simp; omega)
  have hw := wordCount_eq inp (len' x) x _ _ 0 false hi hi.fuel (by simp; omega)
  have hc := hi.size
  simp only [UInt64.toNat_zero, Nat.zero_add, Bool.false_eq_true, if_false] at hl hw
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h1
  match ho : options [108, 119, 99, 109] [] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x6d63776c 0 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x6d63776c 0 0).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at h1 op
    have h1 := h1.2 ⟨l, rfl⟩
    have gl := (op 108).given; have gw := (op 119).given; have gc := (op 99).given; have gm := (op 109).given
    simp only [show UInt8.toUInt64 108 = 108 from rfl, show UInt8.toUInt64 119 = 119 from rfl, show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 109 = 109 from rfl] at gl gw gc gm
    simp only [h1]
    cases v1 : valueOf 108 l <;> cases v2 : valueOf 119 l <;> cases v3 : valueOf 99 l <;> cases v4 : valueOf 109 l <;>
      simp only [v1, v2, v3, v4, reduceCtorEq, iff_true, iff_false] at gl gw gc gm <;>
      simp [gl, gw, gc, gm, v1, v2, v3, v4, row, countOf, List.intercalate] <;>
      simp [col_eq _ _ _ 7 _ _ (by decide), col_eq _ _ _ 1 _ _ (by decide), hl, hw, hc, put]
