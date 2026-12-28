-- uses: Text Args
/-- what the first character of a line does: 48 is `0`, 49 is `1` (12 is a new page), 43 is `+` (13 goes back to the start of the line) -/
def before (first : Bool) (c : UInt8) : List UInt8 :=
  (if first then [] else if c = 43 then [13] else [10]) ++ (if c = 48 then [10] else if c = 49 then [12] else [])
/-- the lines without their first character, each with what that does in front (an empty line: as a space, 32) -/
def printed (first : Bool) : List (List UInt8) → List UInt8
  | [] => if first then [] else [10]
  | a :: t => before first (a.headD 32) ++ a.drop 1 ++ printed false t
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  if args = [] then (0, printed true (lines inp)) else (1, [])
theorem go_eq (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (f : Bool) (i e : UInt64) (o : List UInt8), Seg x i e l → l.length < n → go n x (if f then 1 else 0) i e o = o ++ printed f (lines l) := by
  induction l using byLines with
  | nil =>
    intro n x f i e o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    cases f <;> simp [go, h.nil, lines_nil, printed, put]
  | more l hl ih =>
    intro n x f i e o h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨a, b, h1, _, h3, h4, h5, _⟩ := line_step h hl
    rw [go, if_pos (h.pos hl), h1, printed]
    have next := fun o => ih b h3 n x false _ e o h5 (by omega)
    simp only [Bool.false_eq_true, if_false] at next
    have hc : (if i < lineEnd (len' x) x i e then rd x i else 32) = (a.headD 32).toUInt64 := by
      cases a with
      | nil => rw [if_neg h4.nil]; rfl
      | cons c a => rw [if_pos h4.cons.1, h4.cons.2.1]; rfl
    have hr : ∀ o, copy (len' x) x (i + 1) (lineEnd (len' x) x i e) o = o ++ a.drop 1 := by
      intro o; cases a with
      | nil =>
        have q := h4.nil_eq; rw [← q]
        have hle := h.le
        have : ¬ i + 1 < i := by rw [lt64, num_succ i (by omega)]; omega
        cases len' x <;> simp [copy, this]
      | cons c a => exact copy_all h4.cons.2.2.1 o
    simp only [hc, next, hr]
    generalize a.headD 32 = c
    by_cases c1 : c = 43
    · subst c1; cases f <;> simp [before, put] <;> rfl
    · by_cases c2 : c = 48
      · subst c2; cases f <;> simp [before, put] <;> rfl
      · by_cases c3 : c = 49
        · subst c3; cases f <;> simp [before, put] <;> rfl
        · cases f <;> simp [before, put, eqn, c1, c2, c3]
theorem asa_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have hb := block_at h
  rw [List.length_eq_zero_iff.1 hf] at h hb ⊢
  obtain ⟨h1, h2, h3⟩ := hb
  generalize block args [] inp = x at *
  rw [m, spec]
  cases args with
  | nil =>
    have hr : rd x 0 = 0 := UInt64.toNat_inj.1 h3
    rw [← h1.nil_eq] at h2
    have := go_eq inp (len' x) x true 1 _ (put [] 0) h2 (by have := h2.le; simp [len'] at this ⊢; omega)
    simp only [if_true] at this
    rw [if_neg (by simp [hr]), if_pos rfl, this]; rfl
  | cons a as =>
    have hr : ¬ rd x 0 = 0 := fun q => by rw [q] at h3; simp at h3
    rw [if_pos (by simpa using hr), if_neg (by simp)]; rfl
