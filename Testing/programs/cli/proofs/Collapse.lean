-- uses: Cuts
/-! blanks: space and tab -/
def isBlank (c : UInt8) : Bool := c == 32 || c == 9
theorem dropWhile_le {A : Type} (p : A → Bool) (l : List A) : (l.dropWhile p).length ≤ l.length := by
  induction l with | nil => exact Nat.le_refl _ | cons a l ih => rw [List.dropWhile_cons]; split; simp; omega; exact Nat.le_refl _
/-- every run of blanks as one space -/
def collapse : Line → Line
  | [] => []
  | c :: l => if isBlank c then 32 :: collapse (l.dropWhile isBlank) else c :: collapse l
termination_by l => l.length
decreasing_by
  · have := dropWhile_le isBlank l; simp; omega
  · simp
