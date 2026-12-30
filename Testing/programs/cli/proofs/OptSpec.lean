-- uses: Args
/-! ## Options, as POSIX utilities read them (getopt)
`options F W cs as`: `cs` is what is left of the argument that is being read, `as` are the arguments after it; `F` are the letters without a value, `W` those with one.
The result: the options with their values, and the operands. `none`: a letter that is in neither list, or a value is missing. -/
def add (o : UInt8 × List UInt8) : Option (List (UInt8 × List UInt8) × List (List UInt8)) → Option (List (UInt8 × List UInt8) × List (List UInt8))
  | none => none
  | some (l, ops) => some (o :: l, ops)
def options (F W : List UInt8) : List UInt8 → List (List UInt8) → Option (List (UInt8 × List UInt8) × List (List UInt8))
  | c :: cs, as =>
    if c ∈ F then add (c, []) (options F W cs as)
    else if c ∈ W then
      (if cs ≠ [] then add (c, cs) (options F W [] as) else match as with
        | [] => none
        | a :: as => add (c, a) (options F W [] as))
    else none
  | [], [] => some ([], [])
  | [], [45, 45] :: as => some ([], as)
  | [], (45 :: c :: cs) :: as => options F W (c :: cs) as
  | [], a :: as => some ([], a :: as)
termination_by cs as => cs.length + (as.map (fun a => a.length + 1)).sum
decreasing_by all_goals simp <;> omega
/-- the value of the option `c`: the last one counts -/
def valueOf (c : UInt8) : List (UInt8 × List UInt8) → Option (List UInt8)
  | [] => none
  | (b, a) :: l => match valueOf c l with
    | some a => some a
    | none => if b = c then some a else none

theorem options_cons (F W : List UInt8) (c : UInt8) (cs : List UInt8) (as : List (List UInt8)) : options F W (c :: cs) as =
    if c ∈ F then add (c, []) (options F W cs as) else if c ∈ W then
      (if cs ≠ [] then add (c, cs) (options F W [] as) else match as with | [] => none | a :: as => add (c, a) (options F W [] as)) else none := by
  cases as <;> rw [options.eq_def]
theorem ne_zero_of_seg {x i e l} (h : Seg x i e l) (hi : 0 < i.toNat) : i ≠ 0 := fun q => by subst q; simp at hi
/-- no operands -/
theorem ops_end {x i e as} (h : Seg x i e (words as)) : (i = e) ↔ as = [] := by
  constructor
  · intro q; subst q; have := h.le; cases as with
    | nil => rfl
    | cons a as => simp [words] at this
  · intro q; subst q; exact h.nil_eq
/-- stdin in the block of a tool without files -/
theorem stdin_at {args fs inp} (hf : fs.length = 0) (h : Fine args fs inp) : Seg (block args fs inp) (argsEnd (block args fs inp)) (len (block args fs inp)) inp := by
  have := (block_at h).2.1; rw [List.length_eq_zero_iff.1 hf] at *; exact this
/-- the option `c` was given -/
def has (c : UInt8) (l : List (UInt8 × List UInt8)) : Bool := (valueOf c l).isSome
theorem bit (b : Bool) : ((if b then 1 else 0 : UInt64) == 1) = b := by cases b <;> rfl
theorem bit' (b : Bool) : ((if b then 1 else 0 : UInt64) = 1) = (b = true) := by cases b <;> simp
theorem bit0 (b : Bool) : ((if b then 1 else 0 : UInt64) = 0) = (b = false) := by cases b <;> simp
