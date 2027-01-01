/- Loop.lean: Lean's `for` is a loop with fuel, and the fuel is exact (Testing/notes/FOR.md).  Proved once, for every body, every state and every bound.
`f i s` is the body: `.done s` after `break` or `return`, `.yield s` at its end or after `continue`; `s` holds the variables that the body changes, as Lean itself puts them together. -/
/-- the loop that nano would make: `n` rounds are left, `i` is the number of this one -/
def loop (f : Nat → σ → ForInStep σ) (step : Nat) : Nat → Nat → σ → σ
  | 0, _, s => s
  | n + 1, i, s => match f i s with
    | .done s => s
    | .yield s => loop f step n (i + step) s

theorem list_loop (f : Nat → σ → ForInStep σ) (step : Nat) : ∀ (n i : Nat) (s : σ),
    (forIn (m := Id) (List.range' i n step) s fun i s => pure (f i s)).run = loop f step n i s
  | 0, _, _ => rfl
  | n + 1, i, s => by
    rw [List.range'_succ, List.forIn_cons, loop]
    cases h : f i s with
    | done s' => simp
    | yield s' => simpa using list_loop f step n (i + step) s'

/-- `for i in [a:b] do ..`: the fuel is `b - a` -/
theorem for_range (f : Nat → σ → ForInStep σ) (a b : Nat) (s : σ) :
    (forIn (m := Id) [a:b] s fun i s => pure (f i s)).run = loop f 1 (b - a) a s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; simpa [Std.Legacy.Range.size] using list_loop f 1 (b - a) a s

/-- `for i in [a:b:c] do ..`: the fuel is `(b - a + c - 1) / c` -/
theorem for_step (f : Nat → σ → ForInStep σ) (a b c : Nat) (hc : 0 < c) (s : σ) :
    (forIn (m := Id) ({ start := a, stop := b, step := c, step_pos := hc } : Std.Legacy.Range) s fun i s => pure (f i s)).run = loop f c ((b - a + c - 1) / c) a s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact list_loop f c _ a s

/-- `for x in a do ..` on an array: `a` is read by its index, the fuel is its size.  `a` is the array BEFORE the loop, also if the body changes the variable `a` -/
theorem for_array [Inhabited α] (g : α → σ → ForInStep σ) (a : Array α) (s : σ) :
    (forIn (m := Id) a s fun x s => pure (g x s)).run = loop (fun i s => g a[i]! s) 1 a.size 0 s := by
  rw [← list_loop, ← Array.forIn_toList]
  suffices h : ∀ (l : List α) (k : Nat) (s : σ), (∀ j, j < l.length → a[k + j]! = l[j]!) →
      (forIn (m := Id) l s fun x s => pure (g x s)).run = (forIn (m := Id) (List.range' k l.length 1) s fun i s => pure (g a[i]! s)).run by
    simpa using h a.toList 0 s (by intro j _; simp [getElem!_def])
  intro l; induction l with
  | nil => intros; rfl
  | cons x l ih =>
    intro k s h
    have h0 : a[k]! = x := by simpa using h 0 (by simp)
    rw [List.length_cons, List.range'_succ, List.forIn_cons, List.forIn_cons, h0]
    cases hg : g x s with
    | done s' => simp
    | yield s' =>
      have := ih (k + 1) s' fun j hj => by
        have h' := h (j + 1) (by simpa using hj)
        rw [show k + 1 + j = k + (j + 1) by omega, h']; simp
      simpa using this

/-- the number of the round as a word: `i.toUInt64` is a counter that starts at `a.toUInt64` and grows by 1, for every bound -/
theorem counter (a k : Nat) : (a + k).toUInt64 = a.toUInt64 + k.toUInt64 := by simp [Nat.toUInt64]
#print axioms for_range
#print axioms for_step
#print axioms for_array
