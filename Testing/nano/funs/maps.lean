/- For the proof tool: nano's own `map` and `foldl` over a list (LIB in funs.py) are Lean's `List.map` and `List.foldl`, for every function and every list. test.py puts the prelude and LIB in front. -/
theorem mapGo_eq (f : UInt64 → UInt64) (b : Buf) : ∀ (o : Buf), Buf.mapGo f b o = o ++ List.map f b := by
  induction b with
  | nil => intro o; simp [Buf.mapGo]
  | cons c t ih => intro o; rw [Buf.mapGo, ih]; simp [bpush]
/-- **nano's `map` is Lean's** -/
theorem map_eq (f : UInt64 → UInt64) (b : Buf) : Buf.map f b = List.map f b := by
  rw [Buf.map, mapGo_eq]; rfl
theorem foldGo_eq (f : UInt64 → UInt64 → UInt64) (b : Buf) : ∀ (a : UInt64), Buf.foldGo f b a = List.foldl f a b := by
  induction b with
  | nil => intro a; rfl
  | cons c t ih => intro a; rw [Buf.foldGo, ih]; rfl
/-- **nano's `foldl` is Lean's** -/
theorem foldl_eq (f : UInt64 → UInt64 → UInt64) (a : UInt64) (b : Buf) : Buf.foldl f a b = List.foldl f a b := foldGo_eq f b a
#print axioms map_eq
#print axioms foldl_eq
