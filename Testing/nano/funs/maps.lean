/- For the proof tool: nano's own `map` and `foldl` over a list with a loop count (LIB in funs.py) are Lean's `List.map` and `List.foldl`, for all lists shorter than the count. test.py puts the prelude and LIB in front. -/
theorem bget_drop (b : Buf) (i : UInt64) (h : i.toNat < b.length) : b.drop i.toNat = bget b i :: b.drop (i.toNat + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [bget, List.getD_eq_getElem?_getD, h]
theorem lt_bsize (b : Buf) (i : UInt64) (h : b.length < 2 ^ 64) : i < bsize b ↔ i.toNat < b.length := by
  rw [UInt64.lt_iff_toNat_lt]; unfold bsize; rw [show (List.length b).toUInt64.toNat = b.length from by simp; omega]
theorem next (i : UInt64) (n : Nat) (h : i.toNat < n) (hn : n < 2 ^ 64) : (i + 1).toNat = i.toNat + 1 := by
  rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
theorem mapGo_eq (f : UInt64 → UInt64) (b : Buf) (hb : b.length < 2 ^ 64) (n : Nat) : ∀ (i : UInt64) (o : Buf), b.length ≤ i.toNat + n → Buf.mapGo n f b i o = o ++ (b.drop i.toNat).map f := by
  induction n with
  | zero => intro i o h; rw [Buf.mapGo, List.drop_eq_nil_of_le (by omega)]; simp
  | succ n ih =>
    intro i o h; rw [Buf.mapGo]
    by_cases c : i.toNat < b.length
    · rw [if_pos ((lt_bsize b i hb).2 c), ih _ _ (by rw [next i _ c hb]; omega), next i _ c hb, bget_drop b i c]; simp [bpush]
    · rw [if_neg (fun q => c ((lt_bsize b i hb).1 q)), List.drop_eq_nil_of_le (by omega)]; simp
theorem foldGo_eq (f : UInt64 → UInt64 → UInt64) (b : Buf) (hb : b.length < 2 ^ 64) (n : Nat) : ∀ (i a : UInt64), b.length ≤ i.toNat + n → Buf.foldGo n f b i a = (b.drop i.toNat).foldl f a := by
  induction n with
  | zero => intro i a h; rw [Buf.foldGo, List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro i a h; rw [Buf.foldGo]
    by_cases c : i.toNat < b.length
    · rw [if_pos ((lt_bsize b i hb).2 c), ih _ _ (by rw [next i _ c hb]; omega), next i _ c hb, bget_drop b i c]; rfl
    · rw [if_neg (fun q => c ((lt_bsize b i hb).1 q)), List.drop_eq_nil_of_le (by omega)]; rfl
/-- **nano's `map` is Lean's**, for every function and every list of at most 65536 numbers -/
theorem map_eq (f : UInt64 → UInt64) (b : Buf) (h : b.length ≤ 65536) : Buf.map f b = List.map f b := by
  rw [Buf.map, mapGo_eq f b (by omega) _ _ _ (by simpa using h)]; simp [bnew]
/-- **nano's `foldl` is Lean's** -/
theorem foldl_eq (f : UInt64 → UInt64 → UInt64) (a : UInt64) (b : Buf) (h : b.length ≤ 65536) : Buf.foldl f a b = List.foldl f a b := by
  rw [Buf.foldl, foldGo_eq f b (by omega) _ _ _ (by simpa using h)]; simp
/-- behind the count they differ: the bound is needed -/
example : Buf.mapGo 1 id [5, 6] 0 [] ≠ List.map id [5, 6] := by decide
#print axioms map_eq
#print axioms foldl_eq
