
/-! ## What the proofs of all steps need -/
/-- what stands behind the arguments -/
def tailIn (ended : Bool) (st piece : List UInt8) : List UInt8 := (if ended then 1 else 0) :: (size4 st.length ++ st ++ piece)
theorem fine {args : List (List UInt8)} (h1 : args.length < 256) (h2 : ∀ a ∈ args, 0 ∉ a) (h3 : args.flatten.length < 2 ^ 19) (e : Bool) (st piece : List UInt8) (h4 : st.length < 256) (h5 : piece.length ≤ 2 ^ 16) : Fine args [] (tailIn e st piece) := by
  refine ⟨h1, h2, ?_⟩
  have hw : ∀ l : List (List UInt8), (words l).length = l.flatten.length + l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => simp only [words, List.flatMap_cons, List.length_append, List.flatten_cons, List.length_cons, List.length_nil] at ih ⊢; omega
  simp only [block, tailIn, size4, List.length_cons, List.length_append, hw, List.flatMap_nil, List.length_nil]; omega
theorem big4_eq {x : List UInt8} {i j : UInt64} {n : Nat} {l : List UInt8} (hn : n < 256) (h : Seg x i j (size4 n ++ l)) : big4 x i = n.toUInt64 ∧ Seg x (i + 4) j l := by
  obtain ⟨-, a1, h, -⟩ := Seg.cons (show Seg x i j ((n / 16777216).toUInt8 :: (n / 65536).toUInt8 :: (n / 256).toUInt8 :: n.toUInt8 :: l) from h)
  obtain ⟨-, a2, h, -⟩ := h.cons; obtain ⟨-, a3, h, -⟩ := h.cons; obtain ⟨-, a4, h, -⟩ := h.cons
  have e2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  have e3 : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
  have e4 : i + 3 + 1 = i + 4 := by rw [UInt64.add_assoc]; rfl
  rw [e2] at a3 a4 h; rw [e3] at a4 h; rw [e4] at h
  refine ⟨?_, h⟩
  rw [big4, a1, a2, a3, a4, show n / 16777216 = 0 by omega, show n / 65536 = 0 by omega, show n / 256 = 0 by omega]
  apply UInt64.toNat_inj.1; simp; omega
/-- where everything is in the block of a step -/
theorem step_at {args e st piece} (hf : Fine args [] (tailIn e st piece)) (h : st.length < 256) :
    let x := block args [] (tailIn e st piece)
    rd x (argsEnd x) = (if e then 1 else 0) ∧ Seg x (argsEnd x + 5) (pieceAt x (argsEnd x)) st ∧ Seg x (pieceAt x (argsEnd x)) (len x) piece := by
  intro x
  have hi : Seg x (argsEnd x) (len x) (tailIn e st piece) := (block_at hf).2.1
  obtain ⟨-, b1, b2, -⟩ := hi.cons
  rw [List.append_assoc] at b2
  obtain ⟨c1, c2⟩ := big4_eq h b2
  have e5 : argsEnd x + 1 + 4 = argsEnd x + 5 := by rw [UInt64.add_assoc]; rfl
  rw [e5] at c2
  obtain ⟨k, d1, d2⟩ := c2.append
  have hk : pieceAt x (argsEnd x) = k := by
    have q := hi.le; simp only [tailIn, size4, List.length_cons, List.length_append, List.length_nil] at q
    have q5 : (argsEnd x + 5).toNat = (argsEnd x).toNat + 5 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have := d1.le
    rw [pieceAt, c1]; apply UInt64.toNat_inj.1; rw [UInt64.toNat_add, q5]; simp; omega
  rw [hk]; exact ⟨by rw [b1]; cases e <;> rfl, d1, d2⟩
/-- the end of an output, read back -/
theorem stepOut_eq (o st : List UInt8) (s : UInt8) (h : st.length < 256) (c : UInt8) (hc : c.toNat = st.length) : stepOut (o ++ st ++ [0, 0, 0, c, s]) = (s, st, o) := by
  have h1 : (o ++ st ++ [0, 0, 0, c, s]).length - 5 = (o ++ st).length := by simp; omega
  have h2 : (o ++ st ++ [0, 0, 0, c, s]).drop ((o ++ st ++ [0, 0, 0, c, s]).length - 5) = [0, 0, 0, c, s] := by rw [h1]; exact List.drop_left
  have h3 : (o ++ st ++ [0, 0, 0, c, s]).take ((o ++ st ++ [0, 0, 0, c, s]).length - 5) = o ++ st := by rw [h1]; exact List.take_left
  simp only [stepOut, h2, h3]
  have h4 : ((o ++ st).length - ([0, 0, 0, c, s].take 4).foldl (fun a b => a * 256 + b.toNat) 0) = o.length := by simp [hc]
  rw [h4]; simp
