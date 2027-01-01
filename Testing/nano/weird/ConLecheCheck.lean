import ConLeche.SetTheory.Core
open ConLeche

/-- Answering the coordinator's question: would a one-point set theory meet `SetTheory V`?
No — `upair` forces `Mem v v` true (the only possible value of `upair v v` is `v` itself, and
`mem_upair` says `v` is a member of it), while `regularity` forces `Mem v v` false (taking
`x := v`, nonempty since `Mem v v`, its only possible ∈-minimal member is again `v`, which would
then have to satisfy `¬ Mem v v`). Contradiction from two of `SetTheory`'s seven clauses alone;
the ω-chain of distinct universes is not even needed. -/
theorem no_one_point_set_theory {V : Type} [SetTheory V] (v : V) (h : ∀ x y : V, x = y) : False := by
  have pair_eq : SetTheory.upair v v = v := h _ v
  have mem_vv : SetTheory.Mem v v := by
    have := (SetTheory.mem_upair (V := V) (z := v) (a := v) (b := v)).2 (Or.inl rfl)
    rwa [pair_eq] at this
  obtain ⟨y, hy, hmin⟩ := SetTheory.regularity (V := V) v ⟨v, mem_vv⟩
  have hyv : y = v := h y v
  rw [hyv] at hmin
  exact hmin ⟨v, mem_vv, mem_vv⟩

#print axioms no_one_point_set_theory
