import Depfree.NatBig

/-! DEPFREE M4 groundwork: refinement of the bignum `divmod` of NatBig.lean (`n59`, with `n61`/`n62`/`n63`).
nano has no `/` or `%`, so there is no limb division: `n59` is the doubling recursion (non-tail, on fuel)
`divmod a b = if a < b then (0, a) else let (q, r) := divmod a (2b); if b ≤ r then (2q+1, r-b) else (2q, r)`,
built from the proved `n56` (ble), `n51` (add), `n53` (sub) and `n50` with a carry-in (`n61 q k = 2q + k`).
The compare `l = n56 b a` is an ARGUMENT of `n59`: with a literal-fuel call as a `match`/`if` discriminant before the
recursive call, Lean's equation-lemma generation for `n59` does not terminate (measured; see DEPFREE_NATBIG.md).
`b = 0` never ends the recursion, so it is a give-up (fuel), not an answer. -/

set_option linter.unusedVariables false

namespace Depfree.NatBig

/-- `n63 b` is `2b`, or the give-up value 0 -/
theorem n63_ok {b : Buf} (hb : Lim b) (sb : b.length < 2 ^ 64) :
    Lim (n63 b) ∧ (n63 b).length ≤ b.length + 1 ∧ (val (n63 b) = val b + val b ∨ val (n63 b) = 0) := by
  simp only [n63]
  generalize hD : n51 b b = D
  obtain ⟨d, e⟩ := D
  dsimp only
  by_cases he : e = 1
  · subst he
    obtain ⟨hdv, hdl, hdn⟩ := add_ok hb hb sb sb hD
    simp only [beq_self_eq_true, ite_true]
    exact ⟨hdl, by omega, Or.inl hdv⟩
  · have he' : (e == 1) = false := by simp [he]
    rw [he']
    exact ⟨Lim_nil, by simp [bnew], Or.inr rfl⟩

theorem n59_ok : ∀ (n : Nat) (a b : Buf) (l : UInt64) (q r : Buf), Lim a → Lim b → a.length < 2 ^ 64 →
    b.length + n < 2 ^ 64 → l = n56 b a → n59 n a b l = (q, r, 1) →
      val a = val q * val b + val r ∧ val r < val b ∧ Lim q ∧ Lim r ∧ q.length ≤ n ∧
        r.length ≤ max a.length (b.length + n) := by
  intro n
  induction n with
  | zero => intro a b l q r ha hb sa sb hl h; simp [n59] at h
  | succ n ih =>
    intro a b l q r ha hb sa sb hL h
    have e0 : (0 : UInt64).toNat = 0 := rfl
    have e1 : (1 : UInt64).toNat = 1 := rfl
    simp only [n59] at h
    have hl := ble_ok hb ha (by omega) sa
    rw [← hL] at hl
    by_cases l0 : l = 0
    · subst l0
      simp only [beq_self_eq_true, ite_true, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      have := hl (by decide)
      split at this
      · exact absurd this (by decide)
      · exact ⟨by simp [val, bnew], by omega, Lim_nil, ha, by simp [bnew], by omega⟩
    · by_cases l1 : l = 1
      · subst l1
        rw [show ((1 : UInt64) == 0) = false from rfl] at h
        simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true] at h
        obtain ⟨hdl, hdn, hdv⟩ := n63_ok hb (by omega)
        generalize hR : n59 n a (n63 b) (n56 (n63 b) a) = R at h
        obtain ⟨q0, r0, f⟩ := R
        dsimp only at h
        simp only [n62] at h
        by_cases hf : f = 1
        · subst hf
          simp only [beq_self_eq_true, ite_true] at h
          obtain ⟨hv, hrlt, hq0l, hr0l, hq0n, hr0n⟩ := ih a (n63 b) _ q0 r0 ha hdl sa (by omega) rfl hR
          rcases hdv with hdv | hdv
          · have hk := ble_ok hb hr0l (by omega) (by omega)
            generalize hK : n56 b r0 = k at h hk
            by_cases k2 : k = 2
            · subst k2; simp at h
            · have k2' : (k == 2) = false := by simp [k2]
              rw [k2'] at h
              simp only [Bool.false_eq_true, ite_false] at h
              have hk' := hk k2
              generalize hS : n53 r0 b = S at h
              obtain ⟨s, g⟩ := S
              generalize hT : n61 q0 k = T at h
              obtain ⟨t, hh⟩ := T
              dsimp only at h
              simp only [n61] at hT
              have sq : q0.length < 2 ^ 64 := by omega
              by_cases hc : val b ≤ val r0
              · rw [if_pos hc] at hk'
                subst hk'
                simp only [beq_self_eq_true, ite_true] at h
                by_cases hg : g = 1
                · by_cases hh1 : hh = 1
                  · subst hg hh1
                    simp only [beq_self_eq_true, ite_true, Prod.mk.injEq, and_true] at h
                    obtain ⟨rfl, rfl⟩ := h
                    obtain ⟨hsv, hsl, hsn⟩ := sub_ok hr0l hb (by omega) (by omega) hS
                    obtain ⟨u, hz, htv, htl, htn⟩ := n50_ok q0 q0 (bsize q0) 0 hq0l hq0l (by decide)
                      (by rw [bsz sq]; omega) (by rw [bsz sq]; omega) _ bnew 0 1 t (by decide) hT
                    have hz : t = u := hz
                    subst hz
                    rw [e0, e1] at htv
                    rw [e0, bsz sq] at htn
                    simp only [List.drop_zero, Nat.add_zero] at htv
                    refine ⟨?_, by omega, htl, hsl, by omega, by omega⟩
                    rw [htv, hsv, hv, hdv, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add]; omega
                  · simp [hg, hh1] at h
                · simp [hg] at h
              · rw [if_neg hc] at hk'
                subst hk'
                rw [show ((0 : UInt64) == 1) = false from rfl] at h
                simp only [Bool.false_eq_true, ite_false] at h
                by_cases hh1 : hh = 1
                · subst hh1
                  simp only [beq_self_eq_true, ite_true, Prod.mk.injEq, and_true] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨u, hz, htv, htl, htn⟩ := n50_ok q0 q0 (bsize q0) 0 hq0l hq0l (by decide)
                    (by rw [bsz sq]; omega) (by rw [bsz sq]; omega) _ bnew 0 0 t (by decide) hT
                  have hz : t = u := hz
                  subst hz
                  rw [e0] at htv
                  rw [e0, bsz sq] at htn
                  simp only [List.drop_zero, Nat.add_zero, Nat.zero_add] at htv
                  refine ⟨?_, by omega, htl, hr0l, by omega, by omega⟩
                  rw [htv, hv, hdv, Nat.add_mul, Nat.mul_add]
                · simp [hh1] at h
          · omega
        · simp [hf] at h
      · simp [l0, l1] at h

/-- divmod: any non-give-up answer is `(a / b, a % b)` -/
theorem divmod_ok {n : Nat} {a b q r : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64)
    (sb : b.length + n < 2 ^ 64) (h : n59 n a b (n56 b a) = (q, r, 1)) :
    val q = val a / val b ∧ val r = val a % val b ∧ Lim q ∧ Lim r := by
  obtain ⟨hv, hlt, hq, hr, _, _⟩ := n59_ok n a b _ q r ha hb sa sb rfl h
  have hv' : val r + val b * val q = val a := by rw [Nat.mul_comm]; omega
  have := (Nat.div_mod_unique (by omega)).mpr ⟨hv', hlt⟩
  exact ⟨this.1.symm, this.2.symm, hq, hr⟩

end Depfree.NatBig
