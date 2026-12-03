import Depfree.NatBig

/-! DEPFREE M4 groundwork: refinement of the bignum `mul` of NatBig.lean (`n57` = times one limb, `n58` = schoolbook,
non-tail recursion on fuel: `a * b = a * b₀ + 2^32 * (a * b')`, the shift done by `n50`'s offset `d = 1`). -/

set_option linter.unusedVariables false

namespace Depfree.NatBig

theorem n57_ok (a : Buf) (y : UInt64) (ha : Lim a) (hy : y.toNat < 4294967296) (sa : a.length < 2 ^ 64) :
    ∀ (n : Nat) (o : Buf) (i c : UInt64) (z : Buf), c.toNat < 4294967296 → n57 n a y o i c = (z, 1) →
      ∃ r, z = o ++ r ∧ val r = val (a.drop i.toNat) * y.toNat + c.toNat ∧ Lim r ∧
        r.length = a.length - i.toNat + 1 := by
  intro n
  induction n with
  | zero => intro o i c z hc h; simp [n57] at h
  | succ n ih =>
    intro o i c z hc h
    simp only [n57] at h
    split at h
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hi1 := toNat_succ hlt
      rw [bsz sa] at hlt
      have hx := L_lt ha i.toNat
      have hxy : L a i.toNat * y.toNat ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
      have hT : (bget a i * y + c).toNat = L a i.toNat * y.toNat + c.toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, bgetL]; omega
      obtain ⟨r, rfl, hv, hl, hn⟩ := ih _ _ _ _ (by rw [toNat_hi, hT]; omega) h
      rw [hi1, toNat_hi, hT] at hv
      rw [hi1] at hn
      refine ⟨((bget a i * y + c) &&& 4294967295) :: r, by simp [bpush], ?_,
        Lim_cons (by rw [toNat_lo]; omega) hl, by simp; omega⟩
      rw [val_drop a]
      simp only [val]
      rw [hv, toNat_lo, hT, Nat.add_mul, Nat.mul_assoc]; omega
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt, bsz sa] at hge
      simp only [Prod.mk.injEq, and_true] at h
      subst h
      refine ⟨[c], rfl, ?_, Lim_cons hc Lim_nil, by simp; omega⟩
      rw [val_drop_ge (by omega)]; simp [val]

theorem n58_ok (a b : Buf) (ha : Lim a) (hb : Lim b) (sz : a.length + 2 * b.length + 3 < 2 ^ 64) :
    ∀ (n : Nat) (j : UInt64) (z : Buf), n58 n a b j = (z, 1) →
      val z = val a * val (b.drop j.toNat) ∧ Lim z ∧ z.length ≤ a.length + 1 + 2 * (b.length - j.toNat) := by
  intro n
  induction n with
  | zero => intro j z h; simp [n58] at h
  | succ n ih =>
    intro j z h
    simp only [n58] at h
    split at h
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hj1 := toNat_succ hlt
      rw [bsz (by omega)] at hlt
      generalize hp : n58 n a b (j + 1) = P at h
      obtain ⟨p, f⟩ := P
      generalize hq : n57 4294967296 a (bget b j) bnew 0 0 = Q at h
      obtain ⟨q, g⟩ := Q
      dsimp only at h
      by_cases hf : f = 1
      · by_cases hg : g = 1
        · subst hf hg
          simp only [beq_self_eq_true, ite_true] at h
          obtain ⟨hpv, hpl, hpn⟩ := ih _ _ hp
          rw [hj1] at hpv hpn
          obtain ⟨r, hz, hqv, hql, hqn⟩ := n57_ok a (bget b j) ha (by rw [bgetL]; exact L_lt hb _) (by omega)
            _ bnew 0 0 q (by decide) hq
          have hz : q = r := hz
          subst hz
          have e0 : (0 : UInt64).toNat = 0 := rfl
          have e1 : (1 : UInt64).toNat = 1 := rfl
          rw [e0] at hqv hqn
          simp only [List.drop_zero, Nat.add_zero, Nat.sub_zero] at hqv hqn
          obtain ⟨m1, m2, m3⟩ := mx (a := q) (b := p) (by omega) (by omega)
          obtain ⟨s, rfl, hsv, hsl, hsn⟩ := n50_ok q p _ 1 hql hpl (by decide)
            (Nat.le_trans m1 (Nat.le_add_right _ _)) m2 _ _ 0 0 z (by decide) h
          rw [e0, e1] at hsv
          rw [e0] at hsn
          simp only [List.drop_zero, Nat.zero_add, Nat.sub_zero] at hsv hsn
          have hq0 := val_drop q 0
          simp only [List.drop_zero, Nat.zero_add] at hq0
          have hb0 := val_drop b j.toNat
          refine ⟨?_, Lim_cons (by rw [bgetL]; exact L_lt hql _) hsl, ?_⟩
          · show (bget q 0).toNat + 4294967296 * val s = _
            have e : (bget q 0).toNat = L q 0 := rfl
            have hqv' : val q = val a * L b j.toNat := hqv
            have e2 : val a * (L b j.toNat + 4294967296 * val (b.drop (j.toNat + 1))) =
                val a * L b j.toNat + 4294967296 * (val a * val (b.drop (j.toNat + 1))) := by
              rw [Nat.mul_add, Nat.mul_left_comm]
            rw [e, hsv, hb0, e2]; omega
          · show s.length + 1 ≤ _
            omega
        · simp [hf, hg] at h
      · simp [hf] at h
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt, bsz (by omega)] at hge
      simp only [Prod.mk.injEq, and_true] at h
      subst h
      rw [val_drop_ge (by omega)]
      exact ⟨by simp [val, bnew], Lim_nil, by simp [bnew]⟩

/-- mul: any non-give-up answer decodes to the product, and is limb-valid -/
theorem mul_ok {n : Nat} {a b z : Buf} (ha : Lim a) (hb : Lim b) (sz : a.length + 2 * b.length + 3 < 2 ^ 64)
    (h : n58 n a b 0 = (z, 1)) : val z = val a * val b ∧ Lim z ∧ z.length ≤ a.length + 1 + 2 * b.length := by
  simpa using n58_ok a b ha hb sz n 0 z h

end Depfree.NatBig
