import Depfree.NatBig

/-! DEPFREE M4 groundwork: refinement of the limb-wise bignum `land`/`lor`/`xor` of NatBig.lean
(`n66 a b t`, `t` = 0 and, 1 or, otherwise xor; nano's lexer has no `^^^`, so xor is encoded, see `xor_enc`). -/

set_option linter.unusedVariables false

namespace Depfree.NatBig

/-- the `Nat` op selected by `t` -/
def bop (t : UInt64) (u v : Nat) : Nat := if t = 0 then u &&& v else if t = 1 then u ||| v else u ^^^ v

theorem split_bop (t : UInt64) {x y u v : Nat} (hx : x < 4294967296) (hy : y < 4294967296) :
    bop t (x + 4294967296 * u) (y + 4294967296 * v) = bop t x y + 4294967296 * bop t u v ∧ bop t x y < 4294967296 := by
  have e : (4294967296 : Nat) = 2 ^ 32 := by decide
  rw [e] at hx hy ⊢
  have h1 : x &&& y < 2 ^ 32 := Nat.and_lt_two_pow _ hy
  have h2 : x ||| y < 2 ^ 32 := Nat.or_lt_two_pow hx hy
  have h3 : x ^^^ y < 2 ^ 32 := Nat.xor_lt_two_pow hx hy
  unfold bop
  split
  · refine ⟨?_, h1⟩
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x &&& y)]
    simp only [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
      Nat.testBit_two_pow_mul_add _ h1]
    split <;> rfl
  · split
    · refine ⟨?_, h2⟩
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x ||| y)]
      simp only [Nat.testBit_or, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
        Nat.testBit_two_pow_mul_add _ h2]
      split <;> rfl
    · refine ⟨?_, h3⟩
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.add_comm x, Nat.add_comm y, Nat.add_comm (x ^^^ y)]
      simp only [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
        Nat.testBit_two_pow_mul_add _ h3]
      split <;> rfl

/-- nano has no `^^^`: on 32-bit limbs, xor is `(x ||| y) &&& ~(x &&& y)` with `~z = 2^32 - 1 - z` -/
theorem xor_enc {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (x ||| y) &&& (4294967295 - (x &&& y)) = x ^^^ y := by
  have h1 : x &&& y < 2 ^ 32 := Nat.and_lt_two_pow _ hy
  have e : 4294967295 - (x &&& y) = 2 ^ 32 - ((x &&& y) + 1) := by omega
  rw [e]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_succ h1]
  by_cases hj : j < 32
  · simp only [hj, decide_true, Bool.true_and]
    cases x.testBit j <;> cases y.testBit j <;> rfl
  · have hp : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have tx : x.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hp)
    have ty : y.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hp)
    simp [tx, ty]

theorem limb_bop (t x y : UInt64) (hx : x.toNat < 4294967296) (hy : y.toNat < 4294967296) :
    (if t == 0 then x &&& y else if t == 1 then x ||| y else (x ||| y) &&& (4294967295 - (x &&& y))).toNat =
      bop t x.toNat y.toNat := by
  unfold bop
  by_cases h0 : t = 0
  · simp [h0]
  · by_cases h1 : t = 1
    · simp [h1]
    · have h0' : (t == 0) = false := by simp [h0]
      have h1' : (t == 1) = false := by simp [h1]
      rw [h0', h1', if_neg h0, if_neg h1]
      simp only [Bool.false_eq_true, ite_false]
      have ha : x.toNat &&& y.toNat < 2 ^ 32 := Nat.and_lt_two_pow _ hy
      have hs : ((4294967295 : UInt64) - (x &&& y)).toNat = 4294967295 - (x.toNat &&& y.toNat) := by
        have e : (4294967295 : UInt64).toNat = 4294967295 := rfl
        rw [UInt64.toNat_sub, UInt64.toNat_and, e]; omega
      rw [UInt64.toNat_and, UInt64.toNat_or, hs]
      exact xor_enc hx hy

theorem n65_ok (a b : Buf) (m t : UInt64) (ha : Lim a) (hb : Lim b) (hla : a.length ≤ m.toNat) (hlb : b.length ≤ m.toNat) :
    ∀ (n : Nat) (o : Buf) (i : UInt64) (z : Buf), n65 n a b o i m t = (z, 1) →
      ∃ r, z = o ++ r ∧ val r = bop t (val (a.drop i.toNat)) (val (b.drop i.toNat)) ∧ Lim r ∧
        r.length = m.toNat - i.toNat := by
  intro n
  induction n with
  | zero => intro o i z h; simp [n65] at h
  | succ n ih =>
    intro o i z h
    simp only [n65] at h
    split at h
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      have hx := L_lt ha i.toNat
      have hy := L_lt hb i.toNat
      have hi1 := toNat_succ hlt
      obtain ⟨r, rfl, hv, hl, hn⟩ := ih _ _ _ h
      rw [hi1] at hv hn
      obtain ⟨hs, hlt2⟩ := split_bop t (u := val (a.drop (i.toNat + 1))) (v := val (b.drop (i.toNat + 1))) hx hy
      have hd := limb_bop t (bget a i) (bget b i) hx hy
      rw [bgetL, bgetL] at hd
      refine ⟨(if t == 0 then bget a i &&& bget b i else if t == 1 then bget a i ||| bget b i
        else (bget a i ||| bget b i) &&& (4294967295 - (bget a i &&& bget b i))) :: r,
        by simp [bpush], ?_, Lim_cons (by rw [hd]; exact hlt2) hl, by simp; omega⟩
      rw [val_drop a, val_drop b, hs]
      simp only [val]
      rw [hv, hd]
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt] at hge
      simp only [Prod.mk.injEq, and_true] at h
      subst h
      refine ⟨[], by simp, ?_, Lim_nil, by simp; omega⟩
      rw [val_drop_ge (by omega), val_drop_ge (by omega)]
      unfold bop; simp [val]

/-- land / lor / xor: any non-give-up answer decodes to the `Nat` op -/
theorem bitop_ok {a b z : Buf} {t : UInt64} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n66 a b t = (z, 1)) : val z = bop t (val a) (val b) ∧ Lim z ∧ z.length ≤ max a.length b.length := by
  obtain ⟨m1, m2, m3⟩ := mx sa sb
  obtain ⟨r, hz, hv, hl, hn⟩ := n65_ok a b _ t ha hb m1 m2 _ bnew 0 z h
  have hz : z = r := hz
  subst hz
  have e0 : (0 : UInt64).toNat = 0 := rfl
  rw [e0] at hv hn
  simp only [List.drop_zero] at hv
  exact ⟨hv, hl, by omega⟩

theorem land_ok {a b z : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n66 a b 0 = (z, 1)) : val z = val a &&& val b ∧ Lim z := ⟨(bitop_ok ha hb sa sb h).1, (bitop_ok ha hb sa sb h).2.1⟩

theorem lor_ok {a b z : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n66 a b 1 = (z, 1)) : val z = val a ||| val b ∧ Lim z := ⟨(bitop_ok ha hb sa sb h).1, (bitop_ok ha hb sa sb h).2.1⟩

theorem xor_ok {a b z : Buf} (ha : Lim a) (hb : Lim b) (sa : a.length < 2 ^ 64) (sb : b.length < 2 ^ 64)
    (h : n66 a b 2 = (z, 1)) : val z = val a ^^^ val b ∧ Lim z := ⟨(bitop_ok ha hb sa sb h).1, (bitop_ok ha hb sa sb h).2.1⟩

end Depfree.NatBig
