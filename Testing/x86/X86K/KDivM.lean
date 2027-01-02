/- The D1 division routine's mathematics (no machine): the shift-subtract loop `dloop` over bits 63..0 computes the
unsigned quotient and remainder, with `divu`/`remu`'s values for a zero divisor (all ones / the dividend). -/
import X86K.XSem
set_option autoImplicit false
namespace X86K

/-- one iteration at bit `k`: q := 2q; if the remainder's bits from `k` reach `b`, subtract `b·2^k` and set q's bit -/
def dstep (b : UInt64) (k : Nat) (qr : UInt64 × UInt64) : UInt64 × UInt64 :=
  if qr.2 >>> k.toUInt64 < b then (qr.1 + qr.1, qr.2) else (qr.1 + qr.1 + 1, qr.2 - (b <<< k.toUInt64))

/-- bits `j − 1` down to 0 -/
def dloop (b : UInt64) : Nat → UInt64 × UInt64 → UInt64 × UInt64
  | 0, qr => qr
  | j + 1, qr => dloop b j (dstep b j qr)

/-- the loop invariant with `j` bits left -/
def DInv (a b : UInt64) (j : Nat) (q r : UInt64) : Prop :=
  (0 < b.toNat → q.toNat = a.toNat / 2 ^ j / b.toNat ∧ r.toNat = a.toNat / 2 ^ j % b.toNat * 2 ^ j + a.toNat % 2 ^ j) ∧
  (b.toNat = 0 → q.toNat = 2 ^ (64 - j) - 1 ∧ r = a)

theorem two_pow_pos' (j : Nat) : 0 < 2 ^ j := Nat.two_pow_pos j

theorem dstep_inv (a b : UInt64) (j : Nat) (hj : j < 64) (q r : UInt64) (h : DInv a b (j + 1) q r) :
    DInv a b j (dstep b j (q, r)).1 (dstep b j (q, r)).2 := by
  have hA := a.toNat_lt
  have hq := q.toNat_lt
  have hr := r.toNat_lt
  have hD := two_pow_pos' j
  have hDD : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  have hsh : ∀ vl : UInt64, (vl >>> j.toUInt64).toNat = vl.toNat / 2 ^ j := by
    intro vl
    have e : j.toUInt64.toNat % 64 = j := by simp; omega
    rw [UInt64.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow]
  -- A / 2^j, A / 2^(j+1), A % 2^(j+1)
  have e1 : a.toNat / 2 ^ (j + 1) = a.toNat / 2 ^ j / 2 := by rw [hDD, Nat.mul_comm, Nat.div_div_eq_div_mul]
  have e2 : a.toNat % 2 ^ (j + 1) = a.toNat % 2 ^ j + 2 ^ j * (a.toNat / 2 ^ j % 2) := by
    rw [hDD, Nat.mul_comm, Nat.mod_mul]
  have hlt : a.toNat % 2 ^ j < 2 ^ j := Nat.mod_lt _ hD
  constructor
  · intro hb
    obtain ⟨h1, h2⟩ := h.1 hb
    generalize hx : a.toNat / 2 ^ j = x at *
    generalize hy : a.toNat % 2 ^ j = y at *
    generalize hP : 2 ^ j = P at *
    rw [e1] at h1; rw [e1, e2, hDD] at h2
    generalize hm : x / 2 % b.toNat = m at *
    generalize hQ : x / 2 / b.toNat = Q at *
    have hmB : m < b.toNat := by rw [← hm]; exact Nat.mod_lt _ hb
    have hxd : x = 2 * (x / 2) + x % 2 := by omega
    have hdm : x / 2 = Q * b.toNat + m := by rw [← hQ, ← hm, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have hx2 : x % 2 < 2 := Nat.mod_lt _ (by decide)
    -- the remainder's bits from j
    have hT : r.toNat / P = 2 * m + x % 2 := by
      rw [h2, show m * (2 * P) + (y + P * (x % 2)) = P * (2 * m + x % 2) + y by grind]
      rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hlt]; omega
    have dm : ∀ K T, T < b.toNat → (b.toNat * K + T) / b.toNat = K ∧ (b.toNat * K + T) % b.toNat = T :=
      fun K T hT => ⟨by rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hT]; omega, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hT]⟩
    have hQx : Q ≤ x / 2 := by rw [← hQ]; exact Nat.div_le_self _ _
    have hx64 : x < 2 ^ 64 := by rw [← hx]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA
    simp only [dstep]
    split
    · rename_i hc
      rw [UInt64.lt_iff_toNat_lt, hsh, hT] at hc
      have ex : x = b.toNat * (2 * Q) + (2 * m + x % 2) := by grind
      obtain ⟨d1, d2⟩ := dm (2 * Q) (2 * m + x % 2) hc
      rw [← ex] at d1 d2
      refine ⟨?_, ?_⟩
      · rw [UInt64.toNat_add, h1, d1]; omega
      · rw [h2, d2]; grind
    · rename_i hc
      rw [UInt64.lt_iff_toNat_lt, hsh, hT] at hc
      have ex : x = b.toNat * (2 * Q + 1) + (2 * m + x % 2 - b.toNat) := by grind
      obtain ⟨d1, d2⟩ := dm (2 * Q + 1) (2 * m + x % 2 - b.toNat) (by omega)
      rw [← ex] at d1 d2
      have hle : b.toNat * P ≤ r.toNat := by
        rw [h2]
        have : b.toNat ≤ 2 * m + x % 2 := by omega
        have := Nat.mul_le_mul_right P this
        grind
      have hbP : (b <<< j.toUInt64).toNat = b.toNat * P := by
        rw [UInt64.toNat_shiftLeft]
        have : j.toUInt64.toNat % 64 = j := by simp; omega
        rw [this, Nat.shiftLeft_eq, hP]
        apply Nat.mod_eq_of_lt; omega
      refine ⟨?_, ?_⟩
      · rw [UInt64.toNat_add, UInt64.toNat_add, h1, d1]; simp; omega
      · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hbP]; exact hle), hbP, h2, d2]
        have e3 : m * (2 * P) + P * (x % 2) = (2 * m + x % 2) * P := by grind
        have e4 : (2 * m + x % 2 - b.toNat) * P = (2 * m + x % 2) * P - b.toNat * P := Nat.sub_mul _ _ _
        have e5 : b.toNat * P ≤ (2 * m + x % 2) * P := Nat.mul_le_mul_right P (by omega)
        rw [e4]
        generalize (2 * m + x % 2) * P = U at e3 e5 ⊢
        generalize b.toNat * P = V at e5 ⊢
        generalize m * (2 * P) = W at e3 ⊢
        generalize P * (x % 2) = Z at e3 ⊢
        omega
  · intro hb
    obtain ⟨h1, h2⟩ := h.2 hb
    have hb0 : b = 0 := UInt64.toNat_inj.1 (by simpa using hb)
    subst hb0
    simp only [dstep, show ¬ (r >>> j.toUInt64 < 0) from fun h => by simp [UInt64.lt_iff_toNat_lt] at h, ite_false]
    refine ⟨?_, ?_⟩
    · rw [UInt64.toNat_add, UInt64.toNat_add, h1]
      have e0 : 64 - (j + 1) = 63 - j := by omega
      have e : 2 ^ (64 - j) = 2 * 2 ^ (63 - j) := by
        rw [show 64 - j = 63 - j + 1 by omega, Nat.pow_succ]; omega
      rw [e0, e]
      have := Nat.two_pow_pos (63 - j)
      have : 2 ^ (63 - j) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      simp; omega
    · simp [h2]

/-- **the loop computes `divu` / `remu`** -/
theorem dloop_inv (a b : UInt64) : ∀ j, j ≤ 64 → ∀ q r, DInv a b j q r → DInv a b 0 (dloop b j (q, r)).1 (dloop b j (q, r)).2
  | 0, _, q, r, h => h
  | j + 1, hj, q, r, h => by
    have h' := dstep_inv a b j (by omega) q r h
    exact dloop_inv a b j (by omega) _ _ h'

theorem dloop_div (a b : UInt64) : dloop b 64 (0, a) = (divX 1 a b, divX 0 a b) := by
  have h0 : DInv a b 64 0 a := by
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨by simp, rfl⟩⟩
    · have := a.toNat_lt; simp [Nat.div_eq_of_lt this]
    · have := a.toNat_lt; simp [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
  have h := dloop_inv a b 64 (Nat.le_refl _) 0 a h0
  generalize dloop b 64 (0, a) = p at h ⊢
  obtain ⟨q, r⟩ := p
  simp only [DInv, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Nat.sub_zero] at h
  by_cases hb : b.toNat = 0
  · obtain ⟨h1, h2⟩ := h.2 hb
    have hb0 : b = 0 := UInt64.toNat_inj.1 (by simpa using hb)
    subst hb0
    simp only [divX, ite_true, ite_eq_left rfl, Prod.mk.injEq]
    refine ⟨UInt64.toNat_inj.1 (by rw [h1]; decide), by rw [h2]; simp⟩
  · obtain ⟨h1, h2⟩ := h.1 (by omega)
    have hb0 : b ≠ 0 := fun e => hb (by rw [e]; rfl)
    simp only [divX, ite_true, ite_eq_right hb0, Prod.mk.injEq, show ¬ (0 : Nat) = 1 from by decide, ite_false]
    refine ⟨UInt64.toNat_inj.1 (by rw [h1, UInt64.toNat_div]), UInt64.toNat_inj.1 (by rw [h2, UInt64.toNat_mod])⟩

end X86K
