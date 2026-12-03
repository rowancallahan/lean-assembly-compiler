import Depfree.NatBigMul
import Depfree.NatBigDiv

/-! DEPFREE M4 groundwork: bignum `shiftL` / `shiftR` by a one-word shift amount `s`, through `2^s`:
`n68 s` builds `2^s` (`s >>> 5` zero limbs, then the limb `2^(s &&& 31)` by the doubling loop `n73`: nano's `<<<`
and `>>>` take a LITERAL amount only), `n69 a s = a * 2^s` (mul, `n58`),
`n70 a s = a / 2^s` (divmod, `n59`). Simple, not fast. A caller with a bignum shift amount gives up unless it is
one limb. -/

set_option linter.unusedVariables false

-- nk:begin
def n67 : Nat → Buf → UInt64 → Buf × UInt64
  | 0, o, k => (o, 0)
  | n + 1, o, k => if k == 0 then (o, 1) else n67 n (bpush o 0) (k - 1)

def n73 : Nat → UInt64 → UInt64 → UInt64
  | 0, v, t => v
  | n + 1, v, t => if t == 0 then v else n73 n (v + v) (t - 1)

def n68 (s : UInt64) : Buf × UInt64 :=
  let (o, f) := n67 4294967296 bnew (s >>> 5);
  (bpush o (n73 32 1 (s &&& 31)), f)

def n71 (a p : Buf) (f : UInt64) : Buf × UInt64 :=
  if f == 1 then n58 4294967296 a p 0 else (bnew, 0)

def n69 (a : Buf) (s : UInt64) : Buf × UInt64 :=
  let (p, f) := n68 s;
  n71 a p f

def n72 (a p : Buf) (f l : UInt64) : Buf × UInt64 :=
  if f == 1 then
    (let (q, w) := n59 4294967296 a p l;
    let (r, g) := w;
    (q, g))
  else (bnew, 0)

def n70 (a : Buf) (s : UInt64) : Buf × UInt64 :=
  let (p, f) := n68 s;
  let l := n56 p a;
  n72 a p f l
-- nk:end

namespace Depfree.NatBig

theorem val_zeros (k : Nat) (r : Buf) : val (List.replicate k 0 ++ r) = 2 ^ (32 * k) * val r := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e0 : (0 : UInt64).toNat = 0 := rfl
    rw [List.replicate_succ, List.cons_append]
    simp only [val]
    rw [ih, e0, Nat.mul_succ, Nat.pow_add, Nat.mul_right_comm]
    omega

theorem Lim_zeros (k : Nat) {r : Buf} (hr : Lim r) : Lim (List.replicate k 0 ++ r) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · rw [List.eq_of_mem_replicate h]; decide
  · exact hr x h

theorem n67_ok : ∀ (n : Nat) (o : Buf) (k : UInt64) (z : Buf), n67 n o k = (z, 1) →
    z = o ++ List.replicate k.toNat 0 := by
  intro n
  induction n with
  | zero => intro o k z h; simp [n67] at h
  | succ n ih =>
    intro o k z h
    simp only [n67] at h
    by_cases hk : k = 0
    · subst hk
      simp only [beq_self_eq_true, ite_true, Prod.mk.injEq, and_true] at h
      subst h; simp
    · have hk' : (k == 0) = false := by simp [hk]
      rw [hk'] at h
      simp only [Bool.false_eq_true, ite_false] at h
      have hpos : 0 < k.toNat := by
        rcases Nat.eq_zero_or_pos k.toNat with h0 | h0
        · exact absurd (UInt64.toNat_inj.mp h0) hk
        · exact h0
      have hk1 : (k - 1).toNat = k.toNat - 1 := by
        have e1 : (1 : UInt64).toNat = 1 := rfl
        have := k.toNat_lt
        rw [UInt64.toNat_sub, e1]; omega
      rw [ih _ _ _ h, hk1]
      have : k.toNat = (k.toNat - 1) + 1 := by omega
      conv => rhs; rw [this, List.replicate_succ]
      simp [bpush]

/-- `n73 n v t = v * 2^t` (doubling), given enough fuel and no overflow -/
theorem n73_ok : ∀ (n : Nat) (v t : UInt64), t.toNat ≤ n → v.toNat * 2 ^ t.toNat < 2 ^ 64 →
    (n73 n v t).toNat = v.toNat * 2 ^ t.toNat := by
  intro n
  induction n with
  | zero => intro v t ht hb; have : t.toNat = 0 := by omega
            simp [n73, this]
  | succ n ih =>
    intro v t ht hb
    simp only [n73]
    by_cases hk : t = 0
    · subst hk; simp
    · have hk' : (t == 0) = false := by simp [hk]
      rw [hk']
      simp only [Bool.false_eq_true, ite_false]
      have hpos : 0 < t.toNat := by
        rcases Nat.eq_zero_or_pos t.toNat with h0 | h0
        · exact absurd (UInt64.toNat_inj.mp h0) hk
        · exact h0
      have hk1 : (t - 1).toNat = t.toNat - 1 := by
        have e1 : (1 : UInt64).toNat = 1 := rfl
        have := t.toNat_lt
        rw [UInt64.toNat_sub, e1]; omega
      have e : 2 ^ t.toNat = 2 * 2 ^ (t.toNat - 1) := by
        have : t.toNat = (t.toNat - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
      have e2 : v.toNat * (2 * 2 ^ (t.toNat - 1)) = (v.toNat + v.toNat) * 2 ^ (t.toNat - 1) := by
        rw [Nat.mul_left_comm, Nat.add_mul, Nat.two_mul]
      rw [e, e2] at hb ⊢
      have hP : 0 < 2 ^ (t.toNat - 1) := Nat.pow_pos (by decide)
      have hv2 : (v + v).toNat = v.toNat + v.toNat := by
        rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt
        have : v.toNat + v.toNat ≤ (v.toNat + v.toNat) * 2 ^ (t.toNat - 1) := Nat.le_mul_of_pos_right _ hP
        omega
      rw [ih _ _ (by omega) (by rw [hk1, hv2]; exact hb), hk1, hv2]

/-- `n68 s` is `2^s` -/
theorem n68_ok {s : UInt64} {p : Buf} (h : n68 s = (p, 1)) :
    val p = 2 ^ s.toNat ∧ Lim p ∧ p.length = s.toNat / 32 + 1 := by
  simp only [n68] at h
  generalize hq : n67 4294967296 bnew (s >>> 5) = Q at h
  obtain ⟨o, f⟩ := Q
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have ho := n67_ok _ _ _ _ hq
  have hk : (s >>> 5).toNat = s.toNat / 32 := by
    rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ 5
  have hj : (s &&& 31).toNat = s.toNat % 32 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have hlt : s.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hp : 2 ^ (s.toNat % 32) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hlt
  have ht : (n73 32 1 (s &&& 31)).toNat = 2 ^ (s.toNat % 32) := by
    have e1 : (1 : UInt64).toNat = 1 := rfl
    rw [n73_ok 32 1 _ (by rw [hj]; omega) (by rw [hj, e1, Nat.one_mul]; exact Nat.lt_trans hp (by decide)),
      hj, e1, Nat.one_mul]
  have eo : (bnew : Buf) ++ List.replicate (s >>> 5).toNat 0 = List.replicate (s.toNat / 32) 0 := by rw [hk]; rfl
  rw [ho, eo]
  have e : bpush (List.replicate (s.toNat / 32) 0) (n73 32 1 (s &&& 31)) =
      List.replicate (s.toNat / 32) 0 ++ [n73 32 1 (s &&& 31)] := rfl
  rw [e]
  refine ⟨?_, Lim_zeros _ (Lim_cons (by rw [ht]; omega) Lim_nil), by simp⟩
  rw [val_zeros]
  simp only [val]
  rw [ht, Nat.mul_zero, Nat.add_zero, ← Nat.pow_add, Nat.div_add_mod]

/-- shiftL: any non-give-up answer decodes to `val a <<< s` -/
theorem shiftL_ok {a z : Buf} {s : UInt64} (ha : Lim a) (sa : a.length < 2 ^ 62) (h : n69 a s = (z, 1)) :
    val z = val a <<< s.toNat ∧ Lim z := by
  simp only [n69] at h
  generalize hp : n68 s = P at h
  obtain ⟨p, f⟩ := P
  dsimp only at h
  simp only [n71] at h
  by_cases hf : f = 1
  · subst hf
    simp only [beq_self_eq_true, ite_true] at h
    obtain ⟨hpv, hpl, hpn⟩ := n68_ok hp
    have := s.toNat_lt
    obtain ⟨hv, hl, _⟩ := mul_ok ha hpl (by omega) h
    exact ⟨by rw [hv, hpv, Nat.shiftLeft_eq], hl⟩
  · simp [hf] at h

/-- shiftR: any non-give-up answer decodes to `val a >>> s` -/
theorem shiftR_ok {a z : Buf} {s : UInt64} (ha : Lim a) (sa : a.length < 2 ^ 64) (h : n70 a s = (z, 1)) :
    val z = val a >>> s.toNat ∧ Lim z := by
  simp only [n70] at h
  generalize hp : n68 s = P at h
  obtain ⟨p, f⟩ := P
  dsimp only at h
  simp only [n72] at h
  by_cases hf : f = 1
  · subst hf
    simp only [beq_self_eq_true, ite_true] at h
    generalize hm : n59 4294967296 a p (n56 p a) = M at h
    obtain ⟨q, r, g⟩ := M
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hpv, hpl, hpn⟩ := n68_ok hp
    have := s.toNat_lt
    obtain ⟨hv, _, hl, _⟩ := divmod_ok ha hpl sa (by omega) hm
    exact ⟨by rw [hv, hpv, Nat.shiftRight_eq_div_pow], hl⟩
  · simp [hf] at h

end Depfree.NatBig
