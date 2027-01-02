/- Nano/Lib/MathProof: the math library `Nano/Lib/Math.lean` (nano source, route (a) of
Testing/notes/PRELUDE_MATH.md) agrees with Lean's own definitions on every input. Proof only; nothing here runs.

| nano def | Lean definition it equals |
|---|---|
| `umin a b`, `umax a b` | `min a b`, `max a b` (UInt64's `minOfLe` / `maxOfLe`) |
| `uabsdiff a b` | `max a b - min a b` |
| `upow a e` | `a ^ e.toNat` (`UInt64.pow`) |
| `ugcd a b` | `Nat.gcd a.toNat b.toNat` (130 fuel suffices: Euclid halves every two steps) |
| `usqrt v` | `Nat.sqrt v.toNat` |
| `ulog2 v` | `UInt64.log2 v` |
| `umulmod a b m`, `upowmod a e m` | `UInt64.ofNat (a.toNat * b.toNat % m.toNat)`, `UInt64.ofNat (a.toNat ^ e.toNat % m.toNat)` (also for m = 0) |
| `upopcount v`, `uclz v` | `BitVec.cpop`, `BitVec.clz` of `v.toBitVec` | -/
import Nano.Lib.Math

namespace NanoLib

theorem umin_eq (a b : UInt64) : umin a b = min a b := by
  rw [UInt64.min_def]; unfold umin
  by_cases h : a < b
  · rw [ite_eq_left h, ite_eq_left (UInt64.le_of_lt h)]
  · rw [ite_eq_right h]; by_cases h2 : a ≤ b
    · rw [ite_eq_left h2]; exact UInt64.le_antisymm (UInt64.not_lt.mp h) h2
    · rw [ite_eq_right h2]

theorem umax_eq (a b : UInt64) : umax a b = max a b := by
  rw [UInt64.max_def]; unfold umax
  by_cases h : a < b
  · rw [ite_eq_left h, ite_eq_left (UInt64.le_of_lt h)]
  · rw [ite_eq_right h]; by_cases h2 : a ≤ b
    · rw [ite_eq_left h2]; exact (UInt64.le_antisymm (UInt64.not_lt.mp h) h2).symm
    · rw [ite_eq_right h2]

theorem uabsdiff_eq (a b : UInt64) : uabsdiff a b = max a b - min a b := by
  rw [← umin_eq, ← umax_eq]; unfold uabsdiff umin umax
  by_cases h : a < b <;> simp [h]

/-- Euclid on Nat, the shape of `ugcdl` -/

def gN : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | n + 1, a, b => if b = 0 then a else gN n b (a % b)

theorem ugcdl_toNat : ∀ (n : Nat) (a b : UInt64), (ugcdl n a b).toNat = gN n a.toNat b.toNat
  | 0, a, b => rfl
  | n + 1, a, b => by
    simp only [ugcdl, gN]
    by_cases h : b = 0
    · subst h; simp
    · have h' : b.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
      have hb : (b == 0) = false := by simpa using h
      rw [hb, ite_eq_right h']; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ugcdl_toNat n, UInt64.toNat_mod]

theorem gN_gcd : ∀ (k n a b : Nat), b < 2 ^ k → 2 * k + 2 ≤ n → gN n a b = Nat.gcd a b
  | 0, n, a, b, hb, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : b = 0 := by simp at hb; omega
    subst this; simp [gN]
  | k + 1, n, a, b, hb, hn => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    by_cases h0 : b = 0
    · subst h0; simp [gN]
    have hc : a % b < b := Nat.mod_lt _ (by omega)
    rw [gN, ite_eq_right h0, gN]
    by_cases h1 : a % b = 0
    · rw [ite_eq_left h1, Nat.gcd_comm, Nat.gcd_rec, h1, Nat.gcd_zero_left]
    rw [ite_eq_right h1]
    have hd : 2 * (b % (a % b)) < b := by
      have h2 := Nat.mod_lt b (show 0 < a % b by omega)
      have h3 := Nat.mod_add_div b (a % b)
      have h4 : 1 ≤ b / (a % b) := Nat.div_pos (by omega) (by omega)
      generalize a % b = c at *
      generalize b / c = q at *
      generalize b % c = d at *
      have : c ≤ c * q := Nat.le_mul_of_pos_right c h4
      omega
    rw [gN_gcd k n (a % b) (b % (a % b)) (by rw [Nat.pow_succ] at hb; omega) (by omega)]
    rw [Nat.gcd_comm (a % b), ← Nat.gcd_rec (a % b) b, ← Nat.gcd_rec b a, Nat.gcd_comm]

theorem ugcd_toNat (a b : UInt64) : (ugcd a b).toNat = Nat.gcd a.toNat b.toNat := by
  rw [ugcd, ugcdl_toNat, gN_gcd 64 130 _ _ (UInt64.toNat_lt b) (by omega)]

theorem sqrt_unique {r x : Nat} (h1 : r * r ≤ x) (h2 : x < (r + 1) * (r + 1)) : r = Nat.sqrt x := by
  have s1 := Nat.sqrt_le x
  have s2 := Nat.lt_succ_sqrt x
  rcases Nat.lt_trichotomy r (Nat.sqrt x) with h | h | h
  · have := Nat.mul_self_le_mul_self (show r + 1 ≤ Nat.sqrt x by omega); simp only [Nat.succ_eq_add_one] at s2; omega
  · exact h
  · have := Nat.mul_self_le_mul_self (show Nat.sqrt x + 1 ≤ r by omega); simp only [Nat.succ_eq_add_one] at s2; omega

theorem usqrtl_toNat : ∀ (n : Nat) (v b r : UInt64), b.toNat = 2 ^ n / 2 → r.toNat * r.toNat ≤ v.toNat →
    v.toNat < (r.toNat + 2 ^ n) * (r.toNat + 2 ^ n) → r.toNat + 2 ^ n ≤ 2 ^ 32 →
    (usqrtl n v b r).toNat = Nat.sqrt v.toNat
  | 0, v, b, r, _, h1, h2, _ => show r.toNat = _ from sqrt_unique h1 (by simpa using h2)
  | n + 1, v, b, r, hb, h1, h2, h3 => by
    have hP : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hb' : b.toNat = 2 ^ n := by rw [hb, hP]; omega
    have ht : (r + b).toNat = r.toNat + 2 ^ n := by
      rw [UInt64.toNat_add, hb']; apply Nat.mod_eq_of_lt; omega
    have htt : ((r + b) * (r + b)).toNat = (r.toNat + 2 ^ n) * (r.toNat + 2 ^ n) := by
      rw [UInt64.toNat_mul, ht]; apply Nat.mod_eq_of_lt
      have := Nat.mul_le_mul (show r.toNat + 2 ^ n ≤ 4294967295 by omega) (show r.toNat + 2 ^ n ≤ 4294967295 by omega)
      omega
    have hb1 : (b >>> 1).toNat = 2 ^ n / 2 := by
      rw [UInt64.toNat_shiftRight, hb']; simp [Nat.shiftRight_eq_div_pow]
    simp only [usqrtl]
    by_cases h : v < (r + b) * (r + b)
    · rw [ite_eq_left h]
      have h' := UInt64.lt_iff_toNat_lt.mp h; rw [htt] at h'
      exact usqrtl_toNat n v _ r hb1 h1 h' (by omega)
    · rw [ite_eq_right h]
      have h' : ¬ v.toNat < _ := fun e => h (UInt64.lt_iff_toNat_lt.mpr e); rw [htt] at h'
      refine usqrtl_toNat n v _ _ hb1 (by rw [ht]; omega) ?_ (by rw [ht]; omega)
      rw [ht]; have : r.toNat + 2 ^ n + 2 ^ n = r.toNat + 2 ^ (n + 1) := by omega
      rw [this]; exact h2

theorem usqrt_toNat (v : UInt64) : (usqrt v).toNat = Nat.sqrt v.toNat := by
  unfold usqrt
  refine usqrtl_toNat 32 v _ 0 (by rfl) (by simp) ?_ (by simp)
  have := UInt64.toNat_lt v; simp; omega

theorem ulog2l_toNat : ∀ (n : Nat) (v a : UInt64), v.toNat < 2 ^ n → a.toNat + n < 2 ^ 64 →
    (ulog2l n v a).toNat = a.toNat + Nat.log2 v.toNat
  | 0, v, a, hv, _ => by
    have : v.toNat = 0 := by simp at hv; omega
    simp [ulog2l, this, Nat.log2_def]
  | n + 1, v, a, hv, ha => by
    simp only [ulog2l]
    by_cases h : v < 2
    · rw [ite_eq_left h]; have := UInt64.lt_iff_toNat_lt.mp h; simp at this
      rw [Nat.log2_def, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right h]; have h2 : ¬ v.toNat < 2 := fun e => h (UInt64.lt_iff_toNat_lt.mpr (by simpa using e))
      have hs : (v >>> 1).toNat = v.toNat / 2 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have ha1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [ulog2l_toNat n _ _ (by rw [hs, Nat.pow_succ] at *; omega) (by omega), hs, ha1,
        Nat.log2_def v.toNat, ite_eq_left (by omega)]
      omega

theorem ulog2_eq (v : UInt64) : ulog2 v = UInt64.log2 v := by
  apply UInt64.toNat_inj.mp
  rw [ulog2, ulog2l_toNat 64 v 0 (UInt64.toNat_lt v) (by simp)]
  simp; rfl

theorem pow_two_mul (b : UInt64) : ∀ k : Nat, (b * b) ^ k = b ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    rw [UInt64.pow_succ, pow_two_mul b k, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, UInt64.pow_succ,
      UInt64.pow_succ, UInt64.mul_assoc]

theorem bit_split (e : UInt64) : e.toNat = 2 * (e >>> 1).toNat + (e &&& 1).toNat ∧ (e &&& 1).toNat = e.toNat % 2 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_and]
  simp [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega

theorem cond_bit (e : UInt64) : ((e &&& 1) == 1) = decide (e.toNat % 2 = 1) := by
  have := (bit_split e).2
  by_cases h : e.toNat % 2 = 1
  · have : (e &&& 1) = 1 := UInt64.toNat_inj.mp (by simp [this, h])
    simp [this, h]
  · have : (e &&& 1) ≠ 1 := fun e1 => h (by rw [← (bit_split e).2, e1]; rfl)
    simp [this, h]

theorem upowl_eq : ∀ (n : Nat) (b e r : UInt64), e.toNat < 2 ^ n → upowl n b e r = r * b ^ e.toNat
  | 0, b, e, r, he => by
    have : e.toNat = 0 := by simp at he; omega
    simp [upowl, this, UInt64.pow_zero]
  | n + 1, b, e, r, he => by
    simp only [upowl]
    obtain ⟨hs, hd⟩ := bit_split e
    by_cases h0 : e = 0
    · subst h0; simp
    · have h0' : (e == 0) = false := by simpa using h0
      rw [h0']; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [upowl_eq n _ _ _ (by rw [Nat.pow_succ] at he; omega), pow_two_mul, cond_bit]
      by_cases h : e.toNat % 2 = 1
      · simp only [h, decide_true, ↓reduceIte]
        rw [hs, hd, h, UInt64.pow_succ, UInt64.mul_assoc, UInt64.mul_comm b]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hs, hd, show e.toNat % 2 = 0 by omega]; rfl

theorem upow_eq (a e : UInt64) : upow a e = a ^ e.toNat := by
  rw [upow, upowl_eq 64 a e 1 (UInt64.toNat_lt e), UInt64.one_mul]

theorem toNat_pow (a : UInt64) : ∀ k : Nat, (a ^ k).toNat = a.toNat ^ k % 2 ^ 64
  | 0 => by simp [UInt64.pow_zero]
  | k + 1 => by rw [UInt64.pow_succ, UInt64.toNat_mul, toNat_pow a k, Nat.mod_mul_mod, ← Nat.pow_succ]

theorem uaddmod_toNat (a b m : UInt64) (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (uaddmod a b m).toNat = (a.toNat + b.toNat) % m.toNat := by
  have hmb : (m - b).toNat = m.toNat - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  unfold uaddmod
  by_cases h : a < m - b
  · rw [ite_eq_left h]; have := UInt64.lt_iff_toNat_lt.mp h; rw [hmb] at this
    have := UInt64.toNat_lt m
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h]; have : ¬ a.toNat < m.toNat - b.toNat := fun e => h (UInt64.lt_iff_toNat_lt.mpr (by rw [hmb]; exact e))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hmb]; omega)), hmb,
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem umulmodl_toNat : ∀ (n : Nat) (a b m r : UInt64), a.toNat < m.toNat → r.toNat < m.toNat → b.toNat < 2 ^ n →
    (umulmodl n a b m r).toNat = (r.toNat + a.toNat * b.toNat) % m.toNat
  | 0, a, b, m, r, _, hr, hb => by
    have : b.toNat = 0 := by simp at hb; omega
    simp [umulmodl, this, Nat.mod_eq_of_lt hr]
  | n + 1, a, b, m, r, ha, hr, hb => by
    simp only [umulmodl]
    obtain ⟨hs, hd⟩ := bit_split b
    by_cases h0 : b = 0
    · subst h0; simp [Nat.mod_eq_of_lt hr]
    · have h0' : (b == 0) = false := by simpa using h0
      rw [h0']; simp only [Bool.false_eq_true, ↓reduceIte]
      have hm : 0 < m.toNat := by omega
      have ha2 := uaddmod_toNat a a m ha ha
      rw [cond_bit]
      by_cases h : b.toNat % 2 = 1
      · simp only [h, decide_true, ↓reduceIte]
        have hr2 := uaddmod_toNat r a m hr ha
        rw [umulmodl_toNat n _ _ _ _ (by rw [ha2]; exact Nat.mod_lt _ hm) (by rw [hr2]; exact Nat.mod_lt _ hm)
          (by rw [Nat.pow_succ] at hb; omega), ha2, hr2]
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mul_mod, ← Nat.add_mod, hs, hd, h]
        congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_left_comm a.toNat 2]; omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [umulmodl_toNat n _ _ _ _ (by rw [ha2]; exact Nat.mod_lt _ hm) hr
          (by rw [Nat.pow_succ] at hb; omega), ha2]
        rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, hs, hd, show b.toNat % 2 = 0 by omega]
        congr 1; rw [Nat.add_mul, Nat.add_zero, Nat.mul_left_comm a.toNat 2]; omega

theorem umulmod_eq (a b m : UInt64) : umulmod a b m = UInt64.ofNat (a.toNat * b.toNat % m.toNat) := by
  apply UInt64.toNat_inj.mp; unfold umulmod
  by_cases h : m = 0
  · subst h; simp [UInt64.toNat_mul]
  · have h' : (m == 0) = false := by simpa using h
    have hm : 0 < m.toNat := by
      have : m.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e)); omega
    rw [h']; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [umulmodl_toNat 64 _ _ _ _ (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hm) (by simpa using hm)
      (UInt64.toNat_lt b), UInt64.toNat_mod]
    simp only [UInt64.toNat_zero, Nat.zero_add, Nat.mod_mul_mod, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (Nat.le_of_lt (UInt64.toNat_lt m)))]

theorem umulmod_toNat (a b m : UInt64) (hm : 0 < m.toNat) : (umulmod a b m).toNat = a.toNat * b.toNat % m.toNat := by
  rw [umulmod_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (Nat.le_of_lt (UInt64.toNat_lt m)))

theorem upowmodl_toNat : ∀ (n : Nat) (b e m r : UInt64), 0 < m.toNat → r.toNat < m.toNat → e.toNat < 2 ^ n →
    (upowmodl n b e m r).toNat = r.toNat * b.toNat ^ e.toNat % m.toNat
  | 0, b, e, m, r, _, hr, he => by
    have : e.toNat = 0 := by simp at he; omega
    simp [upowmodl, this, Nat.mod_eq_of_lt hr]
  | n + 1, b, e, m, r, hm, hr, he => by
    simp only [upowmodl]
    obtain ⟨hs, hd⟩ := bit_split e
    by_cases h0 : e = 0
    · subst h0; simp [Nat.mod_eq_of_lt hr]
    · have h0' : (e == 0) = false := by simpa using h0
      rw [h0']; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cond_bit]
      have he' : (e >>> 1).toNat < 2 ^ n := by rw [Nat.pow_succ] at he; omega
      by_cases h : e.toNat % 2 = 1
      · simp only [h, decide_true, ↓reduceIte]
        rw [upowmodl_toNat n _ _ _ _ hm (by rw [umulmod_toNat _ _ _ hm]; exact Nat.mod_lt _ hm) he',
          umulmod_toNat _ _ _ hm, umulmod_toNat _ _ _ hm]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, hs, hd, h,
          ← Nat.pow_two, ← Nat.pow_mul, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (b.toNat ^ _) b.toNat]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [upowmodl_toNat n _ _ _ _ hm hr he', umulmod_toNat _ _ _ hm]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, hs, hd,
          show e.toNat % 2 = 0 by omega, Nat.add_zero, ← Nat.pow_two, ← Nat.pow_mul]

theorem upowmod_eq (a e m : UInt64) : upowmod a e m = UInt64.ofNat (a.toNat ^ e.toNat % m.toNat) := by
  apply UInt64.toNat_inj.mp; unfold upowmod
  by_cases h : m = 0
  · subst h; simp [upow_eq, toNat_pow]
  · have h' : (m == 0) = false := by simpa using h
    have hm : 0 < m.toNat := by
      have : m.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e)); omega
    rw [h']; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [upowmodl_toNat 64 _ _ _ _ hm (by rw [UInt64.toNat_mod]; exact Nat.mod_lt _ hm) (UInt64.toNat_lt e),
      UInt64.toNat_mod, UInt64.toNat_mod, UInt64.toNat_ofNat', UInt64.toNat_one,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hm) (Nat.le_of_lt (UInt64.toNat_lt m)))]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.one_mul]

theorem top_bit (v : UInt64) (s : Nat) (hs : s ≤ 63) :
    ((v <<< UInt64.ofNat s) >>> 63).toNat = (v.toBitVec.getLsbD (63 - s)).toNat := by
  have hs' : (UInt64.ofNat s).toNat % 64 = s := by simp; omega
  rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, hs']
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (63 : UInt64).toNat % 64 = 63 from rfl]
  rw [show (2 : Nat) ^ 64 = 2 ^ 63 * 2 by rfl, Nat.mod_mul_right_div_self,
    show (2 : Nat) ^ 63 = 2 ^ s * 2 ^ (63 - s) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mul_comm (2 ^ s), Nat.mul_div_mul_right _ _ (Nat.two_pow_pos s)]
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, UInt64.toNat_toBitVec]
  rcases Nat.mod_two_eq_zero_or_one (v.toNat / 2 ^ (63 - s)) with h | h <;> simp [h]

theorem shl_succ (v : UInt64) (s : Nat) (hs : s + 1 ≤ 63) :
    (v <<< UInt64.ofNat s) <<< 1 = v <<< UInt64.ofNat (s + 1) := by
  apply UInt64.toNat_inj.mp
  have h1 : (UInt64.ofNat s).toNat % 64 = s := by simp; omega
  have h2 : (UInt64.ofNat (s + 1)).toNat % 64 = s + 1 := by simp; omega
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, h1, h2,
    show (1 : UInt64).toNat % 64 = 1 from rfl]
  simp only [Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_succ]

theorem upopl_toNat (v : UInt64) (j : Nat) : ∀ (a : UInt64), j ≤ 64 → a.toNat + j < 2 ^ 64 →
    (upopl j (v <<< UInt64.ofNat (64 - j)) a).toNat = BitVec.cpopNatRec v.toBitVec j a.toNat := by
  induction j with
  | zero => intro a _ _; rfl
  | succ j ih =>
    intro a hj ha
    have hb := top_bit v (63 - j) (by omega)
    rw [show 63 - (63 - j) = j by omega] at hb
    have hb1 : (v.toBitVec.getLsbD j).toNat ≤ 1 := by cases v.toBitVec.getLsbD j <;> simp
    have hadd : (a + (v <<< UInt64.ofNat (63 - j) >>> 63)).toNat = a.toNat + (v.toBitVec.getLsbD j).toNat := by
      rw [UInt64.toNat_add, hb]; apply Nat.mod_eq_of_lt; omega
    show (upopl j _ _).toNat = BitVec.cpopNatRec v.toBitVec j (a.toNat + (v.toBitVec.getLsbD j).toNat)
    rw [show 64 - (j + 1) = 63 - j by omega]
    cases j with
    | zero => simp only [upopl]; rw [hadd]; rfl
    | succ j =>
      rw [shl_succ v (63 - (j + 1)) (by omega), show 63 - (j + 1) + 1 = 64 - (j + 1) by omega,
        ih _ (by omega) (by rw [hadd]; omega), hadd]

theorem cpop_le (x : BitVec 64) : ∀ (n acc : Nat), BitVec.cpopNatRec x n acc ≤ acc + n
  | 0, acc => by simp [BitVec.cpopNatRec]
  | n + 1, acc => by
    have := cpop_le x n (acc + (x.getLsbD n).toNat)
    have : (x.getLsbD n).toNat ≤ 1 := by cases x.getLsbD n <;> simp
    show BitVec.cpopNatRec x n _ ≤ _; omega

theorem upopcount_eq (v : UInt64) : upopcount v = UInt64.ofBitVec v.toBitVec.cpop := by
  apply UInt64.toNat_inj.mp
  have := upopl_toNat v 64 0 (by omega) (by simp)
  simp only [show 64 - 64 = 0 by rfl, show (UInt64.ofNat 0) = 0 from rfl, UInt64.shiftLeft_zero] at this
  rw [upopcount, this]
  simp only [BitVec.cpop, UInt64.toNat_ofBitVec, BitVec.toNat_ofNat, UInt64.toNat_zero]
  have := cpop_le v.toBitVec 64 0
  rw [Nat.mod_eq_of_lt (by omega)]

theorem top_bit_cond (v : UInt64) (s : Nat) (hs : s ≤ 63) :
    ((v <<< UInt64.ofNat s) >>> 63 == 1) = v.toBitVec.getLsbD (63 - s) := by
  have h := top_bit v s hs
  cases hb : v.toBitVec.getLsbD (63 - s)
  · rw [hb] at h; have : (v <<< UInt64.ofNat s) >>> 63 ≠ 1 := fun e => by rw [e] at h; simp at h
    simpa using this
  · rw [hb] at h; have : (v <<< UInt64.ofNat s) >>> 63 = 1 := UInt64.toNat_inj.mp (by simpa using h)
    simp [this]

theorem uclzl_toNat (v : UInt64) (j : Nat) : ∀ (c : UInt64), j ≤ 63 → c.toNat = 63 - j →
    (uclzl (j + 1) (v <<< UInt64.ofNat (63 - j)) c).toNat = (BitVec.clzAuxRec v.toBitVec j).toNat := by
  induction j with
  | zero =>
    intro c _ hc
    simp only [uclzl, BitVec.clzAuxRec, top_bit_cond v 63 (by omega)]
    cases v.toBitVec.getLsbD 0
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [UInt64.toNat_add, hc]; rfl
    · simp only [↓reduceIte]; rw [hc]; rfl
  | succ j ih =>
    intro c hj hc
    simp only [uclzl, BitVec.clzAuxRec, top_bit_cond v (63 - (j + 1)) (by omega),
      show 63 - (63 - (j + 1)) = j + 1 by omega]
    cases v.toBitVec.getLsbD (j + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [shl_succ v _ (by omega), show 63 - (j + 1) + 1 = 63 - j by omega]
      exact ih _ (by omega) (by rw [UInt64.toNat_add, hc]; simp; omega)
    · simp only [↓reduceIte]; rw [hc, BitVec.toNat_ofNat]; omega

theorem uclz_eq (v : UInt64) : uclz v = UInt64.ofBitVec v.toBitVec.clz := by
  apply UInt64.toNat_inj.mp
  have := uclzl_toNat v 63 0 (by omega) rfl
  simp only [show 63 - 63 = 0 by rfl, show (UInt64.ofNat 0) = 0 from rfl, UInt64.shiftLeft_zero] at this
  rw [uclz, this, UInt64.toNat_ofBitVec, BitVec.clz_eq_clzAuxRec]

end NanoLib
