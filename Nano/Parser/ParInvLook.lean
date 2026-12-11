/- Nano/Parser/ParInvLook: `v208` (G5 lookahead after a self-call: an operator or a comma follows, skipping `)`) = Layer 2's `opNext`. -/
import Nano.Parser.ParInvBuild
namespace ParInv
open C BufL ParSpec ParRun

/-- one keyword token after a self-call: `v208`'s test = `opNext`'s (an operator tag, or `,` = 15) -/
theorem kw_look (t : UInt64) : (if y8 t == 0 then (if t == k40 then (1 : UInt64) else 0) else 1) =
    if (t.toNat = 26 ∨ t.toNat = 27 ∨ t.toNat = 10 ∨ t.toNat = 11 ∨ t.toNat = 12 ∨ t.toNat = 28 ∨ t.toNat = 29 ∨
      t.toNat = 22 ∨ t.toNat = 24 ∨ t.toNat = 25 ∨ t.toNat = 15) then 1 else 0 := by
  by_cases e26 : t = 26; · subst e26; decide
  by_cases e27 : t = 27; · subst e27; decide
  by_cases e10 : t = 10; · subst e10; decide
  by_cases e11 : t = 11; · subst e11; decide
  by_cases e12 : t = 12; · subst e12; decide
  by_cases e28 : t = 28; · subst e28; decide
  by_cases e29 : t = 29; · subst e29; decide
  by_cases e22 : t = 22; · subst e22; decide
  by_cases e24 : t = 24; · subst e24; decide
  by_cases e25 : t = 25; · subst e25; decide
  by_cases e15 : t = 15; · subst e15; decide
  have tn : ∀ c : UInt64, ¬ t = c → t.toNat ≠ c.toNat := fun c h e => h (UInt64.toNat_inj.mp e)
  have := tn 26 e26; have := tn 27 e27; have := tn 10 e10; have := tn 11 e11; have := tn 12 e12; have := tn 28 e28
  have := tn 29 e29; have := tn 22 e22; have := tn 24 e24; have := tn 25 e25; have := tn 15 e15
  have hy : y8 t = 0 := by simp [y8, e26, e27, e10, e11, e12, e28, e29, e22, e24, e25]
  have hk : (t == k40) = false := by simpa [k40] using e15
  rw [hy, hk]; simp only [UInt64.reduceToNat] at *; simp; omega

theorem v208_eq (h : Buf) : ∀ (N : Nat) (p : UInt64) (toks : List Tok), TokAt h p toks → toks.length < N →
    v208 N h p = if opNext toks then 1 else 0
  | 0, _, _, _, hN => absurd hN (by omega)
  | n + 1, p, toks, r, hN => by
    cases r with
    | nil e => simp [v208, e, opNext]
    | num bs hp t5 _ _ _ x =>
      simp only [v208, hp, ite_true, t5]
      simp [y8, k40, opNext]
    | id nm hn x =>
      have hp : p < bget h 7 := by have := hn.2.2; rw [UInt64.lt_iff_toNat_lt]; omega
      simp only [v208, hp, ite_true, hn.1]
      simp [y8, k40, opNext]
    | kw t hp ht t5 t14 ok x =>
      simp only [v208, hp, ite_true, ht]
      by_cases t7 : t = 7
      · subst t7
        have := v208_eq h n (p + 1) _ x (by simp at hN; omega)
        simp [this, opNext]
      · have t7' : t.toNat ≠ 7 := fun e => t7 (UInt64.toNat_inj.mp e)
        have b7 : (t == 7) = false := by simpa using t7
        simp only [b7, Bool.false_eq_true, ite_false]
        rw [kw_look t]; simp [opNext]

theorem tokAt_len (h : Buf) (hn : (bget h 7).toNat < 2 ^ 32) {p : UInt64} {toks : List Tok} (r : TokAt h p toks) :
    toks.length + p.toNat ≤ (bget h 7).toNat := by
  induction r with
  | nil e => simp [e]
  | kw t hp ht t5 t14 ok x ih =>
    have := UInt64.lt_iff_toNat_lt.mp hp
    rw [UInt64.toNat_add] at ih; simp at ih; simp; omega
  | num bs hp t5 _ _ _ x ih =>
    have := UInt64.lt_iff_toNat_lt.mp hp
    rw [UInt64.toNat_add] at ih; simp at ih; simp; omega
  | id nm hn' x ih =>
    have := hn'.2.2
    have hl : nm.length.toUInt64.toNat = nm.length := by simp; omega
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hl] at ih; simp at ih; simp; omega

/-- `v208` = Layer 2's `opNext` on the represented tokens -/
theorem rep_opNext {h ts : Buf} {st : St} {fs : List Frame} (r : Rep h ts st fs) :
    v208 16777216 h (bget h 3) = if opNext st.toks then 1 else 0 := by
  have h7 : (bget h 7).toNat < 2 ^ 24 := by rw [r.tokens.count]; simp; have := r.tsLen; omega
  have := tokAt_len h (by omega) r.toks
  exact v208_eq h 16777216 _ _ r.toks (by omega)

end ParInv
