/- Nano/Parser/ParInvLook: `v208` (G5 lookahead after a self-call: an operator or a comma follows, skipping `)`) = Layer 2's `opNext`. -/
import Nano.Parser.ParInvBuild
namespace ParInv
open C BufL ParSpec ParRun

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
        have e : ∀ c : UInt64, t.toNat = c.toNat ↔ t = c := fun c => UInt64.toNat_inj
        have e26 : t.toNat = 26 ↔ t = 26 := e 26
        have e27 : t.toNat = 27 ↔ t = 27 := e 27
        have e10 : t.toNat = 10 ↔ t = 10 := e 10
        have e11 : t.toNat = 11 ↔ t = 11 := e 11
        have e12 : t.toNat = 12 ↔ t = 12 := e 12
        have e28 : t.toNat = 28 ↔ t = 28 := e 28
        have e29 : t.toNat = 29 ↔ t = 29 := e 29
        have e15 : t.toNat = 15 ↔ t = 15 := e 15
        simp only [opNext, t7', ite_false, y8, k40, beq_iff_eq]
        repeat' split
        all_goals simp_all [e26, e27, e10, e11, e12, e28, e29, e15]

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
  have h7 : (bget h 7).toNat < 2 ^ 24 := by rw [r.1.2.2.2]; simp; have := r.2.1; omega
  have := tokAt_len h (by omega) r.2.2.2.1
  exact v208_eq h 16777216 _ _ r.2.2.2.1 (by omega)

end ParInv
