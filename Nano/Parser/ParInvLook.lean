/- Nano/Parser/ParInvLook: `v208` (G5 lookahead after a self-call: an operator or a comma follows, skipping `)`) = Layer 2's `opNext`;
`v217` (the counter's place, by the first clause) = `ParSpec.cntAt`. -/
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

theorem TokAt.k_tail {h : Buf} {p : UInt64} {c : Nat} {r : List Tok} (x : TokAt h p (.k c :: r)) : TokAt h (p + 1) r := by
  cases x with
  | kw t _ _ _ _ _ tl => exact tl

theorem cntAt_le : ∀ toks : List Tok, cntAt toks ≤ toks.length := by
  intro toks
  fun_induction cntAt toks with
  | case1 => simp; omega
  | case2 => omega

theorem y0_skip : ∀ (nm : List UInt64) (n : Nat) (h : Buf) (a : UInt64), NameSeq h a nm →
    a.toNat + 2 * nm.length < (bget h 7).toNat → nm.length + 1 ≤ n → y0 n h a = a + 2 * nm.length.toUInt64 + 1
  | [], n + 1, h, a, hs, hl, _ => by
    simp only [NameSeq] at hs
    have ha : a < bget h 7 := by rw [UInt64.lt_iff_toNat_lt]; simpa using hl
    simp [y0, ha, hs]
  | c :: t, n + 1, h, a, hs, hl, hn => by
    simp only [NameSeq] at hs
    obtain ⟨h1, _, h3⟩ := hs
    have ha : a < bget h 7 := by rw [UInt64.lt_iff_toNat_lt]; simp at hl; omega
    have h0 : (bget h (d11 + a) == 0) = false := by rw [h1]; decide
    have a2 : (a + 2).toNat = a.toNat + 2 := by
      have := (bget h 7).toNat_lt; rw [UInt64.toNat_add]; simp at hl ⊢; omega
    have ih := y0_skip t n h (a + 2) h3 (by rw [a2]; simp at hl; omega) (by simp at hn; omega)
    simp only [y0, ha, ite_true, h0, Bool.false_eq_true, ite_false, ih]
    simp [Nat.toUInt64]; grind
  | _, 0, _, _, _, _, hn => by simp at hn

/-- the counter's place: the number of names, each with its `,`, before the first other token -/
theorem v217_eq {h ts : Buf} (hT : TokensAt h ts) (h7 : (bget h 7).toNat < 2 ^ 24) : ∀ (N : Nat) (p j : UInt64) (toks : List Tok), TokAt h p toks → toks.length < N →
    v217 N h p j = j + (cntAt toks).toUInt64
  | 0, _, _, _, _, hN => absurd hN (by omega)
  | n + 1, p, j, toks, r, hN => by
    rcases tok_cases r hT with ⟨rfl, hc⟩ | ⟨v, rest, rfl, hc⟩ | ⟨x, rest, rfl, hc⟩ | ⟨t, rest, rfl, hc, t0, t5, t14, tr⟩
    · simp [v217, hc, cntAt]
    · simp [v217, hc, cntAt]
    · cases r with
      | id nm hn x =>
        obtain ⟨-, hs, hl⟩ := hn
        have p1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
        have ey : y1 h p = p + 2 + 2 * nm.length.toUInt64 := by
          simp only [y1, hc, show ((14 : UInt64) == 5) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
          rw [y0_skip nm 16777216 h (p + 1) hs (by rw [p1]; omega) (by omega)]
          simp [Nat.toUInt64]; grind
        simp only [v217, hc, beq_self_eq_true, ite_true, ey]
        rcases tok_cases x hT with ⟨rfl, hc⟩ | ⟨v, rest, rfl, hc⟩ | ⟨x, rest, rfl, hc⟩ | ⟨t, r2, rfl, hc, t0, t5, t14, tr⟩
        · simp [hc, k40, cntAt]
        · simp [hc, k40, cntAt]
        · simp [hc, k40, cntAt]
        · rw [hc]
          by_cases t15 : t = 15
          · subst t15
            simp only [k40, beq_self_eq_true, ite_true, show (15 : UInt64).toNat = 15 from rfl, cntAt]
            rw [v217_eq hT h7 n _ (j + 1) r2 tr (by simp at hN; omega)]
            simp [Nat.toUInt64]; grind
          · have : t.toNat ≠ 15 := fun e => t15 (UInt64.toNat_inj.mp e)
            simp only [k40, show (t == 15) = false from by simpa using t15, Bool.false_eq_true, ite_false]
            rw [cntAt]
            · simp
            · intro _ _ e; simp at e; first | exact this e.1.symm | exact this e.1 | exact this e.2.1 | exact this e.2.1.symm
    · rw [v217, hc, show (t == 14) = false from by simpa using t14]; simp [cntAt]

end ParInv
