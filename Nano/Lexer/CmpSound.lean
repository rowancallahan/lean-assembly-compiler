/- Nano/Lexer/CmpSound: the condition stage `C.t41` (Nano/Lexer/Dsg.lean) meets its specification `DsSpec.cmpDs`
(Nano/Lexer/DsSpec.lean), and the whole desugaring `C.t10` meets `DsSpec.ds`:
`t10_sound : C.t10 t ≠ [] → DsSpec.ds t = some (C.t10 t)`. -/
import Nano.Lexer.DsSound
namespace DsSpec
open C

/-! ### one token -/

/-- the token at `i`: its words `A` (`[bget t i]` unless a numeral or a name) and its end `t0 t i` -/
theorem tok_at (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hl : i.toNat < t.length) (c1 : t0 t i ≠ 0) :
    i.toNat < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧
    splitTok (t.drop i.toNat) = some (slice t i.toNat (t0 t i).toNat, t.drop (t0 t i).toNat) ∧
    (bget t i ≠ 5 → bget t i ≠ 14 → slice t i.toNat (t0 t i).toNat = [bget t i]) ∧
    (slice t i.toNat (t0 t i).toNat).head? = some (bget t i) := by
  obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
  have hh := slice_head t i.toNat (t0 t i).toNat e1 e2
  rw [← BufL.bget_eq_getD] at hh
  exact ⟨e1, e2, e3, fun h5 h14 => (t0_one t i ht hl h5 h14).2, hh⟩

/-- a token is `[x]` exactly when its first word is `x` (any `x` other than 5, 14) -/
theorem single_iff {A : List UInt64} {k x : UInt64} (hh : A.head? = some k) (hs : k ≠ 5 → k ≠ 14 → A = [k])
    (h5 : x ≠ 5) (h14 : x ≠ 14) : A = [x] ↔ k = x := by
  constructor
  · intro e; rw [e] at hh; simp at hh; exact hh.symm
  · intro e; subst e; exact hs h5 h14

/-- a `match` on a one-word token, where the first word `k` takes the default -/
theorem match_dflt {β : Type} {A : List UInt64} {k : UInt64} (hh : A.head? = some k) (F : UInt64 → β) (D : β)
    (hk : F k = D) : (match A with | [k'] => F k' | _ => D) = D := by
  match A, hh with
  | [k'], hh => simp at hh; subst hh; exact hk
  | _ :: _ :: _, _ => rfl

/-- a name the code cannot read (`t1` = 0) is one `identTok` cannot read -/
theorem t1_none : ∀ (n : Nat) (t : Buf) (j : UInt64), t.length < 16777216 → j.toNat ≤ t.length → t.length - j.toNat < n →
    t1 n t j = 0 → identTok (t.drop j.toNat) = none
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, t, j, ht, hj, hn, h => by
    by_cases hlt : j < bsize t
    · have hl : j.toNat < t.length := (lt_bsize ht).1 hlt
      simp only [t1, ite_eq_left hlt] at h
      rw [drop_cons' hl, ← BufL.bget_eq_getD]
      by_cases h0 : bget t j = 0
      · rw [ite_eq_left (by simp [h0])] at h
        have := add1 (p := j) (by omega); rw [h] at this; simp at this
      rw [ite_eq_right (by simpa using h0)] at h
      by_cases h1 : bget t j = 1
      · rw [ite_eq_left (by simp [h1])] at h
        by_cases hlt1 : j + 1 < bsize t
        · rw [ite_eq_left hlt1] at h
          have hl1 : j.toNat + 1 < t.length := by rw [← add1 (by omega)]; exact (lt_bsize ht).1 hlt1
          have IH := t1_none n t (j + 2) ht (by rw [add2 (by omega)]; omega) (by rw [add2 (by omega)]; omega) h
          rw [add2 (by omega)] at IH
          rw [h1, drop_cons' hl1, show j.toNat + 1 + 1 = j.toNat + 2 by omega]
          simp [identTok, IH]
        · have : t.length ≤ j.toNat + 1 := by
            have := (not_congr (lt_bsize (p := j + 1) ht)).1 hlt1; rw [add1 (by omega)] at this; omega
          rw [h1, show t.drop (j.toNat + 1) = [] by simp; omega]; rfl
      · rw [show identTok (bget t j :: t.drop (j.toNat + 1)) = none by
          unfold identTok; split <;> simp_all]
    · have : t.length ≤ j.toNat := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [show t.drop j.toNat = [] by simp; omega]; rfl

/-- a token the code cannot read (`t0` = 0) is one `splitTok` cannot read -/
theorem t0_none (t : Buf) (i : UInt64) (ht : t.length < 16777216) (hl : i.toNat < t.length) (h : t0 t i = 0) :
    splitTok (t.drop i.toNat) = none := by
  rw [drop_cons' hl, ← BufL.bget_eq_getD]
  unfold t0 at h
  by_cases k5 : bget t i = 5
  · rw [ite_eq_left (by simp [k5])] at h
    by_cases h8 : i + 8 < bsize t
    · rw [ite_eq_left h8] at h; have := add9 (p := i) (by omega); rw [h] at this; simp at this
    · have : t.length ≤ i.toNat + 8 := by
        have := (not_congr (lt_bsize (p := i + 8) ht)).1 h8; rw [add8 (by omega)] at this; omega
      simp only [k5, splitTok, ite_true, List.length_drop]; rw [ite_eq_right (by omega)]
  rw [ite_eq_right (by simpa using k5)] at h
  by_cases k14 : bget t i = 14
  · rw [ite_eq_left (by simp [k14])] at h
    have := t1_none 16777216 t (i + 1) ht (by rw [add1 (by omega)]; omega) (by rw [add1 (by omega)]; omega) h
    rw [add1 (by omega)] at this
    simp [k14, splitTok, this]
  · rw [ite_eq_right (by simpa using k14)] at h; have := add1 (p := i) (by omega); rw [h] at this; simp at this

theorem t24_eq (n g w l o q : UInt64) :
    (t24 n g w l o q).toNat = cls n.toNat g.toNat w.toNat l.toNat o.toNat q.toNat := by
  have e : ∀ x : UInt64, (x == 1) = decide (x.toNat = 1) := fun x => by
    cases h : (x == 1) <;> simp_all [← UInt64.toNat_inj]
  have e2 : (1 < n) = (2 ≤ n.toNat) := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
  unfold t24 cls
  simp only [e, e2]
  repeat' split
  all_goals simp_all
  all_goals omega

/-- UInt64 tests on small constants as tests on `toNat` -/
theorem u_eq (k c : UInt64) : (k = c) ↔ k.toNat = c.toNat := ⟨fun h => by rw [h], fun h => UInt64.toNat_inj.1 h⟩

theorem t25_eq (k : UInt64) : (t25 k == 1) = isCmp k := by
  unfold t25 isCmp
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, beq_iff_eq, u_eq k, UInt64.reduceToNat]
  repeat' split
  all_goals simp_all [u_eq k, UInt64.reduceToNat]
  all_goals omega

theorem t33_eq (k : UInt64) : (t33 k).toNat = cmpNeg k := by
  unfold t33 cmpNeg
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
  repeat' split
  all_goals simp_all [u_eq k, UInt64.reduceToNat]
  all_goals omega

theorem t34_eq (k : UInt64) : (t34 k).toNat = cmpSw k := by
  unfold t34 cmpSw
  by_cases a : k = 52 <;> by_cases b : k = 54 <;> simp [a, b]

theorem sub1 {d : UInt64} (h : d ≠ 0) : (d - 1).toNat = d.toNat - 1 := by
  have hd' : d.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 (by simpa using e))
  rw [UInt64.toNat_sub_of_le]; · simp
  · rw [UInt64.le_iff_toNat_le]; simp; omega

theorem ne0 {d : UInt64} (h : d ≠ 0) : d.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.1 (by simpa using e))

theorem ite1 {p : Prop} [Decidable p] (x : UInt64) : (if p then (1 : UInt64) else x).toNat = if p then 1 else x.toNat := by
  split <;> rfl

/-- the scan of a condition (`t23` = `DsSpec.scan`) -/
theorem t23_sound : ∀ (m f : Nat) (t : Buf) (i d n g w l o q : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < m → t.length - i.toNat < f → d.toNat ≤ i.toNat → n.toNat ≤ i.toNat →
    (t23 m t i d n g w l o q).toNat =
      scan f (t.drop i.toNat) d.toNat n.toNat g.toNat w.toNat l.toNat o.toNat q.toNat
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by omega
  | m + 1, f, t, i, d, n, g, w, l, o, q, ht, hi, hm, hf, hd, hn => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t23, ite_eq_left hlt]
      by_cases c1 : t0 t i = 0
      · simp only [c1, beq_self_eq_true, ite_true, scan, t0_none t i ht hl c1]; exact t24_eq _ _ _ _ _ _
      simp only [bF c1, Bool.false_eq_true, ite_false]
      obtain ⟨e1, e2, e3, hs, hh⟩ := tok_at t i ht hl c1
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      generalize hk : bget t i = k at *
      have sA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ k = x) := fun x a b => single_iff hh hs a b
      simp only [scan, e3]
      have IH := fun d' n' g' w' l' o' q' (h1 : d'.toNat ≤ E.toNat) (h2 : n'.toNat ≤ E.toNat) =>
        t23_sound m f t E d' n' g' w' l' o' q' ht e2 (by omega) (by omega) h1 h2
      by_cases k6 : k = 6
      · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6]
        rw [IH _ _ _ _ _ _ _ (by rw [add1 (by omega)]; omega) (by omega), add1 (by omega)]
      simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)]
      by_cases k7 : k = 7
      · simp only [bT k7, ite_true, (sA 7 (by decide) (by decide)).2 k7]
        by_cases d0 : d = 0
        · subst d0; simp only [beq_self_eq_true, ite_true, UInt64.toNat_zero]; exact t24_eq _ _ _ _ _ _
        · simp only [bF d0, Bool.false_eq_true, ite_false, ne0 d0]
          rw [IH _ _ _ _ _ _ _ (by rw [sub1 d0]; omega) (by omega), sub1 d0]
      simp only [bF k7, Bool.false_eq_true, ite_false, show ¬ A = [7] from fun e => k7 ((sA 7 (by decide) (by decide)).1 e)]
      by_cases d0 : d = 0
      · subst d0
        simp only [beq_self_eq_true, ite_true, UInt64.toNat_zero, ne_eq, not_true_eq_false, ite_false]
        by_cases k33 : k = 33
        · simp only [bT k33, ite_true, (sA 33 (by decide) (by decide)).2 k33]; exact t24_eq _ _ _ _ _ _
        simp only [bF k33, Bool.false_eq_true, ite_false, show ¬ A = [33] from fun e => k33 ((sA 33 (by decide) (by decide)).1 e)]
        have I0 := IH 0 n g w l o q (by simp) (by omega)
        simp only [UInt64.toNat_zero] at I0
        by_cases k5 : k = 5 ∨ k = 14
        · have c5 : t25 k ≠ 1 ∧ k ≠ 56 ∧ k ≠ 58 ∧ k ≠ 57 ∧ k ≠ 32 := by rcases k5 with rfl | rfl <;> decide
          simp only [bF c5.1, bF c5.2.1, bF c5.2.2.1, bF c5.2.2.2.1, bF c5.2.2.2.2, Bool.false_eq_true, ite_false]
          rw [I0]
          have : isCmp k = false := by rw [← t25_eq]; simpa using c5.1
          rcases A with _ | ⟨a, _ | ⟨b, r⟩⟩
          · simp at hh
          · simp at hh; subst hh; simp [this, c5.2.1, c5.2.2.1, c5.2.2.2.1, c5.2.2.2.2]
          · rfl
        have hA1 : A = [k] := hs (fun e => k5 (.inl e)) (fun e => k5 (.inr e))
        subst hA1
        simp only
        by_cases kc : t25 k = 1
        · have kc' : isCmp k = true := by rw [← t25_eq]; simpa using kc
          simp only [bT kc, ite_true, kc']
          rw [IH _ _ _ _ _ _ _ (by simp) (by rw [add1 (by omega)]; omega)]
          simp only [UInt64.toNat_zero, add1 (show n.toNat < 16777216 by omega), ite1, beq_iff_eq]
          have : (t33 k = 1) ↔ cmpNeg k = 1 := by rw [← t33_eq]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
          simp only [this]
        have kc' : isCmp k = false := by rw [← t25_eq]; simpa using kc
        simp only [bF kc, Bool.false_eq_true, ite_false, kc']
        by_cases k56 : k = 56
        · simp only [bT k56, ite_true]
          simp only [k56, true_or]
          rw [IH _ _ _ _ _ _ _ (by simp) (by omega)]; rfl
        by_cases k58 : k = 58
        · simp only [bT k58, bF (show k ≠ 56 by rw [k58]; decide), Bool.false_eq_true, ite_false, ite_true]
          simp only [k58, or_true, ite_true]
          rw [IH _ _ _ _ _ _ _ (by simp) (by omega)]; rfl
        simp only [bF k56, bF k58, k56, k58, Bool.false_eq_true, ite_false, or_self]
        by_cases k57 : k = 57
        · simp only [bT k57, ite_true]
          simp only [k57]
          rw [IH _ _ _ _ _ _ _ (by simp) (by omega)]; rfl
        simp only [bF k57, k57, Bool.false_eq_true, ite_false]
        by_cases k32 : k = 32
        · simp only [bT k32, ite_true]
          simp only [k32]
          rw [IH _ _ _ _ _ _ _ (by simp) (by omega)]; rfl
        simp only [bF k32, k32, Bool.false_eq_true, ite_false]
        exact I0
      · simp only [bF d0, Bool.false_eq_true, ite_false, ne_eq, ne0 d0, not_false_eq_true, ite_true]
        exact IH _ _ _ _ _ _ _ (by omega) (by omega)
    · have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t23, ite_eq_right hlt, hiE, List.drop_length, scan, splitTok]
      exact t24_eq _ _ _ _ _ _

end DsSpec
