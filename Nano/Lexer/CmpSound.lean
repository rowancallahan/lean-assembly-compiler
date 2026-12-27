/- Nano/Lexer/CmpSound: the condition stage `C.t41` (Nano/Lexer/Dsg.lean) meets its specification `DsSpec.cmpDs`
(Nano/Lexer/DsSpec.lean): `t41_sound`.  The frame, pipeline, condition and match stages together: `t50_sound`
(PipeSound.lean); the whole desugaring: `t10_sound` (WildSound.lean). -/
import Nano.Lexer.DsSound
namespace DsSpec
open C

/-! ### the helpers behind C's selectors (`t25 j`, `t70 j`): one def each here -/

def q25 (k : UInt64) : UInt64 := if k == 20 then 1 else if k == 23 then 1 else if 59 < k then if k < 64 then 1 else 0 else 0

def q26 (k : UInt64) : UInt64 :=
  if k == 5 then 1 else if k == 14 then 1 else if k == 22 then 1
  else if 9 < k then if k < 13 then 1 else if 23 < k then if k < 32 then 1 else if 38 < k then if k < 48 then 1 else 0 else 0 else 0
  else 0

def q33 (k : UInt64) : UInt64 := if 60 < k then if k < 64 then 1 else 0 else 0

def q34 (k : UInt64) : UInt64 := if k == 60 then 1 else if k == 62 then 1 else 0

def q36 (k : UInt64) : UInt64 := if k == 23 then 23 else if k == 63 then 23 else 20

def q37 (k : UInt64) : UInt64 := if k == 64 then 1 else if k == 65 then 1 else if k == 7 then 1 else if k == 33 then 1 else 0

def q40 (k : UInt64) : UInt64 := if k == 7 then 1 else if k == 33 then 1 else 0

def e31 (o : Buf) (a b : UInt64) : Buf := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush o 5) a) b) b) b) b) b) b) b

def e35 (o : Buf) : Buf := e31 (bpush o 22) 255 255

def e39 (o : Buf) : Buf := bpush (e31 (bpush o 23) 1 0) 33

def e30 (s : Buf) (d x : UInt64) : Buf := if d + 1 < bsize s then bset s (d + 1) x else bpush s x

theorem s25_0 (k : UInt64) : t25 0 k = q25 k := by simp [t25, q25]
theorem s25_1 (k : UInt64) : t25 1 k = q26 k := by simp [t25, q26]
theorem s25_2 (k : UInt64) : t25 2 k = q33 k := by simp [t25, q33]
theorem s25_3 (k : UInt64) : t25 3 k = q34 k := by simp [t25, q34]
theorem s25_4 (k : UInt64) : t25 4 k = q36 k := by simp [t25, q36]
theorem s25_5 (k : UInt64) : t25 5 k = q37 k := by simp [t25, q37]
theorem s25_6 (k : UInt64) : t25 6 k = q40 k := by simp [t25, q40]
theorem s31_0 (o : Buf) (a b : UInt64) : t70 0 o a b = e31 o a b := by simp [t70, e31]
theorem s31_1 (o : Buf) (a b : UInt64) : t70 1 o a b = e35 o := by simp [t70, e35, e31]
theorem s31_2 (o : Buf) (a b : UInt64) : t70 2 o a b = e39 o := by simp [t70, e39, e31]
theorem s31_3 (s : Buf) (d x : UInt64) : t70 3 s d x = e30 s d x := by simp [t70, e30]
/-- C writes `% 2` and `/ 2` as `&&& 1` and `>>> 1` (the certificate generator has no rule for `%` and `/`) -/
theorem and1 (x : UInt64) : x &&& 1 = x % 2 := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_and, UInt64.toNat_mod]; simp [Nat.and_one_is_mod]
theorem shr1 (x : UInt64) : x >>> 1 = x / 2 := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftRight, UInt64.toNat_div]; simp [Nat.shiftRight_eq_div_pow]
theorem m28_0 : ((0 : UInt64) == 0) = true := rfl
theorem m28_1 : ((1 : UInt64) == 0) = false := by decide

/-- the selector forms of C's code read as the helpers above -/
macro "sel" : tactic => `(tactic| try simp only [s25_0, s25_1, s25_2, s25_3, s25_4, s25_5, s25_6, s31_0, s31_1, s31_2,
  s31_3, m28_0, m28_1, and1, shr1, ite_true, ite_false, Bool.false_eq_true] at *)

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

theorem t25_eq (k : UInt64) : (q25 k == 1) = isCmp k := by
  unfold q25 isCmp
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, beq_iff_eq, u_eq k, UInt64.reduceToNat]
  repeat' split
  all_goals simp_all [u_eq k, UInt64.reduceToNat]
  all_goals omega

theorem t33_eq (k : UInt64) : (q33 k).toNat = cmpNeg k := by
  unfold q33 cmpNeg
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.reduceToNat]
  repeat' split
  all_goals simp_all [UInt64.reduceToNat]
  all_goals omega

theorem t34_eq (k : UInt64) : (q34 k).toNat = cmpSw k := by
  unfold q34 cmpSw
  by_cases a : k = 60 <;> by_cases b : k = 62 <;> simp [a, b]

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
      sel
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
        · have c5 : q25 k ≠ 1 ∧ k ≠ 64 ∧ k ≠ 66 ∧ k ≠ 65 ∧ k ≠ 32 := by rcases k5 with rfl | rfl <;> decide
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
        by_cases kc : q25 k = 1
        · have kc' : isCmp k = true := by rw [← t25_eq]; simpa using kc
          simp only [bT kc, ite_true, kc']
          rw [IH _ _ _ _ _ _ _ (by simp) (by rw [add1 (by omega)]; omega)]
          simp only [UInt64.toNat_zero, add1 (show n.toNat < 16777216 by omega), ite1, beq_iff_eq]
          have : (q33 k = 1) ↔ cmpNeg k = 1 := by rw [← t33_eq]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
          simp only [this]
        have kc' : isCmp k = false := by rw [← t25_eq]; simpa using kc
        simp only [bF kc, Bool.false_eq_true, ite_false, kc']
        by_cases k56 : k = 64
        · simp only [bT k56, ite_true]
          simp only [k56, true_or]
          rw [IH _ _ _ _ _ _ _ (by simp) (by omega)]; rfl
        by_cases k58 : k = 66
        · simp only [bT k58, bF (show k ≠ 64 by rw [k58]; decide), Bool.false_eq_true, ite_false, ite_true]
          simp only [k58, or_true, ite_true]
          rw [IH _ _ _ _ _ _ _ (by simp) (by omega)]; rfl
        simp only [bF k56, bF k58, k56, k58, Bool.false_eq_true, ite_false, or_self]
        by_cases k57 : k = 65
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
      sel
      exact t24_eq _ _ _ _ _ _

/-- `t23` from just after a token: `kOf` of the rest -/
theorem t23_kOf (t : Buf) (E : UInt64) (ht : t.length < 16777216) (hE : E.toNat ≤ t.length) :
    (t23 16777216 t E 0 0 0 0 0 0 0).toNat = kOf (t.drop E.toNat) := by
  unfold kOf
  have := t23_sound 16777216 ((t.drop E.toNat).length + 1) t E 0 0 0 0 0 0 0 ht hE (by omega) (by simp) (by simp) (by simp)
  simpa using this

theorem isNew_head {A : List UInt64} {k : UInt64} (hh : A.head? = some k) : isNew A = (60 ≤ k && k ≤ 66) := by
  match A, hh with
  | k' :: _, hh => simp at hh; subst hh; rfl

theorem new_iff (k : UInt64) : (59 < k ∧ k < 67) ↔ (60 ≤ k && k ≤ 66) = true := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq, UInt64.reduceToNat]; omega

/-- nothing to rewrite (`t27` = `DsSpec.noRw`) -/
theorem t27_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t27 n t i = 1 → noRw f (t.drop i.toNat) = true
  | 0, _, _, _, _, _, _, h => by simp [t27] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t27, ite_eq_left hlt] at h
      by_cases c1 : t0 t i = 0
      · simp [c1] at h
      simp only [bF c1, Bool.false_eq_true, ite_false] at h
      obtain ⟨e1, e2, e3, hs, hh⟩ := tok_at t i ht hl c1
      have ne : t.drop i.toNat ≠ [] := by simp; omega
      have IH := fun (h' : t27 n t (t0 t i) = 1) => t27_sound n f t (t0 t i) ht e2 (by omega) h'
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      generalize hk : bget t i = k at *
      rw [drop_cons' hl] at e3 ⊢
      simp only [noRw, e3]
      by_cases k32 : k = 32
      · rw [ite_eq_left (bT k32)] at h
        rw [ite_eq_left ((single_iff hh hs (by decide) (by decide)).2 k32)]
        by_cases q : t23 16777216 t E 0 0 0 0 0 0 0 = 1
        · rw [ite_eq_left (bT q)] at h
          have := t23_kOf t E ht e2; rw [q] at this
          simp [← this, IH h]
        · rw [ite_eq_right (by simpa using q)] at h; cases h
      · rw [ite_eq_right (by simpa using k32)] at h
        rw [ite_eq_right (fun e => k32 ((single_iff hh hs (by decide) (by decide)).1 e)), isNew_head hh]
        by_cases nw : 59 < k ∧ k < 67
        · rw [ite_eq_left nw.1, ite_eq_left nw.2] at h; cases h
        · have : (60 ≤ k && k ≤ 66) = false := by
            cases e : (60 ≤ k && k ≤ 66)
            · rfl
            · exact absurd ((new_iff k).2 e) nw
          rw [this]
          have h' : t27 n t E = 1 := by
            by_cases a : 59 < k
            · rw [ite_eq_left a] at h; rw [ite_eq_right (fun b => nw ⟨a, b⟩)] at h; exact h
            · rw [ite_eq_right a] at h; exact h
          simp [IH h']
    · have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [hiE, List.drop_length]; rfl

/-! ### emitting -/

theorem bpush_eq (o : Buf) (x : UInt64) : bpush o x = o ++ [x] := rfl
theorem t70_eq (o : Buf) (a b : UInt64) : e31 o a b = o ++ [5, a, b, b, b, b, b, b, b] := by simp [e31, bpush]
theorem t35_eq (o : Buf) : e35 o = o ++ XM := by simp [e35, t70_eq, bpush, XM]
theorem t39_eq (o : Buf) : e39 o = o ++ EQ1 := by simp [e39, t70_eq, bpush, EQ1]
theorem one_eq (o : Buf) : e31 o 1 0 = o ++ ONE := by simp [t70_eq, ONE]
theorem zero_eq (o : Buf) : e31 o 0 0 = o ++ ZERO := by simp [t70_eq, ZERO]

theorem t44_eq (c : UInt64) (o : Buf) (h6 : 6 ≤ c.toNat) (h9 : c.toNat ≤ 9) :
    t44 c o = o ++ ([7] ++ (if (c.toNat - 6) % 2 = 1 then XM else []) ++ [33] ++
      (if 8 ≤ c.toNat then ZERO ++ [34] else [])) := by
  have e1 : ((c - 6) % 2 == 1) = decide ((c.toNat - 6) % 2 = 1) := by
    have this_1 : ((c - 6) % 2).toNat = (c.toNat - 6) % 2 := by
      rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le]; · rfl
      · rw [UInt64.le_iff_toNat_le]; simpa using h6
    cases h : ((c - 6) % 2 == 1)
    · have : ¬ (c - 6) % 2 = 1 := by simpa using h
      simp only [Bool.false_eq, decide_eq_false_iff_not]; intro e; apply this; apply UInt64.toNat_inj.1; simp [*]
    · have : (c - 6) % 2 = 1 := by simpa using h
      simp only [Bool.true_eq, decide_eq_true_eq]; rw [← this_1, this]; rfl
  have e2 : (7 < c) = (8 ≤ c.toNat) := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
  unfold t44
  sel
  simp only [e1, e2, decide_eq_true_eq]
  by_cases a : (c.toNat - 6) % 2 = 1 <;> by_cases b : 8 ≤ c.toNat <;> simp [a, b, t35_eq, zero_eq, bpush_eq]

/-! ### the cell stack: `Rep` and the bottom cell 0 -/

theorem bsize_toNatL {t : Buf} (h : t.length < 2 ^ 30) : (bsize t).toNat = t.length := by
  simp [bsize]; omega

theorem lt_bsizeL {t : Buf} {p : UInt64} (h : t.length < 2 ^ 30) : p < bsize t ↔ p.toNat < t.length := by
  rw [UInt64.lt_iff_toNat_lt, bsize_toNatL h]

theorem add1L {p : UInt64} (hp : p.toNat < 2 ^ 30) : (p + 1).toNat = p.toNat + 1 := by
  rw [UInt64.toNat_add]; simp; omega

/-- push the cell `x` above `d` -/
theorem rep_t30 {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (hs : s.length < 2 ^ 30) (x : UInt64) :
    Rep (e30 s d x) (d + 1) (x.toNat :: cs) ∧ (e30 s d x).length ≤ s.length + 1 ∧
      ((bget s 0 = 0) → bget (e30 s d x) 0 = 0) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := add1L (p := d) (by omega)
  have key : ∀ s' : Buf, s'.length > d.toNat + 1 → (∀ j, j ≤ d.toNat → s'.getD j 0 = s.getD j 0) →
      s'.getD (d.toNat + 1) 0 = x → Rep s' (d + 1) (x.toNat :: cs) := by
    intro s' l1 l2 l3
    rw [Rep, e1]
    refine ⟨by simp; omega, l1, fun k hk => ?_⟩
    cases k with
    | zero => simp only [List.getD_cons_zero, Nat.sub_zero]; rw [l3]
    | succ k =>
      simp only [List.getD_cons_succ]
      rw [h3 k (by omega), show d.toNat + 1 - (k + 1) = d.toNat - k by omega, l2 _ (by omega)]
  unfold e30
  split
  · rename_i hlt
    have hlt' : d.toNat + 1 < s.length := by rw [← e1]; exact (lt_bsizeL hs).1 hlt
    refine ⟨key _ (by simp [bset]; omega) ?_ ?_, by simp [bset], fun h0 => ?_⟩
    · intro j hj; simp only [bset, List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]
    · simp only [bset, List.getD_eq_getElem?_getD, e1]; rw [List.getElem?_set_self (by omega)]; rfl
    · rw [BufL.bget_eq_getD] at h0 ⊢; simp only [bset, List.getD_eq_getElem?_getD, UInt64.toNat_zero] at h0 ⊢
      rw [List.getElem?_set_ne (by omega)]; exact h0
  · rename_i hlt
    have hle : s.length ≤ d.toNat + 1 := by
      have := (not_congr (lt_bsizeL (p := d + 1) hs)).1 hlt; rw [e1] at this; omega
    have hseq : s.length = d.toNat + 1 := by omega
    refine ⟨key _ (by simp [bpush]; omega) ?_ ?_, by simp [bpush], fun h0 => ?_⟩
    · intro j hj; simp only [bpush, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
    · simp only [bpush, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega)]; simp [hseq]
    · rw [BufL.bget_eq_getD] at h0 ⊢; simp only [bpush, List.getD_eq_getElem?_getD, UInt64.toNat_zero] at h0 ⊢
      rw [List.getElem?_append_left (by omega)]; exact h0

theorem bget_bset0 {s : Buf} {d v : UInt64} (hd : d ≠ 0) (h0 : bget s 0 = 0) : bget (bset s d v) 0 = 0 := by
  rw [BufL.bget_bset_other _ _ _ _ (fun e => hd (UInt64.toNat_inj.1 e)), h0]

/-- the cell `d` is not the bottom one when it is not 0 -/
theorem ne_bot {s : Buf} {d : UInt64} (h0 : bget s 0 = 0) (hc : bget s d ≠ 0) : d ≠ 0 := by
  rintro rfl; exact hc h0

/-- the two cells on top -/
theorem rep_two {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (hd : d ≠ 0) :
    ∃ r, cs = (bget s d).toNat :: (bget s (d - 1)).toNat :: r ∧ Rep s (d - 1) ((bget s (d - 1)).toNat :: r) := by
  have h1 := rep_head h
  have h2 := rep_dec h hd
  have h3 := rep_head h2
  match cs, h1, h2, h3 with
  | c :: c' :: r, h1, h2, h3 =>
    simp at h1 h3; subst h1; subst h3
    exact ⟨r, rfl, h2⟩
  | [c], _, h2, h3 => simp at h3

theorem rep_cons {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) : cs = (bget s d).toNat :: cs.tail := by
  have := rep_head h
  match cs, this with
  | c :: r, h1 => simp at h1; subst h1; rfl

/-- the closers of the finished elements (`t28` = `popD`) -/
theorem t28_sound : ∀ (n : Nat) (s : Buf) (d : UInt64) (o : Buf) (cs : List Nat), Rep s d cs → bget s 0 = 0 →
    d.toNat < n → (t28 n 0 s d o).2 = o ++ (popD cs).1 ∧ Rep s (t28 n 0 s d o).1 (popD cs).2
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, s, d, o, cs, hr, h0, hn => by
    rw [rep_cons hr]
    simp only [t28, m28_0, ite_true]
    sel
    by_cases c10 : bget s d = 10
    · have hd := ne_bot h0 (by rw [c10]; decide)
      have IH := t28_sound n s (d - 1) (bpush (e31 (bpush o 34) 0 0) 7) cs.tail (rep_dec hr hd) h0 (by rw [sub1 hd]; have := ne0 hd; omega)
      rw [ite_eq_left (bT c10)]
      simp only [popD, c10, show (10 : UInt64).toNat = 10 from rfl, ite_true]
      refine ⟨?_, IH.2⟩
      rw [IH.1, bpush_eq, zero_eq, bpush_eq]; simp
    rw [ite_eq_right (by simpa using c10)]
    have c10' : (bget s d).toNat ≠ 10 := fun e => c10 (UInt64.toNat_inj.1 e)
    by_cases c11 : bget s d = 11
    · have hd := ne_bot h0 (by rw [c11]; decide)
      have IH := t28_sound n s (d - 1) (bpush o 7) cs.tail (rep_dec hr hd) h0 (by rw [sub1 hd]; have := ne0 hd; omega)
      rw [ite_eq_left (bT c11)]
      simp only [popD, c11, show (11 : UInt64).toNat = 11 from rfl, ite_true, show ¬ (11 = 10) by decide, ite_false]
      refine ⟨?_, IH.2⟩
      rw [IH.1, bpush_eq]; simp
    rw [ite_eq_right (by simpa using c11)]
    have c11' : (bget s d).toNat ≠ 11 := fun e => c11 (UInt64.toNat_inj.1 e)
    simp only [popD, c10', c11', ite_false, List.append_nil]
    refine ⟨trivial, ?_⟩
    rw [← rep_cons hr]; exact hr

/-- the closers of the or-chain elements (`t29` = `popO`) -/
theorem t29_sound : ∀ (n : Nat) (s : Buf) (d : UInt64) (o : Buf) (cs : List Nat), Rep s d cs → bget s 0 = 0 →
    d.toNat < n → (t28 n 1 s d o).2 = o ++ (popO cs).1 ∧ Rep s (t28 n 1 s d o).1 (popO cs).2
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, s, d, o, cs, hr, h0, hn => by
    rw [rep_cons hr]
    simp only [t28, m28_1, ite_false, Bool.false_eq_true]
    by_cases c12 : bget s d = 12
    · have hd := ne_bot h0 (by rw [c12]; decide)
      have IH := t29_sound n s (d - 1) (bpush o 7) cs.tail (rep_dec hr hd) h0 (by rw [sub1 hd]; have := ne0 hd; omega)
      rw [ite_eq_left (bT c12)]
      simp only [popO, c12, show (12 : UInt64).toNat = 12 from rfl, ite_true]
      refine ⟨?_, IH.2⟩
      rw [IH.1, bpush_eq]; simp
    rw [ite_eq_right (by simpa using c12)]
    have c12' : (bget s d).toNat ≠ 12 := fun e => c12 (UInt64.toNat_inj.1 e)
    simp only [popO, c12', ite_false, List.append_nil]
    refine ⟨trivial, ?_⟩
    rw [← rep_cons hr]; exact hr

/-- the end of a condition level (`t72` = `lvlEnd`); the code returns the new depth + 1, or 0 -/
theorem t72_sound (s : Buf) (d k : UInt64) (o : Buf) (cs : List Nat) (hr : Rep s d cs) (h0 : bget s 0 = 0)
    (hq : (t72 s d k o).1 ≠ 0) :
    ∃ w cs', lvlEnd [k] cs = some (w, cs') ∧ (t72 s d k o).2 = o ++ w ∧ Rep s ((t72 s d k o).1 - 1) cs' := by
  unfold t72 at hq ⊢
  sel
  by_cases c13 : bget s d = 13
  · have hd := ne_bot h0 (by rw [c13]; decide)
    obtain ⟨r, hcs, hr'⟩ := rep_two hr hd
    rw [ite_eq_left (bT c13)] at hq ⊢
    by_cases k33 : k = 33
    · rw [ite_eq_left (bT k33)]
      refine ⟨EQ1, _, ?_, t39_eq o, hr'⟩
      rw [hcs, c13, k33]; simp [lvlEnd]
    · rw [ite_eq_right (by simpa using k33)] at hq; exact absurd rfl hq
  rw [ite_eq_right (by simpa using c13)] at hq ⊢
  by_cases c15 : bget s d = 15
  · have hd := ne_bot h0 (by rw [c15]; decide)
    obtain ⟨r, hcs, hr'⟩ := rep_two hr hd
    rw [ite_eq_left (bT c15)] at hq ⊢
    by_cases k7 : k = 7
    · rw [ite_eq_left (bT k7)] at hq ⊢
      by_cases b10 : bget s (d - 1) = 10
      · rw [ite_eq_left (bT b10)]
        refine ⟨EQ1, _, ?_, t39_eq o, hr'⟩
        rw [hcs, c15, k7, b10]; simp [lvlEnd]
      rw [ite_eq_right (by simpa using b10)] at hq ⊢
      by_cases b11 : bget s (d - 1) = 11
      · rw [ite_eq_left (bT b11)]
        refine ⟨EQ1 ++ ZERO ++ [34], _, ?_, by rw [bpush_eq, zero_eq, t39_eq]; simp, hr'⟩
        rw [hcs, c15, k7, b11]; simp [lvlEnd]
      · rw [ite_eq_right (by simpa using b11)] at hq; exact absurd rfl hq
    · rw [ite_eq_right (by simpa using k7)] at hq; exact absurd rfl hq
  · rw [ite_eq_right (by simpa using c15)] at hq; exact absurd rfl hq

/-- the end of an and-chain at `)` or `then` (`t42` = `chainEnd`) -/
theorem t42_sound (s : Buf) (d k : UInt64) (o : Buf) (cs : List Nat) (hr : Rep s d cs) (h0 : bget s 0 = 0)
    (hs : s.length < 2 ^ 26) (hk : k ≠ 65) (hq : (t42 s d k o).1 ≠ 0) :
    ∃ w cs', chainEnd [k] cs = some (w, cs') ∧ (t42 s d k o).2 = o ++ w ∧ Rep s ((t42 s d k o).1 - 1) cs' := by
  have hd : d.toNat < 67108864 := by have := hr.2.1; omega
  obtain ⟨a1, a2⟩ := t28_sound 67108864 s d (t70 0 o 1 0) cs hr h0 hd
  unfold t42 at hq ⊢
  generalize hT : t28 67108864 0 s d (t70 0 o 1 0) = T at *
  obtain ⟨d1, o1⟩ := T
  simp only [s31_0] at a1
  simp only at a1 a2 hq ⊢
  have hk' : ¬ ([k] = [65]) := by simpa using hk
  unfold chainEnd
  rw [ite_eq_right hk']
  have hp := rep_head a2
  by_cases c12 : bget s d1 = 12
  · rw [ite_eq_left (bT c12)] at hq ⊢
    have hd1 : d1.toNat < 67108864 := by have := a2.2.1; omega
    obtain ⟨b1, b2⟩ := t29_sound 67108864 s d1 (t70 0 (bpush (t70 0 (t70 2 o1 0 0) 1 0) 34) 0 0) _ a2 h0 hd1
    generalize hT2 : t28 67108864 1 s d1 (t70 0 (bpush (t70 0 (t70 2 o1 0 0) 1 0) 34) 0 0) = T2 at *
    obtain ⟨d2, o2⟩ := T2
    simp only [s31_0, s31_2] at b1
    simp only at b1 b2 hq ⊢
    obtain ⟨w, cs', l1, l2, l3⟩ := t72_sound s d2 k o2 _ b2 h0 hq
    have h12 : (popD cs).2.head? = some 12 := by rw [hp, c12]; rfl
    rw [ite_eq_left h12, l1]
    refine ⟨_, _, rfl, ?_, l3⟩
    rw [l2, b1, zero_eq, bpush_eq, one_eq, t39_eq, a1, one_eq]; simp
  · have h12 : ¬ (popD cs).2.head? = some 12 := by
      rw [hp]; intro e; apply c12; apply UInt64.toNat_inj.1; simpa using e
    rw [ite_eq_right h12, ite_eq_right hk']
    have c12' : ¬ (bget s d1 == 12) = true := by simpa using c12
    rw [ite_eq_right c12'] at hq ⊢
    obtain ⟨w, cs', l1, l2, l3⟩ := t72_sound s d1 k o1 _ a2 h0 hq
    rw [l1]
    refine ⟨_, _, rfl, ?_, l3⟩
    rw [l2, a1, one_eq]; simp

/-! ### helpers for the rewrite -/

/-- 1 when the top cell is an operand pair's right side (6-9): such a cell may be read again at the same token -/
theorem head_at (t : Buf) (e x : UInt64) (hx : x ≠ 0) : (t.drop e.toNat).head? = some x ↔ bget t e = x := by
  rw [BufL.bget_eq_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  cases t[e.toNat]? with
  | none => simp; exact fun e' => hx e'.symm
  | some y => simp
def ind (cs : List Nat) : Nat := if 4 ≤ cs.headD 0 ∧ cs.headD 0 ≤ 9 then 1 else 0

theorem ind_le (cs : List Nat) : ind cs ≤ 1 := by unfold ind; split <;> omega

theorem p2 (d : UInt64) : d + 1 + 1 = d + 2 := by
  apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
theorem p3 (d : UInt64) : d + 2 + 1 = d + 3 := by
  apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega
theorem m2 (d : UInt64) : d - 1 - 1 = d - 2 := by
  apply UInt64.toNat_inj.1; simp only [UInt64.toNat_sub, UInt64.reduceToNat]; omega

theorem rep2 {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (hs : s.length < 2 ^ 29) (h0 : bget s 0 = 0)
    (x y : UInt64) :
    Rep (e30 (e30 s d x) (d + 1) y) (d + 2) (y.toNat :: x.toNat :: cs) ∧
      (e30 (e30 s d x) (d + 1) y).length ≤ s.length + 2 ∧ bget (e30 (e30 s d x) (d + 1) y) 0 = 0 := by
  obtain ⟨a1, a2, a3⟩ := rep_t30 h (by omega) x
  obtain ⟨b1, b2, b3⟩ := rep_t30 a1 (by omega) y
  rw [p2] at b1
  exact ⟨b1, by omega, b3 (a3 h0)⟩

theorem rep3 {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (hs : s.length < 2 ^ 29) (h0 : bget s 0 = 0)
    (x y z : UInt64) :
    Rep (e30 (e30 (e30 s d x) (d + 1) y) (d + 2) z) (d + 3) (z.toNat :: y.toNat :: x.toNat :: cs) ∧
      (e30 (e30 (e30 s d x) (d + 1) y) (d + 2) z).length ≤ s.length + 3 ∧
      bget (e30 (e30 (e30 s d x) (d + 1) y) (d + 2) z) 0 = 0 := by
  obtain ⟨a1, a2, a3⟩ := rep2 h hs h0 x y
  obtain ⟨b1, b2, b3⟩ := rep_t30 a1 (by omega) z
  rw [p3] at b1
  exact ⟨b1, by omega, b3 a3⟩

/-- set the top cell (not the bottom one) -/
theorem rep_bset {s : Buf} {d : UInt64} {cs : List Nat} (h : Rep s d cs) (h0 : bget s 0 = 0) (hd : d ≠ 0) (v : UInt64) :
    Rep (bset s d v) d (v.toNat :: cs.tail) ∧ (bset s d v).length = s.length ∧ bget (bset s d v) 0 = 0 :=
  ⟨rep_set h, BufL.length_bset _ _ _, bget_bset0 hd h0⟩

theorem t26_eq {A : List UInt64} {k : UInt64} (hh : A.head? = some k) : (q26 k == 1) = isOpnd A := by
  match A, hh with
  | k' :: _, hh =>
    simp at hh; subst hh
    unfold q26 isOpnd
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, beq_iff_eq, u_eq k', UInt64.reduceToNat]
    repeat' split
    all_goals rw [Bool.eq_iff_iff]

    all_goals simp only [beq_iff_eq, u_eq k', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.reduceToNat,
      u_eq (0 : UInt64), true_iff]

    all_goals omega

theorem t36_eq (k : UInt64) : q36 k = cmpCore k := by
  unfold q36 cmpCore
  by_cases a : k = 23 <;> by_cases b : k = 63 <;> simp [a, b]

theorem t37_iff {A : List UInt64} {k : UInt64} (hh : A.head? = some k) (hs : k ≠ 5 → k ≠ 14 → A = [k]) :
    (q37 k = 1) ↔ (A = [64] ∨ A = [65] ∨ A = [7] ∨ A = [33]) := by
  rw [single_iff hh hs (by decide) (by decide), single_iff hh hs (by decide) (by decide),
    single_iff hh hs (by decide) (by decide), single_iff hh hs (by decide) (by decide)]
  unfold q37
  by_cases a : k = 64 <;> by_cases b : k = 65 <;> by_cases c : k = 7 <;> by_cases d : k = 33 <;> simp_all

theorem fin {o w out : List UInt64} {X : Option (List UInt64)} (h : X = some out) :
    ∃ out', X.map (w ++ ·) = some out' ∧ (o ++ w) ++ out = o ++ out' := ⟨w ++ out, by rw [h]; rfl, by simp⟩

theorem fin2 {lhs o w out : List UInt64} {X : Option (List UInt64)} (h : X = some out) (e : lhs = o ++ (w ++ out)) :
    ∃ out', X.map (w ++ ·) = some out' ∧ lhs = o ++ out' := ⟨w ++ out, by rw [h]; rfl, e⟩

theorem addc {c m : UInt64} (h : c.toNat < 16) (hm : m.toNat < 16) : (c + m).toNat = c.toNat + m.toNat := by
  rw [UInt64.toNat_add]; omega

theorem subc {c : UInt64} (h : c.toNat ≤ 3) : (3 - c).toNat = 3 - c.toNat := by
  rw [UInt64.toNat_sub_of_le]; · rfl
  · rw [UInt64.le_iff_toNat_le]; exact h

theorem t40_iff {A : List UInt64} {k : UInt64} (hh : A.head? = some k) (hs : k ≠ 5 → k ≠ 14 → A = [k]) :
    (q40 k = 1) ↔ (A = [7] ∨ A = [33]) := by
  rw [single_iff hh hs (by decide) (by decide), single_iff hh hs (by decide) (by decide)]
  unfold q40
  by_cases c : k = 7 <;> by_cases d : k = 33 <;> simp_all

theorem cell_eq (c k : UInt64) (h4 : 4 ≤ c.toNat) (_h5 : c.toNat ≤ 5) :
    (6 + 2 * ((c - 4 + q33 k) % 2) + q34 k).toNat = 6 + 2 * ((c.toNat - 4 + cmpNeg k) % 2) + cmpSw k := by
  rw [← t33_eq, ← t34_eq]
  have a : (q33 k).toNat ≤ 1 := by unfold q33; split <;> (try split) <;> simp
  have b : (q34 k).toNat ≤ 1 := by unfold q34; split <;> (try split) <;> simp
  have e1 : (c - 4).toNat = c.toNat - 4 := by
    rw [UInt64.toNat_sub_of_le]; · rfl
    · rw [UInt64.le_iff_toNat_le]; exact h4
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, e1, UInt64.reduceToNat]
  omega

theorem toNat3 {c : UInt64} : (c < 3) ↔ c.toNat < 3 := by rw [UInt64.lt_iff_toNat_lt]; rfl
theorem toNatEq {c : UInt64} {m : UInt64} : (c = m) ↔ c.toNat = m.toNat := u_eq c m

/-! ### the rewrite (`t71` = `DsSpec.cgo`) -/

set_option maxHeartbeats 16000000 in
theorem t71_sound : ∀ (n : Nat) (t : Buf) (i d : UInt64) (s o : Buf) (cs : List Nat) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → Rep s d cs → bget s 0 = 0 → s.length ≤ 3 * i.toNat + 1 →
    2 * (t.length - i.toNat) + ind cs < f → t71 n t i d s o ≠ [] →
    ∃ out, cgo f (t.drop i.toNat) cs = some out ∧ t71 n t i d s o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hne => by simp [t71, bnew] at hne
  | n + 1, t, i, d, s, o, cs, f, ht, hi, hr, h0, hs, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hs29 : s.length < 2 ^ 29 := by omega
    have IH : ∀ (e d' : UInt64) (s' o' : Buf) (cs' : List Nat), e.toNat ≤ t.length → Rep s' d' cs' →
        bget s' 0 = 0 → s'.length ≤ 3 * e.toNat + 1 → 2 * (t.length - e.toNat) + ind cs' < f →
        t71 n t e d' s' o' ≠ [] → ∃ out, cgo f (t.drop e.toNat) cs' = some out ∧ t71 n t e d' s' o' = o' ++ out :=
      fun e d' s' o' cs' a1 a2 a3 a4 a5 a6 => t71_sound n t e d' s' o' cs' f ht a1 a2 a3 a4 a5 a6
    obtain ⟨rest, hcs⟩ : ∃ rest, cs = (bget s d).toNat :: rest := ⟨_, rep_cons hr⟩
    subst hcs
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t71, ite_eq_left hlt] at hne ⊢
      sel
      have c1 : t0 t i ≠ 0 := by intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
      simp only [bF c1, Bool.false_eq_true, ite_false] at hne ⊢
      obtain ⟨e1, e2, e3, hsg, hh⟩ := tok_at t i ht hl c1
      have cp : ∀ o' : Buf, t6 16777216 t i (t0 t i) o' = o' ++ slice t i.toNat (t0 t i).toNat :=
        fun o' => t6_eq _ t _ _ _ ht e2 (by omega) (by omega)
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      generalize hk : bget t i = k at *
      have sA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ k = x) := fun x a b => single_iff hh hsg a b
      have hq : (t23 16777216 t E 0 0 0 0 0 0 0).toNat = kOf (t.drop E.toNat) := t23_kOf t E ht e2
      have hfE : ∀ cs' : List Nat, 2 * (t.length - E.toNat) + ind cs' < f := fun cs' => by
        have := ind_le cs'; have := ind_le ((bget s d).toNat :: rest); omega
      rw [drop_cons' hl] at e3 ⊢
      simp only [cgo, e3, Option.bind_some]
      by_cases c0 : bget s d = 0
      · simp only [c0, beq_self_eq_true, ite_true, UInt64.toNat_zero] at hne hr ⊢
        by_cases k6 : k = 6
        · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6] at hne ⊢
          obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 0
          obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ _ _ e2 r1 (r3 h0) (by omega) (hfE _) hne
          rw [g2]; exact fin2 g1 (by simp [bpush_eq])
        simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)] at hne ⊢
        by_cases k7 : k = 7
        · simp only [bT k7, ite_true, (sA 7 (by decide) (by decide)).2 k7] at hne ⊢
          by_cases d0 : d = 0
          · simp [d0, bnew] at hne
          simp only [bF d0, Bool.false_eq_true, ite_false] at hne ⊢
          have rn : rest ≠ [] := by
            intro e; subst e; exact d0 ((rep_len1 hr).1 rfl)
          rw [ite_eq_right rn]
          obtain ⟨out, g1, g2⟩ := IH E (d - 1) s _ rest e2 (rep_dec hr d0) h0 (by omega) (hfE _) hne
          rw [g2]; exact fin2 g1 (by simp [bpush_eq])
        simp only [bF k7, Bool.false_eq_true, ite_false, show ¬ A = [7] from fun e => k7 ((sA 7 (by decide) (by decide)).1 e)] at hne ⊢
        by_cases k32 : k = 32
        · simp only [bT k32, ite_true, (sA 32 (by decide) (by decide)).2 k32] at hne ⊢
          generalize hQ : t23 16777216 t E 0 0 0 0 0 0 0 = Q at hne hq
          rw [← hq]
          by_cases q1 : Q = 1
          · subst q1
            simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat] at hne ⊢
            obtain ⟨out, g1, g2⟩ := IH E d s _ _ e2 hr h0 (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          have q1' : Q.toNat ≠ 1 := fun e => q1 (UInt64.toNat_inj.1 e)
          simp only [bF q1, Bool.false_eq_true, ite_false, q1'] at hne ⊢
          by_cases q2 : Q = 2
          · subst q2
            simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat] at hne ⊢
            obtain ⟨r1, r2, r3⟩ := rep2 hr hs29 h0 14 3
            obtain ⟨out, g1, g2⟩ := IH E (d + 2) _ _ _ e2 r1 r3 (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          have q2' : Q.toNat ≠ 2 := fun e => q2 (UInt64.toNat_inj.1 e)
          simp only [bF q2, Bool.false_eq_true, ite_false, q2'] at hne ⊢
          by_cases q4 : Q = 4
          · subst q4
            simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat] at hne ⊢
            obtain ⟨r1, r2, r3⟩ := rep3 hr hs29 h0 13 12 1
            obtain ⟨out, g1, g2⟩ := IH E (d + 3) _ _ _ e2 r1 r3 (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          have q4' : Q.toNat ≠ 4 := fun e => q4 (UInt64.toNat_inj.1 e)
          simp only [bF q4, Bool.false_eq_true, ite_false, q4'] at hne ⊢
          by_cases q0 : Q = 0 ∧ bget t E ≠ 6
          · obtain ⟨q0, b6⟩ := q0
            subst q0
            have h6 : (t.drop E.toNat).head? ≠ some 6 := fun h => b6 ((head_at t E 6 (by decide)).1 h)
            simp only [beq_self_eq_true, ite_true, bF b6, Bool.false_eq_true, ite_false, UInt64.toNat_zero, h6, ne_eq, not_false_eq_true, and_self] at hne ⊢
            obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 16
            obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ _ _ e2 r1 (r3 h0) (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          have hc6 : ((if (Q == 0) = true then bget t E else 6) == 6) = true := by
            by_cases z : Q = 0
            · rw [ite_eq_left (bT z)]; exact bT (Decidable.not_not.1 fun e => q0 ⟨z, e⟩)
            · rw [ite_eq_right (bN z)]; rfl
          have hs6 : ¬ (Q.toNat = 0 ∧ (t.drop E.toNat).head? ≠ some 6) := by
            rintro ⟨z, h⟩; exact q0 ⟨UInt64.toNat_inj.1 z, fun e => h ((head_at t E 6 (by decide)).2 e)⟩
          rw [ite_eq_left hc6] at hne ⊢
          rw [ite_eq_right hs6]
          obtain ⟨r1, r2, r3⟩ := rep2 hr hs29 h0 13 1
          obtain ⟨out, g1, g2⟩ := IH E (d + 2) _ _ _ e2 r1 r3 (by omega) (hfE _) hne
          rw [g2]; exact fin2 g1 (by simp [bpush_eq])
        simp only [bF k32, Bool.false_eq_true, ite_false, show ¬ A = [32] from fun e => k32 ((sA 32 (by decide) (by decide)).1 e)] at hne ⊢
        rw [isNew_head hh]
        by_cases nw : 59 < k ∧ k < 67
        · rw [ite_eq_left nw.1, ite_eq_left nw.2] at hne; simp [bnew] at hne
        have nw' : (60 ≤ k && k ≤ 66) = false := by
          cases e : (60 ≤ k && k ≤ 66)
          · rfl
          · exact absurd ((new_iff k).2 e) nw
        have hne' : t71 n t E d s (t6 16777216 t i E o) ≠ [] := by
          by_cases a : 59 < k
          · rw [ite_eq_left a, ite_eq_right (fun b => nw ⟨a, b⟩)] at hne; exact hne
          · rw [ite_eq_right a] at hne; exact hne
        have ec : (if 59 < k then if k < 67 then bnew else t71 n t E d s (t6 16777216 t i E o)
            else t71 n t E d s (t6 16777216 t i E o)) = t71 n t E d s (t6 16777216 t i E o) := by
          by_cases a : 59 < k
          · rw [ite_eq_left a, ite_eq_right (fun b => nw ⟨a, b⟩)]
          · rw [ite_eq_right a]
        rw [ec, nw']
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨out, g1, g2⟩ := IH E d s _ _ e2 hr h0 (by omega) (hfE _) hne'
        rw [g2, cp]; exact fin2 g1 (by simp [])
      have dn : d ≠ 0 := ne_bot h0 c0
      have c0' : (bget s d).toNat ≠ 0 := ne0 c0
      simp only [bF c0, Bool.false_eq_true, ite_false, c0'] at hne ⊢
      have hc16 : (bget s d).toNat < 16 ∨ 16 ≤ (bget s d).toNat := by omega
      by_cases c12 : (bget s d).toNat < 3
      · have hc12 : (bget s d).toNat = 1 ∨ (bget s d).toNat = 2 := by omega
        simp only [toNat3.2 c12, ite_true, hc12] at hne ⊢
        by_cases k58 : k = 66
        · simp only [bT k58, ite_true, (sA 66 (by decide) (by decide)).2 k58] at hne ⊢
          obtain ⟨r1, r2, r3⟩ := rep_bset hr h0 dn (3 - bget s d)
          rw [List.tail_cons, subc (by omega)] at r1
          obtain ⟨out, g1, g2⟩ := IH E d _ _ _ e2 r1 r3 (by omega) (hfE _) hne
          exact ⟨out, g1, g2⟩
        simp only [bF k58, Bool.false_eq_true, ite_false, show ¬ A = [66] from fun e => k58 ((sA 66 (by decide) (by decide)).1 e)] at hne ⊢
        by_cases k6 : k = 6
        · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6] at hne ⊢
          generalize hQ : t23 16777216 t E 0 0 0 0 0 0 0 = Q at hne hq
          rw [← hq]
          by_cases q0 : Q = 0
          · subst q0
            simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat] at hne ⊢
            obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn (bget s d + 3)
            rw [List.tail_cons, addc (by omega) (by decide)] at b1
            obtain ⟨r1, r2, r3⟩ := rep_t30 b1 (by omega) 0
            obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ _ _ e2 r1 (r3 b3) (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          have q0' : Q.toNat ≠ 0 := fun e => q0 (UInt64.toNat_inj.1 (by simpa using e))
          simp only [bF q0, Bool.false_eq_true, ite_false, q0'] at hne ⊢
          obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn (bget s d + 9)
          rw [List.tail_cons, addc (by omega) (by decide)] at b1
          by_cases q4 : Q = 4
          · subst q4
            simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat] at hne ⊢
            obtain ⟨r1, r2, r3⟩ := rep3 b1 (by omega) b3 15 12 1
            obtain ⟨out, g1, g2⟩ := IH E (d + 3) _ _ _ e2 r1 r3 (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          have q4' : Q.toNat ≠ 4 := fun e => q4 (UInt64.toNat_inj.1 e)
          simp only [bF q4, Bool.false_eq_true, ite_false, q4'] at hne ⊢
          obtain ⟨r1, r2, r3⟩ := rep2 b1 (by omega) b3 15 1
          obtain ⟨out, g1, g2⟩ := IH E (d + 2) _ _ _ e2 r1 r3 (by omega) (hfE _) hne
          rw [g2]; exact fin2 g1 (by simp [bpush_eq])
        simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)] at hne ⊢
        rw [← t26_eq hh]
        by_cases op : q26 k = 1
        · simp only [bT op, ite_true] at hne ⊢
          obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn (bget s d + 3)
          rw [List.tail_cons, addc (by omega) (by decide)] at b1
          obtain ⟨out, g1, g2⟩ := IH E d _ _ _ e2 b1 b3 (by omega) (hfE _) hne
          rw [g2, cp]; exact fin2 g1 (by simp [bpush_eq])
        · simp only [bF op, Bool.false_eq_true, ite_false] at hne; simp [bnew] at hne
      have n12 : ¬ ((bget s d).toNat = 1 ∨ (bget s d).toNat = 2) := by omega
      simp only [show ¬ (bget s d < 3) from fun e => c12 (toNat3.1 e), ite_false, n12] at hne ⊢
      by_cases c3 : (bget s d).toNat = 3
      · have c3' : bget s d = 3 := UInt64.toNat_inj.1 c3
        simp only [bT c3', ite_true, c3] at hne ⊢
        by_cases k6 : k = 6
        · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6] at hne ⊢
          obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn 4
          rw [List.tail_cons] at b1
          obtain ⟨r1, r2, r3⟩ := rep_t30 b1 (by omega) 0
          obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ _ _ e2 r1 (r3 b3) (by omega) (hfE _) hne
          rw [g2]; exact fin2 g1 (by simp [bpush_eq])
        simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)] at hne ⊢
        rw [← t26_eq hh]
        by_cases op : q26 k = 1
        · simp only [bT op, ite_true] at hne ⊢
          obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn 4
          rw [List.tail_cons] at b1
          obtain ⟨out, g1, g2⟩ := IH E d _ _ _ e2 b1 b3 (by omega) (hfE _) hne
          rw [g2, cp]; exact fin2 g1 (by simp [bpush_eq])
        · simp only [bF op, Bool.false_eq_true, ite_false] at hne; simp [bnew] at hne
      have c3' : bget s d ≠ 3 := fun e => c3 (by rw [e]; rfl)
      simp only [bF c3', Bool.false_eq_true, ite_false, c3] at hne ⊢
      -- the cells 4-9: an operand pair
      by_cases c9 : (bget s d).toNat ≤ 9
      · have lt6 : (bget s d < 6) = ((bget s d).toNat ≤ 5) := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
        have lt10 : (bget s d < 10) = True := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
        simp only [lt6, lt10, ite_true] at hne ⊢
        have r6 : ∀ (o' : Buf) (h : t71 n t E (d + 1) (e30 s d 0) (bpush o' 6) ≠ []),
            ∃ out, (cgo f (t.drop E.toNat) (0 :: (bget s d).toNat :: rest)).map ([6] ++ ·) = some out ∧
              t71 n t E (d + 1) (e30 s d 0) (bpush o' 6) = o' ++ out := by
          intro o' h
          obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 0
          obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ _ _ e2 r1 (r3 h0) (by omega) (hfE _) h
          rw [g2]; exact fin2 g1 (by simp [bpush_eq])
        have rcp : ∀ (h : t71 n t E d s (t6 16777216 t i E o) ≠ []),
            ∃ out, (cgo f (t.drop E.toNat) ((bget s d).toNat :: rest)).map (A ++ ·) = some out ∧
              t71 n t E d s (t6 16777216 t i E o) = o ++ out := by
          intro h
          obtain ⟨out, g1, g2⟩ := IH E d s _ _ e2 hr h0 (by omega) (hfE _) h
          rw [g2, cp]; exact fin2 g1 (by simp)
        by_cases c5 : (bget s d).toNat ≤ 5
        · have c45 : (bget s d).toNat = 4 ∨ (bget s d).toNat = 5 := by omega
          simp only [c5, ite_true, c45] at hne ⊢
          by_cases k6 : k = 6
          · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6] at hne ⊢
            exact r6 o hne
          simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)] at hne ⊢
          rw [← t26_eq hh]
          by_cases op : q26 k = 1
          · simp only [bT op, ite_true] at hne ⊢
            exact rcp hne
          simp only [bF op, Bool.false_eq_true, ite_false] at hne ⊢
          have k5 : k ≠ 5 := by intro e; subst e; exact op (by decide)
          have k14 : k ≠ 14 := by intro e; subst e; exact op (by decide)
          have hA1 : A = [k] := hsg k5 k14
          subst hA1
          simp only
          rw [← t25_eq]
          by_cases kc : q25 k = 1
          · simp only [bT kc, ite_true] at hne ⊢
            obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn (6 + 2 * ((bget s d - 4 + q33 k) % 2) + q34 k)
            rw [List.tail_cons, cell_eq _ _ (by omega) c5] at b1
            obtain ⟨out, g1, g2⟩ := IH E d _ _ _ e2 b1 b3 (by omega) (hfE _) hne
            rw [g2]
            refine fin2 g1 ?_
            rw [← t34_eq, t36_eq]
            by_cases sw : q34 k = 1
            · rw [sw]; simp [bpush_eq, t35_eq]
            · have : (q34 k).toNat ≠ 1 := fun e => sw (UInt64.toNat_inj.1 e)
              simp [bpush_eq, sw, this]
          · simp only [bF kc, Bool.false_eq_true, ite_false] at hne ⊢
            obtain ⟨r, hrs, hr2⟩ := rep_two hr dn
            simp only [List.cons.injEq, true_and] at hrs
            subst hrs
            by_cases tm : q37 k = 1 ∧ bget s (d - 1) ≠ 14
            · obtain ⟨tm, b14⟩ := tm
              have b14' : (bget s (d - 1)).toNat ≠ 14 := fun e => b14 (UInt64.toNat_inj.1 e)
              have tk : k = 64 ∨ k = 65 ∨ k = 7 ∨ k = 33 := by simpa using (t37_iff hh hsg).1 tm
              simp only [bT tm, ite_true, bF b14, Bool.false_eq_true, ite_false] at hne ⊢
              have hv : (bget s d + 6).toNat = 6 + (bget s d).toNat := by rw [UInt64.toNat_add]; simp; omega
              obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn (bget s d + 6)
              rw [List.tail_cons, hv] at b1
              have hind : ind ((6 + (bget s d).toNat) :: (bget s (d - 1)).toNat :: r) = 0 := by unfold ind; simp; omega
              have hind1 : ind ((bget s d).toNat :: (bget s (d - 1)).toNat :: r) = 1 := by unfold ind; simp; omega
              obtain ⟨out, g1, g2⟩ := IH i d _ _ _ hi b1 b3 (by omega) (by omega) hne
              rw [drop_cons' hl] at g1
              rw [ite_eq_left (by simpa using ⟨tk, b14'⟩), g2]
              refine fin2 g1 ?_
              by_cases c5' : bget s d = 5
              · have : (bget s d).toNat = 5 := by rw [c5']; rfl
                simp [bpush_eq, zero_eq, c5']
              · have : (bget s d).toNat ≠ 5 := fun e => c5' (UInt64.toNat_inj.1 e)
                simp [bpush_eq, c5', this]
            · have : ((if (q37 k == 1) = true then bget s (d - 1) else 14) == 14) = true := by
                by_cases z : q37 k = 1
                · rw [ite_eq_left (bT z)]; exact bT (Decidable.not_not.1 fun e => tm ⟨z, e⟩)
                · rw [ite_eq_right (bN z)]; rfl
              rw [ite_eq_left this] at hne; simp [bnew] at hne
        have c69 : 6 ≤ (bget s d).toNat ∧ (bget s d).toNat ≤ 9 := by omega
        have n45 : ¬ ((bget s d).toNat = 4 ∨ (bget s d).toNat = 5) := by omega
        simp only [c5, ite_false, n45, c69, and_self, ite_true] at hne ⊢
        by_cases k6 : k = 6
        · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6] at hne ⊢
          exact r6 o hne
        simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)] at hne ⊢
        rw [← t26_eq hh]
        by_cases op : q26 k = 1
        · simp only [bT op, ite_true] at hne ⊢
          exact rcp hne
        simp only [bF op, Bool.false_eq_true, ite_false] at hne ⊢
        by_cases tm : q37 k = 1
        · simp only [bT tm, ite_true, (t37_iff hh hsg).1 tm] at hne ⊢
          obtain ⟨r, hrs, hr2⟩ := rep_two hr dn
          simp only [List.cons.injEq, true_and] at hrs
          subst hrs
          simp only [List.head?_cons, Option.some.injEq, List.tail_cons]
          by_cases b14 : bget s (d - 1) = 14
          · rw [ite_eq_left (bT b14)] at hne ⊢
            have b14n : (bget s (d - 1)).toNat = 14 := by rw [b14]; rfl
            simp only [b14n, ite_true]
            by_cases k33 : k = 33
            · rw [ite_eq_left (bT k33)] at hne ⊢
              have hA33 : A = [33] := (sA 33 (by decide) (by decide)).2 k33
              have c8 : (bget s d < 8) = ((bget s d).toNat < 8) := by rw [UInt64.lt_iff_toNat_lt]; rfl
              simp only [hA33, true_and, c8] at hne ⊢
              by_cases lt8 : (bget s d).toNat < 8
              · rw [ite_eq_left lt8] at hne ⊢
                simp only [lt8, ite_true]
                have d1 : d - 1 ≠ 0 := ne_bot h0 (by rw [b14]; decide)
                have hr3 := rep_dec hr2 d1
                rw [m2, List.tail_cons] at hr3
                obtain ⟨out, g1, g2⟩ := IH E (d - 2) s _ _ e2 hr3 h0 (by omega) (hfE _) hne
                rw [g2]
                refine fin2 g1 ?_
                by_cases c7 : bget s d = 7
                · have : (bget s d).toNat = 7 := by rw [c7]; rfl
                  simp [bpush_eq, t35_eq, c7]
                · have : (bget s d).toNat ≠ 7 := fun e => c7 (UInt64.toNat_inj.1 e)
                  simp [bpush_eq, c7, this]
              · simp only [lt8, ite_false] at hne; simp [bnew] at hne
            · simp only [bF k33, Bool.false_eq_true, ite_false] at hne; simp [bnew] at hne
          have b14' : (bget s (d - 1)).toNat ≠ 14 := fun e => b14 (UInt64.toNat_inj.1 e)
          simp only [bF b14, Bool.false_eq_true, ite_false, b14'] at hne ⊢
          -- read the token again in the finished cell 10/11
          have hv : ((bget s d - 6) / 2 + 10).toNat = 10 + ((bget s d).toNat - 6) / 2 := by
            have e1 : (bget s d - 6).toNat = (bget s d).toNat - 6 := by
              rw [UInt64.toNat_sub_of_le]; · rfl
              · rw [UInt64.le_iff_toNat_le]; exact c69.1
            simp only [UInt64.toNat_add, UInt64.toNat_div, e1, UInt64.reduceToNat]; omega
          obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn ((bget s d - 6) / 2 + 10)
          rw [List.tail_cons, hv] at b1
          have hind : ind ((10 + ((bget s d).toNat - 6) / 2) :: (bget s (d - 1)).toNat :: r) = 0 := by
            unfold ind; simp; omega
          have hind1 : ind ((bget s d).toNat :: (bget s (d - 1)).toNat :: r) = 1 := by
            unfold ind; simp; omega
          obtain ⟨out, g1, g2⟩ := IH i d _ _ _ hi b1 b3 (by omega) (by omega) hne
          rw [drop_cons' hl] at g1
          rw [g2, t44_eq _ _ c69.1 c69.2]
          exact fin2 g1 (by simp)
        · simp only [bF tm, Bool.false_eq_true, ite_false] at hne; simp [bnew] at hne
      have lt6 : (bget s d < 6) = False := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
      have lt10 : (bget s d < 10) = False := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
      have n45 : ¬ ((bget s d).toNat = 4 ∨ (bget s d).toNat = 5) := by omega
      have n69 : ¬ (6 ≤ (bget s d).toNat ∧ (bget s d).toNat ≤ 9) := by omega
      simp only [lt6, lt10, ite_false, n45, n69] at hne ⊢
      by_cases c11 : (bget s d).toNat ≤ 11
      · have lt12 : (bget s d < 12) = True := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
        have c1011 : (bget s d).toNat = 10 ∨ (bget s d).toNat = 11 := by omega
        simp only [lt12, ite_true, c1011] at hne ⊢
        by_cases k56 : k = 64
        · simp only [bT k56, ite_true, (sA 64 (by decide) (by decide)).2 k56] at hne ⊢
          obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 1
          obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ _ _ e2 r1 (r3 h0) (by omega) (hfE _) hne
          exact ⟨out, g1, g2⟩
        simp only [bF k56, Bool.false_eq_true, ite_false, show ¬ A = [64] from fun e => k56 ((sA 64 (by decide) (by decide)).1 e)] at hne ⊢
        by_cases k57 : k = 65
        · rw [ite_eq_left (bT k57)] at hne ⊢
          have hA : A = [65] := (sA 65 (by decide) (by decide)).2 k57
          simp only [hA, true_or, ite_true]
          obtain ⟨a1, a2⟩ := t28_sound 67108864 s d (e31 o 1 0) _ hr h0 (by have := hr.2.1; omega)
          generalize hT : t28 67108864 0 s d (e31 o 1 0) = T at *
          obtain ⟨d1, o1⟩ := T
          simp only at a1 a2 hne ⊢
          by_cases c12' : bget s d1 = 12
          · rw [ite_eq_left (bT c12')] at hne ⊢
            have h12 : (popD ((bget s d).toNat :: rest)).2.head? = some 12 := by rw [rep_head a2, c12']; rfl
            unfold chainEnd
            rw [ite_eq_left h12, ite_eq_left rfl, Option.bind_some]
            obtain ⟨r1, r2, r3⟩ := rep2 a2 (by omega) h0 12 1
            obtain ⟨out, g1, g2⟩ := IH E (d1 + 2) _ _ _ e2 r1 r3 (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by rw [a1]; simp [bpush_eq, t70_eq, t39_eq, ONE, EQ1])
          · rw [ite_eq_right (show ¬ (bget s d1 == 12) = true by simpa using c12')] at hne; simp [bnew] at hne
        rw [ite_eq_right (show ¬ (k == 65) = true by simpa using k57)] at hne ⊢
        have nA57 : ¬ A = [65] := fun e => k57 ((sA 65 (by decide) (by decide)).1 e)
        simp only [nA57, false_or]
        by_cases tm : q40 k = 1
        · rw [ite_eq_left (bT tm)] at hne ⊢
          rw [ite_eq_left ((t40_iff hh hsg).1 tm)]
          have hA : A = [k] := hsg (by intro e; subst e; exact absurd tm (by decide)) (by intro e; subst e; exact absurd tm (by decide))
          generalize hT : t42 s d k o = T at hne ⊢
          obtain ⟨q, o1⟩ := T
          simp only at hne ⊢
          have hq0 : q ≠ 0 := by intro e; simp [e, bnew] at hne
          rw [ite_eq_right (show ¬ (q == 0) = true by simpa using hq0)] at hne ⊢
          have hq' : (t42 s d k o).1 ≠ 0 := by rw [hT]; exact hq0
          obtain ⟨w, cs', l1, l2, l3⟩ := t42_sound s d k o _ hr h0 (by omega) k57 hq'
          rw [hT] at l2 l3
          simp only at l2 l3
          rw [hA, l1, Option.bind_some]
          obtain ⟨out, g1, g2⟩ := IH E (q - 1) s _ _ e2 l3 h0 (by omega) (hfE _) hne
          rw [g2]; exact fin2 g1 (by rw [l2]; simp)
        · rw [ite_eq_right (show ¬ (q40 k == 1) = true by simpa using tm)] at hne; simp [bnew] at hne
      · have lt12 : (bget s d < 12) = False := by rw [UInt64.lt_iff_toNat_lt]; simp; omega
        have n1011 : ¬ ((bget s d).toNat = 10 ∨ (bget s d).toNat = 11) := by omega
        simp only [lt12, ite_false, n1011] at hne ⊢
        by_cases c16 : bget s d = 16
        · have c16n : (bget s d).toNat = 16 := by rw [c16]; rfl
          rw [ite_eq_left (bT c16)] at hne ⊢
          rw [ite_eq_left c16n]
          by_cases k6 : k = 6
          · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6] at hne ⊢
            obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 0
            obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ _ _ e2 r1 (r3 h0) (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)] at hne ⊢
          rw [← t26_eq hh]
          by_cases op : q26 k = 1
          · simp only [bT op, ite_true] at hne ⊢
            obtain ⟨out, g1, g2⟩ := IH E d s _ _ e2 hr h0 (by omega) (hfE _) hne
            rw [g2, cp]; exact fin2 g1 (by simp)
          simp only [bF op, Bool.false_eq_true, ite_false] at hne ⊢
          by_cases k33 : k = 33
          · simp only [bT k33, ite_true, (sA 33 (by decide) (by decide)).2 k33] at hne ⊢
            obtain ⟨out, g1, g2⟩ := IH E (d - 1) s _ _ e2 (rep_dec hr dn) h0 (by omega) (hfE _) hne
            rw [g2]; exact fin2 g1 (by simp [bpush_eq])
          · simp only [bF k33, Bool.false_eq_true, ite_false] at hne; simp [bnew] at hne
        · rw [ite_eq_right (bN c16)] at hne; simp [bnew] at hne
    · -- the end of the text
      have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t71, ite_eq_right hlt] at hne ⊢
      sel
      rw [hiE, List.drop_length]
      by_cases d0 : d = 0
      · subst d0
        by_cases b0 : bget s 0 = 0
        · have hr1 := (rep_len1 hr).2 rfl
          simp at hr1; subst hr1
          simp [cgo, b0]
        · exact absurd h0 b0
      · simp [d0, bnew] at hne

/-! ### the rewrite's output is short: at most 100 words per step, and 11 per cell left on the stack -/

theorem popD_len : ∀ cs : List Nat, (popD cs).1.length + 11 * (popD cs).2.length ≤ 11 * cs.length
  | [] => by simp [popD]
  | c :: r => by
    have := popD_len r
    unfold popD
    split
    · simp [ZERO]; omega
    split
    · simp; omega
    · simp

theorem popO_len : ∀ cs : List Nat, (popO cs).1.length + 11 * (popO cs).2.length ≤ 11 * cs.length
  | [] => by simp [popO]
  | c :: r => by
    have := popO_len r
    unfold popO
    split
    · simp; omega
    · simp

theorem lvlEnd_len {a w : List UInt64} {cs cs' : List Nat} (h : lvlEnd a cs = some (w, cs')) :
    w.length ≤ 21 ∧ cs'.length + 1 = cs.length := by
  unfold lvlEnd at h
  split at h
  · split at h
    · cases h; simp [EQ1]
    split at h
    · cases h; constructor
      · split <;> simp [EQ1, ZERO]
      · simp
    · cases h
  · cases h

theorem chainEnd_len {a w : List UInt64} {cs cs' : List Nat} (h : chainEnd a cs = some (w, cs')) :
    w.length + 11 * cs'.length ≤ 60 + 11 * cs.length := by
  have p1 := popD_len cs
  unfold chainEnd at h
  split at h
  · split at h
    · cases h; simp [ONE, EQ1]; omega
    · obtain ⟨⟨w', c'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      have p2 := popO_len (popD cs).2
      have := lvlEnd_len h1
      simp [ONE, EQ1, ZERO]; omega
  · split at h
    · cases h
    · obtain ⟨⟨w', c'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      have := lvlEnd_len h1
      simp [ONE]; omega

theorem map_some {g : List UInt64 → List UInt64} {X : Option (List UInt64)} {out : List UInt64}
    (h : X.map g = some out) : ∃ o', X = some o' ∧ out = g o' := by
  obtain ⟨o', h1, h2⟩ := Option.map_eq_some_iff.1 h; exact ⟨o', h1, h2.symm⟩

set_option hygiene false in
/-- one branch of `cgo_len`: split the branch's tests, then each leaf is a recursive call -/
macro "cgo_leaf" : tactic => `(tactic| (
    repeat' (first | (split at h) | (cases h; done))
    all_goals first
      | (cases h; done)
      | (obtain ⟨o', h1, rfl⟩ := map_some h; have := IH _ _ _ h1
         (try split) <;> (try split) <;> simp only [List.length_append, List.length_cons, List.length_nil, XM, ZERO,
           List.length_tail] at this ⊢ <;> omega)
      | (have := IH _ _ _ h; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega)
      | (obtain ⟨⟨w, cs'⟩, hc, h⟩ := Option.bind_eq_some_iff.1 h
         try simp only at h
         obtain ⟨o', h1, rfl⟩ := map_some h
         have := IH _ _ _ h1; have := chainEnd_len hc
         simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega)))

theorem cgo_len : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (out : List UInt64), cgo f ts cs = some out →
    out.length ≤ 100 * f + 11 * cs.length + ts.length
  | 0, _, _, _, h => by simp [cgo] at h
  | f + 1, [], cs, out, h => by
    simp only [cgo] at h; split at h
    · cases h; simp
    · cases h
  | f + 1, x :: xs, [], out, h => by simp [cgo] at h
  | f + 1, x :: xs, c :: rest, out, h => by
    simp only [cgo] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have ea := splitTok_app hs
    have la : xs.length + 1 = a.length + r.length := by have := congrArg List.length ea; simpa using this
    have IH := fun ts' cs' out' (h' : cgo f ts' cs' = some out') => cgo_len f ts' cs' out' h'
    simp only at h
    by_cases c0 : c = 0
    · rw [ite_eq_left c0] at h; cgo_leaf
    rw [ite_eq_right c0] at h
    by_cases c12 : c = 1 ∨ c = 2
    · rw [ite_eq_left c12] at h; cgo_leaf
    rw [ite_eq_right c12] at h
    by_cases c3 : c = 3
    · rw [ite_eq_left c3] at h; cgo_leaf
    rw [ite_eq_right c3] at h
    by_cases c45 : c = 4 ∨ c = 5
    · rw [ite_eq_left c45] at h; cgo_leaf
    rw [ite_eq_right c45] at h
    by_cases c69 : 6 ≤ c ∧ c ≤ 9
    · rw [ite_eq_left c69] at h; cgo_leaf
    rw [ite_eq_right c69] at h
    by_cases c1011 : c = 10 ∨ c = 11
    · rw [ite_eq_left c1011] at h; cgo_leaf
    rw [ite_eq_right c1011] at h
    by_cases c16 : c = 16
    · rw [ite_eq_left c16] at h; cgo_leaf
    rw [ite_eq_right c16] at h; cases h

/-! ### the stage -/

/-- the converse of `t27_sound`: a text with nothing to rewrite takes the code's short path -/
theorem t27_complete : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < n → noRw f (t.drop i.toNat) = true → t27 n t i = 1
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, f, t, i, ht, hi, hn, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by cases f <;> simp_all [noRw]⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t27, ite_eq_left hlt]
      rw [drop_cons' hl] at h
      by_cases c1 : t0 t i = 0
      · have := t0_none t i ht hl c1
        rw [drop_cons' hl] at this
        simp only [noRw] at h; rw [this] at h; exact absurd h (by simp)
      simp only [bF c1, Bool.false_eq_true, ite_false]
      obtain ⟨e1, e2, e3, hs, hh⟩ := tok_at t i ht hl c1
      have IH := fun (h' : noRw f (t.drop (t0 t i).toNat) = true) => t27_complete n f t (t0 t i) ht e2 (by omega) h'
      have hq := t23_kOf t (t0 t i) ht e2
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      generalize hk : bget t i = k at *
      rw [drop_cons' hl] at e3
      simp only [noRw, e3] at h
      by_cases k32 : k = 32
      · rw [ite_eq_left (bT k32)]
        rw [ite_eq_left ((single_iff hh hs (by decide) (by decide)).2 k32)] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have q1 : t23 16777216 t E 0 0 0 0 0 0 0 = 1 := UInt64.toNat_inj.1 (by rw [hq, h.1]; rfl)
        rw [ite_eq_left (bT q1)]; exact IH h.2
      · rw [ite_eq_right (by simpa using k32)]
        rw [ite_eq_right (fun e => k32 ((single_iff hh hs (by decide) (by decide)).1 e)), isNew_head hh] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        have nw : ¬ (59 < k ∧ k < 67) := fun e => by rw [(new_iff k).1 e] at h; exact absurd h.1 (by decide)
        by_cases a : 59 < k
        · rw [ite_eq_left a, ite_eq_right (fun b => nw ⟨a, b⟩)]; exact IH h.2
        · rw [ite_eq_right a]; exact IH h.2
    · simp only [t27, ite_eq_right hlt]

theorem t20_nil : t20 [] = [] := by
  simp [t20, t21, t11, bsize]

/-- **the condition stage is sound**: if the match stage accepts `C.t41`'s output, `C.t41` meets `DsSpec.cmpDs` -/
theorem t41_sound (u : Buf) (hu : u.length < 16777216) (h : t20 (t41 u) ≠ []) :
    cmpDs u = some (t41 u) ∧ (t41 u).length < 16777216 := by
  have h1 : t41 u ≠ [] := by intro e; rw [e, t20_nil] at h; exact h rfl
  unfold cmpDs
  rw [ite_eq_left (by simpa using hu)]
  unfold t41 at h1 ⊢
  by_cases c : t27 16777216 u 0 = 1
  · have := t27_sound 16777216 (u.length + 1) u 0 hu (by simp) (by simp) c
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [ite_eq_left this, ite_eq_left (bT c)]
    exact ⟨rfl, hu⟩
  · have nr : ¬ noRw (u.length + 1) u = true := fun e => c (t27_complete 16777216 (u.length + 1) u 0 hu (by simp) (by simpa using hu)
      (by simpa using e))
    rw [ite_eq_right nr]
    rw [ite_eq_right (by simpa using c)] at h1 ⊢
    simp only at h1 ⊢
    have hb : bsize (t71 33554432 u 0 0 (bpush bnew 0) bnew) < 16777216 := by
      by_cases e : bsize (t71 33554432 u 0 0 (bpush bnew 0) bnew) < 16777216
      · exact e
      · rw [ite_eq_right e] at h1; exact absurd rfl h1
    rw [ite_eq_left hb] at h1 ⊢
    have r0 : Rep (bpush bnew 0) 0 [0] := rep0
    obtain ⟨out, g1, g2⟩ := t71_sound 33554432 u 0 0 (bpush bnew 0) bnew [0] (2 * u.length + 2) hu (by simp) r0 rfl
      (by simp [bpush, bnew]) (by simp [ind]) h1
    simp only [UInt64.toNat_zero, List.drop_zero] at g1
    rw [g2] at hb ⊢
    simp only [bnew, List.nil_append] at hb ⊢
    have hl := cgo_len _ _ _ _ g1
    have hl' : out.length < 16777216 := by
      rw [UInt64.lt_iff_toNat_lt] at hb; simp [bsize] at hb; simp at hl; omega
    rw [g1, Option.bind_some, ite_eq_left hl']
    exact ⟨rfl, hl'⟩

end DsSpec
