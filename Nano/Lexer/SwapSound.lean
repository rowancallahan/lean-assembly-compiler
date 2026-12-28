/- Nano/Lexer/SwapSound: the clause-order step `C.t58` (Nano/Lexer/Dsg.lean) meets its specification `DsSpec.dsS`:
`t58_sound : C.t58 t ≠ [] → DsSpec.dsS t = some (C.t58 t)`.  Testing/notes/FE_FUEL.md. -/
import Nano.Lexer.DsSound
import Nano.Lexer.FunSound
namespace DsSpec
open C

theorem head_drop (t : Buf) (e x : UInt64) (hx : x ≠ 0) : (t.drop e.toNat).head? = some x ↔ bget t e = x := by
  rw [BufL.bget_eq_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  cases t[e.toNat]? with
  | none => simp; exact fun e' => hx e'.symm
  | some y => simp

/-- a step pattern: a `+` before the `=>` (t158) -/
theorem t158_eq : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f →
    t.length - i.toNat < n → (t158 n t i == 1) = plusP f (t.drop i.toNat)
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, f, t, i, ht, hi, hf, hn => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t158, plusP]
    by_cases hlt : i < bsize t
    case neg =>
      have := (not_congr (lt_bsize ht)).1 hlt
      rw [ite_eq_right hlt, List.drop_eq_nil_of_le (by omega)]; simp [splitTok]
    have hl := (lt_bsize ht).1 hlt
    rw [ite_eq_left hlt]
    by_cases c1 : t0 t i = 0
    · rw [FunSpec.t0_none t i ht hl c1, ite_eq_left (bT c1)]; rfl
    rw [ite_eq_right (bN c1)]
    have a := FunSpec.at_tok t i ht hl c1
    rw [a.sp]
    simp only []
    by_cases h10 : bget t i = 10
    · have := (a.one 10 (by decide) (by decide)).2 h10
      rw [ite_eq_left (bT h10), this]; rfl
    have n10 := (not_congr (a.one 10 (by decide) (by decide))).2 h10
    rw [ite_eq_right (bN h10)]
    by_cases h19 : bget t i = 19
    · have := (a.one 19 (by decide) (by decide)).2 h19
      rw [ite_eq_left (bT h19), this]; rfl
    have n19 := (not_congr (a.one 19 (by decide) (by decide))).2 h19
    have := a.lt; have := a.le
    rw [ite_eq_right (bN h19), t158_eq n f t _ ht a.le (by omega) (by omega)]
    rw [beq_eq_false_iff_ne.2 n10, bne_iff_ne.2 n19]; rfl

/-- `plusP` does not depend on its fuel where the text has tokens to the end -/
theorem plusP_fuel : ∀ (f g : Nat) (r : List UInt64) (b : Bool), noSwap g r b = true → plusP g r = false → plusP f r = false
  | 0, _, _, _, _, _ => rfl
  | _ + 1, 0, _, _, h, _ => by simp [noSwap] at h
  | f + 1, g + 1, [], _, _, _ => rfl
  | f + 1, g + 1, x :: xs, b, h, hp => by
    simp only [noSwap] at h
    simp only [plusP] at hp ⊢
    split at h
    · cases h
    rename_i y r hs
    rw [hs] at hp ⊢
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hp ⊢
    refine ⟨hp.1, hp.2.imp id fun e => ?_⟩
    split at h
    · exact plusP_fuel f g r _ (Bool.and_eq_true_iff.1 h).2 e
    · exact plusP_fuel f g r _ h e

theorem slice_split {t : Buf} {i e b : Nat} (h1 : i ≤ e) (h2 : e ≤ b) : slice t i b = slice t i e ++ slice t e b := by
  unfold slice
  rw [show b - i = (e - i) + (b - e) by omega, List.take_add, List.drop_drop]
  congr 3; omega

theorem slice_self (t : Buf) (i : Nat) : slice t i i = [] := by simp [slice]

/-! ### no step clause first (t55) -/

theorem t55_sound : ∀ (n f : Nat) (t : Buf) (i a : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → (a = 0 ∨ a = 1) → t55 n t i a = 1 → noSwap f (t.drop i.toNat) (a == 1) = true
  | 0, _, _, _, _, _, _, _, _, h => by simp [t55] at h
  | n + 1, f, t, i, a, ht, hi, hf, ha, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t55] at h
    by_cases hlt : i < bsize t
    case neg =>
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noSwap]
    rw [ite_eq_left hlt] at h
    have hl := (lt_bsize ht).1 hlt
    have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
    rw [ite_eq_right (by simpa using c1)] at h
    obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
    have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
      fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
    generalize hE : t0 t i = E at *
    generalize hA : slice t i.toNat E.toNat = A at *
    rw [drop_cons' hl] at e3 ⊢
    simp only [noSwap, e3]
    by_cases k18 : bget t i = 18
    · have a18 : A = [18] := (single 18 (by decide) (by decide)).2 k18
      simp only [bT k18, ite_true, a18] at h ⊢
      rcases ha with rfl | rfl
      · simp only [b01, Bool.false_eq_true, ite_false] at h
        have IH := t55_sound n f t E 0 ht e2 (by omega) (.inl rfl) h
        simp only [b01] at IH
        simp [IH]
      · simp only [b11, ite_true, t158_eq 16777216 f t E ht e2 (by omega) (by omega)] at h
        by_cases k14 : plusP f (t.drop E.toNat) = true
        · rw [ite_eq_left k14] at h; cases h
        rw [ite_eq_right k14] at h
        have IH := t55_sound n f t E 0 ht e2 (by omega) (.inl rfl) h
        simp only [b01] at IH
        simp [IH, k14]
    have nA18 : A ≠ [18] := fun e' => k18 ((single 18 (by decide) (by decide)).1 e')
    simp only [bF k18, Bool.false_eq_true, ite_false, nA18] at h ⊢
    by_cases k17 : bget t i = 17
    · have a17 : A = [17] := (single 17 (by decide) (by decide)).2 k17
      simp only [bT k17, ite_true, a17] at h ⊢
      have IH := t55_sound n f t E 1 ht e2 (by omega) (.inr rfl) h
      simp only [b11] at IH
      simpa using IH
    have nA17 : A ≠ [17] := fun e' => k17 ((single 17 (by decide) (by decide)).1 e')
    simp only [bF k17, Bool.false_eq_true, ite_false] at h
    have IH := t55_sound n f t E a ht e2 (by omega) ha h
    have : (A == [17]) = false := by simpa using nA17
    simpa [this] using IH

/-- on a text with no step clause first, a successful run of `swap` copies it -/
theorem swap_noSwap : ∀ (f g : Nat) (ts : List UInt64) (a : Bool) (out : List UInt64), noSwap g ts a = true →
    swap f ts a = some out → out = ts
  | 0, _, _, _, _, _, h => by simp [swap] at h
  | f + 1, g, [], a, out, _, h => by
    simp only [swap] at h; cases h; rfl
  | f + 1, 0, _ :: _, _, _, hn, _ => by simp [noSwap] at hn
  | f + 1, g + 1, x :: xs, a, out, hn, h => by
    simp only [noSwap] at hn
    split at hn
    · cases hn
    rename_i y r hs
    have ea := splitTok_app hs
    simp only [swap, hs, Option.bind_some] at h
    by_cases h18 : y = [18]
    · rw [ite_eq_left h18] at hn h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hn
      obtain ⟨hm, hr⟩ := hn
      have nw : ¬ (a = true ∧ plusP f r = true) := by
        rintro ⟨e1, e2⟩
        rcases hm with e | e
        · rw [e1] at e; cases e
        · rw [plusP_fuel f g r _ hr e] at e2; cases e2
      rw [ite_eq_right nw] at h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [swap_noSwap f g r false o' hr h1, ea, h18]; rfl
    rw [ite_eq_right h18] at hn h
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [swap_noSwap f g r _ o' hn h1, ea]

/-! ### the next `|` or `def` (t56) -/

theorem t56_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t56 n t i ≠ 0 →
    i.toNat ≤ (t56 n t i).toNat ∧ (t56 n t i).toNat ≤ t.length ∧
      seg f (t.drop i.toNat) = some (slice t i.toNat (t56 n t i).toNat, t.drop (t56 n t i).toNat)
  | 0, _, _, _, _, _, _, h => by simp [t56] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t56] at h ⊢
    by_cases hlt : i < bsize t
    case neg =>
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [ite_eq_right hlt]
      refine ⟨Nat.le_refl _, hi, ?_⟩
      rw [slice_self, this]; simp [seg]
    rw [ite_eq_left hlt] at h ⊢
    have hl := (lt_bsize ht).1 hlt
    have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; exact h rfl
    rw [ite_eq_right (by simpa using c1)] at h ⊢
    obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
    have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
      fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
    generalize hE : t0 t i = E at *
    generalize hA : slice t i.toNat E.toNat = A at *
    have e3' := e3
    rw [drop_cons' hl] at e3'
    by_cases k18 : bget t i = 18
    · have a18 : A = [18] := (single 18 (by decide) (by decide)).2 k18
      rw [ite_eq_left (bT k18)]
      refine ⟨Nat.le_refl _, hi, ?_⟩
      rw [slice_self, drop_cons' hl]
      simp only [seg, e3', Option.bind_some, a18, true_or, ite_true]
    have nA18 : A ≠ [18] := fun e' => k18 ((single 18 (by decide) (by decide)).1 e')
    rw [ite_eq_right (bN k18)] at h ⊢
    by_cases k1 : bget t i = 1
    · have a1 : A = [1] := (single 1 (by decide) (by decide)).2 k1
      rw [ite_eq_left (bT k1)]
      refine ⟨Nat.le_refl _, hi, ?_⟩
      rw [slice_self, drop_cons' hl]
      simp only [seg, e3', Option.bind_some, a1, or_true, ite_true]
    have nA1 : A ≠ [1] := fun e' => k1 ((single 1 (by decide) (by decide)).1 e')
    rw [ite_eq_right (bN k1)] at h ⊢
    obtain ⟨g1, g2, g3⟩ := t56_sound n f t E ht e2 (by omega) h
    refine ⟨by omega, g2, ?_⟩
    rw [drop_cons' hl]
    simp only [seg, e3', Option.bind_some, nA18, nA1, or_self, ite_false, g3, Option.map_some]
    rw [slice_split (Nat.le_of_lt e1) g1, hA]

theorem seg_app : ∀ (f : Nat) (ts s r : List UInt64), seg f ts = some (s, r) → ts = s ++ r
  | 0, _, _, _, h => by simp [seg] at h
  | f + 1, [], s, r, h => by simp only [seg, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | f + 1, x :: xs, s, r, h => by
    simp only [seg] at h
    obtain ⟨⟨a, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨⟨s', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
      rw [splitTok_app hs, seg_app f r0 s' r' h1]; simp

/-! ### the exchange (t57) and the step (t58) -/

theorem t57_sound : ∀ (n : Nat) (t : Buf) (i a : UInt64) (o : Buf) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → t.length - i.toNat < f → (a = 0 ∨ a = 1) → t57 n t i a o ≠ [] →
    ∃ out, swap f (t.drop i.toNat) (a == 1) = some out ∧ t57 n t i a o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [t57, bnew] at h
  | n + 1, t, i, a, o, f, ht, hi, hf, ha, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hnb : ∀ {x : Buf}, x = bnew → x ≠ [] → False := fun e hx => hx (by rw [e]; rfl)
    by_cases hlt : i < bsize t
    case neg =>
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t57, ite_eq_right hlt]
      exact ⟨[], by rw [this]; simp [swap], by simp⟩
    have hl := (lt_bsize ht).1 hlt
    simp only [t57, ite_eq_left hlt] at h ⊢
    have c1 : t0 t i ≠ 0 := by
      intro e'; simp only [e', beq_self_eq_true, ite_true, ite_true] at h; exact h rfl
    simp only [bF c1, Bool.false_eq_true, ite_false, ite_false] at h ⊢
    obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
    have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
      fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
    generalize hE : t0 t i = E at *
    generalize hA : slice t i.toNat E.toNat = A at *
    have e3' := e3
    rw [drop_cons' hl] at e3' ⊢
    simp only [swap, e3', Option.bind_some]
    by_cases k18 : bget t i = 18
    · have a18 : A = [18] := (single 18 (by decide) (by decide)).2 k18
      simp only [bT k18, ite_true, ite_true, a18] at h ⊢
      -- the plain step: copy the `|`
      have plain : t57 n t E 0 (bpush o 18) ≠ [] →
          ∃ out, (swap f (t.drop E.toNat) false).map (18 :: ·) = some out ∧ t57 n t E 0 (bpush o 18) = o ++ out := by
        intro hn'
        obtain ⟨out, g1, g2⟩ := t57_sound n t E 0 _ f ht e2 (by omega) (.inl rfl) hn'
        refine ⟨18 :: out, by simp only [b01] at g1; rw [g1]; rfl, ?_⟩
        rw [g2]; simp [bpush]
      rcases ha with rfl | rfl
      · simp only [b01, Bool.false_eq_true, ite_false, ite_false, false_and] at h ⊢
        exact plain h
      simp only [b11, ite_true, ite_true, true_and] at h ⊢
      simp only [t158_eq 16777216 f t E ht e2 (by omega) (by omega)] at h ⊢
      by_cases k14 : plusP f (t.drop E.toNat) = true
      case neg =>
        simp only [k14, Bool.false_eq_true, ite_false, ite_false] at h ⊢
        exact plain h
      simp only [k14, ite_true, ite_true] at h ⊢
      generalize hB : t56 16777216 t E = B at h ⊢
      have hB0 : B ≠ 0 := by
        intro e'; simp only [e', beq_self_eq_true, ite_true, ite_true] at h; exact hnb rfl h
      simp only [bF hB0, Bool.false_eq_true, ite_false, ite_false] at h ⊢
      obtain ⟨b1, b2, b3⟩ := t56_sound 16777216 f t E ht e2 (by omega) (by rw [hB]; exact hB0)
      rw [hB] at b1 b2 b3
      by_cases hBl : B < bsize t
      case neg => rw [ite_eq_right hBl] at h; exact (hnb rfl h).elim
      rw [ite_eq_left hBl] at h ⊢
      have hBl' := (lt_bsize ht).1 hBl
      by_cases kB : bget t B = 18
      case neg => rw [ite_eq_right (bN kB)] at h; exact (hnb rfl h).elim
      rw [ite_eq_left (bT kB)] at h ⊢
      have hB1 : (B + 1).toNat = B.toNat + 1 := add1 (by omega)
      generalize hC : t56 16777216 t (B + 1) = Cc at h ⊢
      have hC0 : Cc ≠ 0 := by
        intro e'; simp only [e', beq_self_eq_true, ite_true, ite_true] at h; exact hnb rfl h
      simp only [bF hC0, Bool.false_eq_true, ite_false, ite_false] at h ⊢
      obtain ⟨d1, d2, d3⟩ := t56_sound 16777216 f t (B + 1) ht (by omega) (by omega) (by rw [hC]; exact hC0)
      rw [hC] at d1 d2 d3
      rw [hB1] at d1 d3
      obtain ⟨out, g1, g2⟩ := t57_sound n t Cc 0 _ f ht d2 (by omega) (.inl rfl) h
      have hdB : t.drop B.toNat = 18 :: t.drop (B.toNat + 1) := by
        rw [drop_cons' hBl', ← BufL.bget_eq_getD, kB]
      refine ⟨18 :: slice t (B.toNat + 1) Cc.toNat ++ 18 :: slice t E.toNat B.toNat ++ out, ?_, ?_⟩
      · simp only [b3, Option.bind_some, hdB, d3]
        simp only [b01] at g1; rw [g1]; rfl
      · rw [g2, t6_eq _ t _ _ _ ht b2 b1 (by omega), t6_eq _ t _ _ _ ht d2 (by omega) (by omega), hB1]
        simp [bpush]
    have nA18 : A ≠ [18] := fun e' => k18 ((single 18 (by decide) (by decide)).1 e')
    simp only [bF k18, Bool.false_eq_true, ite_false, ite_false, nA18] at h ⊢
    by_cases k17 : bget t i = 17
    · have a17 : A = [17] := (single 17 (by decide) (by decide)).2 k17
      simp only [bT k17, ite_true, ite_true, a17] at h ⊢
      obtain ⟨out, g1, g2⟩ := t57_sound n t E 1 _ f ht e2 (by omega) (.inr rfl) h
      refine ⟨17 :: out, by simp only [b11] at g1; simp [g1], ?_⟩
      rw [g2]; simp [bpush]
    have nA17 : (A == [17]) = false := by
      simpa using fun e' => k17 ((single 17 (by decide) (by decide)).1 e')
    simp only [bF k17, Bool.false_eq_true, ite_false, ite_false, nA17, Bool.or_false] at h ⊢
    obtain ⟨out, g1, g2⟩ := t57_sound n t E a _ f ht e2 (by omega) ha h
    refine ⟨A ++ out, by rw [g1]; rfl, ?_⟩
    rw [g2, t6_eq _ t _ _ _ ht e2 (by omega) (by omega), hA]; simp

/-- the exchange keeps the number of words -/
theorem swap_len : ∀ (f : Nat) (ts : List UInt64) (a : Bool) (out : List UInt64), swap f ts a = some out →
    out.length = ts.length
  | 0, _, _, _, h => by simp [swap] at h
  | f + 1, [], a, out, h => by simp only [swap] at h; cases h; rfl
  | f + 1, x :: xs, a, out, h => by
    simp only [swap] at h
    obtain ⟨⟨y, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have ea := splitTok_app hs
    rw [ea]
    split at h
    · rename_i h18
      split at h
      · obtain ⟨⟨s1, r1⟩, q1, h⟩ := Option.bind_eq_some_iff.1 h
        simp only at h
        split at h
        · rename_i r2
          obtain ⟨⟨s2, r3⟩, q2, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨o', q3, rfl⟩ := Option.map_eq_some_iff.1 h
          have l3 := swap_len f r3 false o' q3
          have a1 : r = s1 ++ 18 :: r2 := seg_app f _ _ _ q1
          have a2 : r2 = s2 ++ r3 := seg_app f _ _ _ q2
          rw [h18, a1, a2]
          simp only [List.length_append, List.length_cons, List.length_nil, l3]
          omega
        · cases h
      · obtain ⟨o', q3, rfl⟩ := Option.map_eq_some_iff.1 h
        have l3 := swap_len f r false o' q3
        simp [h18, l3]
    · obtain ⟨o', q3, rfl⟩ := Option.map_eq_some_iff.1 h
      have l3 := swap_len f r _ o' q3
      simp [l3]

theorem dsS_len {ts o : List UInt64} (h : dsS ts = some o) : o.length = ts.length := by
  unfold dsS at h
  split at h
  · cases h; rfl
  · exact swap_len _ _ _ _ h

theorem t58_nil : t58 [] = [] := by simp [t58, t55, bsize]

theorem t58_sound (t : Buf) (ht : t.length < 16777216) (h : t58 t ≠ []) : dsS t = some (t58 t) := by
  unfold t58 at h ⊢
  unfold dsS
  by_cases h35 : t55 16777216 t 0 0 = 1
  · rw [ite_eq_left (bT h35)]
    have := t55_sound _ (t.length + 1) t 0 0 ht (by simp) (by simp) (.inl rfl) h35
    simp only [UInt64.toNat_zero, List.drop_zero, b01] at this
    rw [ite_eq_left this]
  simp only [bF h35, Bool.false_eq_true, ite_false] at h ⊢
  obtain ⟨out, g1, g2⟩ := t57_sound 16777216 t 0 0 bnew (t.length + 1) ht (by simp) (by simp) (.inl rfl) h
  simp only [UInt64.toNat_zero, List.drop_zero, b01] at g1
  rw [g2]
  simp only [bnew, List.nil_append]
  by_cases hm : noSwap (t.length + 1) t false = true
  · rw [ite_eq_left hm, swap_noSwap _ _ t false out hm g1]
  · rw [ite_eq_right hm, g1]

end DsSpec
