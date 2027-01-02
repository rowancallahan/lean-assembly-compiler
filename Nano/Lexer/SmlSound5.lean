/- Nano/Lexer/SmlSound5: the code of the small forms (Nano/Lexer/Sml3.lean) against `SmlSpec`, part 5: `min` and `max` with values in parentheses (`mm`), the walk with a stack (`t524_sound`). -/
import Nano.Lexer.Sml3
import Nano.Lexer.SmlSound4
import Nano.Lexer.OpSound
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

theorem ks815 (a : W) : (([[8], [15]] : List W).contains a = true ∨ a = [7]) ↔ (a = [8] ∨ a = [15] ∨ a = [7]) := by simp [or_assoc]
theorem subadd (q : UInt64) : q + 1 - 1 = q := UInt64.add_sub_cancel q 1

/-- what `t520` finds -/
def Opd (t : Buf) (r i : UInt64) (n : W) (L : List W) : Option (List W × W × List W) → UInt64 → Prop
  | none, q => q = 0
  | some (E, x, R), q => q ≠ 0 ∧ TokIn t r q R ∧ ((E ≠ [] ∧ x = n ∧ bget t i = 6 ∧ TokIn t (q - 1) (i + 1) E ∧ TokIn t r (q - 1) ([7] :: R) ∧ i.toNat + 1 < (q - 1).toNat ∧ (q - 1).toNat + 1 = q.toNat ∧ E.length + R.length + 2 ≤ L.length) ∨
      (E = [] ∧ bget t i ≠ 6 ∧ q = t0 t i ∧ L = x :: R ∧ TokIn t q i [x]))
theorem t520_sound (T : t.length < 16777216) {r i : UInt64} {L : List W} (n : W) (h : TokIn t r i L) (hr : r.toNat ≤ t.length) : Opd t r i n L (opnd n L) (t520 t r i) := by
  cases L with
  | nil =>
    have h : i = r := h
    subst h; rw [t520, ite_eq_right (UInt64.lt_irrefl i)]; exact rfl
  | cons a L =>
    rw [t520, ite_eq_left h.lt]; dsimp only
    have ll := len_lt T h hr; simp only [List.length_cons] at ll
    by_cases c6 : bget t i = 6
    · rw [ite_eq_left (bT c6)]
      obtain rfl := (h.one T 6 (by decide) (by decide)).2 c6
      obtain ⟨-, -, h1⟩ := step1 T (by decide) (by decide) h
      obtain ⟨g1, g2⟩ := t501_sound T (c1 := 8) (c2 := 15) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ks815 16777216 L (i + 1) 0 h1 (by omega) (by simp; omega)
      have ul := upTo_len [[8], [15]] L 0
      simp only [UInt64.toNat_zero] at g1 g2
      simp only [opnd]
      generalize t501 16777216 t r 8 15 (i + 1) 0 = q at g1 g2 ⊢
      generalize upTo [[8], [15]] L 0 = u at g1 g2 ul ⊢
      obtain ⟨E, R1⟩ := u
      simp only at g1 g2 ul ⊢
      have w7 := wordAt' T g2 (c := 7) (by decide) (by decide) (by decide)
      have nE := nil_iff g1
      by_cases x7 : ¬ R1.head? = some [7]
      · have : ¬ ((if q == i + 1 then 0 else if q < r then bget t q else 0) == 7) = true := by
          by_cases y : q = i + 1
          · simp [y]
          · rw [ite_eq_right (by simpa using y)]; exact mt w7.1 x7
        rw [ite_eq_right this]
        split
        · exact absurd rfl x7
        · exact rfl
      have x7 := Decidable.not_not.1 x7
      obtain ⟨R2, rfl⟩ : ∃ R2, R1 = [7] :: R2 := by
        cases R1 with
        | nil => cases x7
        | cons b R => simp at x7; subst x7; exact ⟨R, rfl⟩
      obtain ⟨-, -, h2⟩ := step1 T (by decide) (by decide) g2
      have q1 := add1_lt T g2
      have i1 := add1_lt T h
      simp only
      by_cases e0 : E = []
      · have y := nE.1 e0
        rw [ite_eq_left (Or.inl e0), ite_eq_right (by simp [y])]; exact rfl
      have y : ¬ (q == i + 1) = true := by simpa using mt nE.2 e0
      rw [ite_eq_right y, ite_eq_left (w7.2 rfl)]
      have w55 := wordAt' T h2 (c := 55) (by decide) (by decide) (by decide)
      by_cases x55 : R2.head? = some [55]
      · rw [ite_eq_left (Or.inr x55), ite_eq_left (w55.2 x55)]; exact rfl
      · rw [ite_eq_right (by simp [e0, x55]), ite_eq_right (mt w55.1 x55)]
        have le := g1.le
        have : 1 ≤ E.length := List.length_pos_iff.2 e0
        simp only [List.length_cons] at ul ⊢
        refine ⟨fun z => ?_, h2, .inl ⟨e0, rfl, c6, by rw [subadd]; exact g1, by rw [subadd]; exact g2, by rw [subadd]; omega, by rw [subadd]; omega, by simp only [List.length_cons]; omega⟩⟩
        rw [z] at q1; simp at q1
    · rw [ite_eq_right (by simpa using c6)]
      have a6 : a ≠ [6] := mt (h.one T 6 (by decide) (by decide)).1 c6
      have cond : ((if bget t i == 14 then k1 else if bget t i == 5 then 1 else 0) == 1) = true ↔ (isNm a = true ∨ a.head? = some 5) := by
        rw [isNm_iff h, h.head]
        by_cases x : bget t i = 14
        · simp [x, k1]
        · by_cases y : bget t i = 5 <;> simp [x, y]
      have sp : opnd n (a :: L) = if isNm a = true ∨ a.head? = some 5 then some ([], a, L) else none := by
        rw [opnd.eq_def]; split <;> simp_all
      rw [sp]
      by_cases c : isNm a = true ∨ a.head? = some 5
      · rw [ite_eq_left c, ite_eq_left (cond.2 c)]
        refine ⟨fun z => ?_, h.2.2.2.2, .inr ⟨rfl, c6, rfl, rfl, consm h rfl⟩⟩
        have := h.2.1; rw [z] at this; simp at this
      · rw [ite_eq_right c, ite_eq_right (mt cond.1 c)]; exact rfl

/-- `p'` is the first word of the token `p` (0: no token) -/
def Hd (p' : UInt64) (p : W) : Prop := (p = [] ∧ p' = 0) ∨ (p.head? = some p' ∧ (p' ≠ 5 → p' ≠ 14 → p = [p']))
theorem Hd.tok (T : t.length < 16777216) {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) : Hd (bget t i) a :=
  .inr ⟨h.head, fun c5 c14 => (h.one T _ c5 c14).2 rfl⟩
theorem t521_sound {p' : UInt64} {p : W} (h : Hd p' p) : (t521 p' == 1) = true ↔ argPos p = true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · decide
  · by_cases c5 : p' = 5
    · subst c5; simp [t521, argPos, h1]
    by_cases c14 : p' = 14
    · subst c14; simp [t521, argPos, h1]
    obtain rfl := h2 c5 c14
    unfold t521 argPos
    simp only [List.head?_cons, List.length_cons, List.length_nil, List.headD_cons, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
    by_cases c7 : p' = 7
    · subst c7; decide
    by_cases c31 : p' = 31
    · subst c31; decide
    have e39 : (39 : UInt64).toNat = 39 := rfl
    have e47 : (47 : UInt64).toNat = 47 := rfl
    have e48 : (48 : UInt64).toNat = 48 := rfl
    simp only [e39, e47, e48]
    by_cases x : p'.toNat < 39
    · simp [c5, c14, c7, c31, x]; try omega
    · by_cases y : p'.toNat < 48
      · simp [c5, c14, c7, c31, x, y]; try omega
      · simp [c5, c14, c7, c31, x, y]; try omega

theorem isFn (T : t.length < 16777216) {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) :
    ((if t100 t i (t0 t i) == 186488 then k1 else if t100 t i (t0 t i) == 186990 then 1 else 0) == 1) = true ↔ (OpSpec.fn a).isSome = true := by
  have hz : t0 t i ≠ 0 := by have := h.2.1; intro z; rw [z] at this; simp at this
  rw [h.2.2.2.1, OpSpec.fn_eq t i T h.1 hz]
  by_cases x : t100 t i (t0 t i) = 186488
  · simp [x, k1]
  · by_cases y : t100 t i (t0 t i) = 186990 <;> simp [x, y]

theorem bget_new5 {s X : Buf} {a b c d g : UInt64} (h : s.length < 2 ^ 63) :
    bget (s ++ ([a, b, c, d, g] ++ X)) (bsize s) = a ∧ bget (s ++ ([a, b, c, d, g] ++ X)) (bsize s + 1) = b ∧ bget (s ++ ([a, b, c, d, g] ++ X)) (bsize s + 2) = c ∧
    bget (s ++ ([a, b, c, d, g] ++ X)) (bsize s + 3) = d ∧ bget (s ++ ([a, b, c, d, g] ++ X)) (bsize s + 4) = g ∧ (bsize s).toNat = s.length ∧ (bsize s + 1).toNat = s.length + 1 := by
  have h0 : (bsize s).toNat = s.length := by simp only [bsize]; simp; omega
  have h1 : (bsize s + 1).toNat = s.length + 1 := by rw [UInt64.toNat_add, h0]; simp; omega
  have h2 : (bsize s + 2).toNat = s.length + 2 := by rw [UInt64.toNat_add, h0]; simp; omega
  have h3 : (bsize s + 3).toNat = s.length + 3 := by rw [UInt64.toNat_add, h0]; simp; omega
  have h4 : (bsize s + 4).toNat = s.length + 4 := by rw [UInt64.toNat_add, h0]; simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, h0, h1⟩
  · rw [BufL.bget_eq_getD, h0]; simp [List.getD_eq_getElem?_getD]
  · rw [BufL.bget_eq_getD, h1]; simp [List.getD_eq_getElem?_getD]
  · rw [BufL.bget_eq_getD, h2]; simp [List.getD_eq_getElem?_getD]
  · rw [BufL.bget_eq_getD, h3]; simp [List.getD_eq_getElem?_getD]
  · rw [BufL.bget_eq_getD, h4]; simp [List.getD_eq_getElem?_getD]

theorem m1_eq (o : W) : t280 103 o = o ++ M1 := by simp [t280, t26, bpush, M1]
theorem m2_eq (o : W) : t280 104 o = o ++ M2 := by simp [t280, t26, bpush, M2]
/-- a push of five words -/
theorem push5 (s : Buf) (a b c d g : UInt64) : t26 (t26 (t26 (t26 (t26 s a) b) c) d) g = s ++ [a, b, c, d, g] := by simp [t26, bpush]

/-- what happens at the end of an operand -/
def popped (m : Nat) (t : Buf) (z a u e : UInt64) (S : Buf) (k : UInt64) (o : Buf) : Buf :=
  if ((if z < u then bget t u else 0) == 6) = true then t524 m t (u + 1) 9 (S ++ [k, e - 1, a, u, e]) (bsize S) (t523 104 (t26 o 13)) else t524 m t e 7 S k (t522 t a u (t26 o 13))

/-- the walk over the tokens `L` of the region on top of the stack -/
theorem t524_run (T : t.length < 16777216) (f : Nat) : ∀ (L : List W) (n : Nat) (i p' k : UInt64) (s o : Buf) (p : W), TokIn t (bget s (k + 1)) i L → (bget s (k + 1)).toNat ≤ t.length → (k + 1).toNat < s.length →
    s.length + 5 * L.length < 2 ^ 60 → Hd p' p → L.length < f → t524 n t i p' s k o ≠ [] →
    ∃ R n' q' X, mm f p L = some R ∧ X.length ≤ 5 * L.length ∧ t524 n t i p' s k o = t524 n' t (bget s (k + 1)) q' (s ++ X) k (o ++ R.flatten) := by
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro L n i p' k s o p h hr hk hs hp hf hne
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  cases L with
  | nil => have h : i = _ := h; exact ⟨[], n, p', [], rfl, by simp, by rw [← h]; simp⟩
  | cons a L =>
  cases n with
  | zero => exact absurd rfl hne
  | succ n =>
  simp only [List.length_cons] at hs hf
  have inner : ∀ (nn : Nat) (E : List W) (z a1 a' u e : UInt64) (Y o1 : Buf), TokIn t z a1 E → z.toNat ≤ t.length → E.length < f → Y.length + 5 + 5 * E.length ≤ 5 * (L.length + 1) →
      t524 nn t a1 9 (s ++ Y ++ [k, z, a', u, e]) (bsize (s ++ Y)) o1 ≠ [] →
      ∃ R1 m X1, mm f [9] E = some R1 ∧ X1.length ≤ 5 * E.length ∧ t524 nn t a1 9 (s ++ Y ++ [k, z, a', u, e]) (bsize (s ++ Y)) o1 = popped m t z a' u e (s ++ (Y ++ [k, z, a', u, e] ++ X1)) k (o1 ++ R1.flatten) := by
    intro nn E z a1 a' u e Y o1 hE hz hl hY hn'
    have ls : (s ++ Y).length = s.length + Y.length := List.length_append
    obtain ⟨-, b1, -, -, -, b0, b01⟩ := bget_new5 (s := s ++ Y) (X := []) (a := k) (b := z) (c := a') (d := u) (g := e) (by omega)
    rw [List.append_nil] at b1
    obtain ⟨R1, n', q', X1, r1, r2, r3⟩ := IH f (by omega) E nn a1 9 (bsize (s ++ Y)) (s ++ Y ++ [k, z, a', u, e]) o1 [9] (by rw [b1]; exact hE) (by rw [b1]; exact hz) (by rw [b01]; simp; try omega)
      (by rw [List.length_append, ls]; simp only [List.length_cons, List.length_nil]; omega) (.inr ⟨rfl, fun _ _ => rfl⟩) hl hn'
    rw [b1] at r3
    cases n' with
    | zero => rw [r3] at hn'; exact absurd rfl hn'
    | succ m =>
      refine ⟨R1, m, X1, r1, r2, ?_⟩
      obtain ⟨d0, d1, d2, d3, d4, -, -⟩ := bget_new5 (s := s ++ Y) (X := X1) (a := k) (b := z) (c := a') (d := u) (g := e) (by omega)
      have nz : ¬ (bsize (s ++ Y) == 0) = true := fun y => by
        have y' : (bsize (s ++ Y)).toNat = 0 := by rw [beq_iff_eq.1 y]; rfl
        omega
      have es : s ++ Y ++ [k, z, a', u, e] ++ X1 = s ++ Y ++ ([k, z, a', u, e] ++ X1) := List.append_assoc ..
      rw [r3, es, t524]; dsimp only
      rw [d1, ite_eq_right (UInt64.lt_irrefl z), ite_eq_right nz, d0, d2, d3, d4, push5]
      unfold popped; simp only [List.append_assoc]
  have tail : ∀ (r3 : List W) (Y : Buf) (m : Nat) (i' p1 : UInt64) (p2 : W) (o2 : Buf), TokIn t (bget s (k + 1)) i' r3 → Hd p1 p2 → r3.length < f → Y.length + 5 * r3.length ≤ 5 * (L.length + 1) → t524 m t i' p1 (s ++ Y) k o2 ≠ [] →
      ∃ R2 n' q' X, mm f p2 r3 = some R2 ∧ X.length ≤ 5 * (L.length + 1) ∧ t524 m t i' p1 (s ++ Y) k o2 = t524 n' t (bget s (k + 1)) q' (s ++ X) k (o2 ++ R2.flatten) := by
    intro r3 Y m i' p1 p2 o2 h' hp2 hl hY hn'
    have e := bget_app (X := Y) hk
    obtain ⟨R, n', q', X, r1, r2, r3'⟩ := IH f (by omega) r3 m i' p1 k (s ++ Y) o2 p2 (by rw [e]; exact h') (by rw [e]; exact hr) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hp2 hl hn'
    exact ⟨R, n', q', Y ++ X, r1, by rw [List.length_append]; omega, by rw [r3', e, List.append_assoc]⟩
  have h2 := h.2.2.2.2
  have plain : t524 n t (t0 t i) (bget t i) s k (t6 16777216 t i (t0 t i) o) ≠ [] → ∃ R n' q' X, (mm f a L).map (a :: ·) = some R ∧ X.length ≤ 5 * (L.length + 1) ∧
      t524 n t (t0 t i) (bget t i) s k (t6 16777216 t i (t0 t i) o) = t524 n' t (bget s (k + 1)) q' (s ++ X) k (o ++ R.flatten) := by
    intro hne
    obtain ⟨R, n', q', X, r1, r2, r3⟩ := tail L [] n (t0 t i) (bget t i) a _ h2 (Hd.tok T h) (by omega) (by simp; omega) (by rw [List.append_nil]; exact hne)
    rw [List.append_nil] at r3
    exact ⟨a :: R, n', q', X, by rw [r1]; rfl, r2, by rw [r3, tok_cp T h]; simp⟩
  rw [t524] at hne ⊢; dsimp only at hne ⊢
  rw [ite_eq_left h.lt] at hne ⊢
  rw [mm]
  have cu : ((if (if t521 p' == 1 then 0 else t100 t i (t0 t i)) == 186488 then k1 else if (if t521 p' == 1 then 0 else t100 t i (t0 t i)) == 186990 then 1 else 0) == 1) = true ↔ ((OpSpec.fn a).isSome = true ∧ argPos p = false) := by
    have x1 := t521_sound hp
    by_cases x : (t521 p' == 1) = true
    · simp only [ite_eq_left x, x1.1 x]; simp
    · simp only [ite_eq_right x]; rw [isFn T h]; have := mt x1.2 x; simp at this; simp [this]
  by_cases c : ¬ ((OpSpec.fn a).isSome = true ∧ argPos p = false)
  · rw [ite_eq_right (mt cu.1 c)] at hne ⊢
    rw [ite_eq_right c]
    exact plain hne
  have c := Decidable.not_not.1 c
  rw [ite_eq_left (cu.2 c)] at hne ⊢
  rw [ite_eq_left c]
  have hu := t520_sound T M1 h2 hr
  generalize t520 t (bget s (k + 1)) (t0 t i) = u at hu hne ⊢
  cases ho : opnd M1 L with
  | none =>
    rw [ho] at hu; have hu : u = 0 := hu; subst hu
    exact plain hne
  | some w =>
  obtain ⟨E1, x, r1⟩ := w
  rw [ho] at hu
  obtain ⟨u0, hr1, H1⟩ := hu
  have he := t520_sound T M2 hr1 hr
  have u0' : ¬ (u == 0) = true := by simpa using u0
  rw [ite_eq_right u0'] at hne ⊢
  generalize t520 t (bget s (k + 1)) u = e at he hne ⊢
  simp only
  cases ho2 : opnd M2 r1 with
  | none =>
    rw [ho2] at he; have he : e = 0 := he; subst he
    exact plain hne
  | some w =>
  obtain ⟨E2, y, r2⟩ := w
  rw [ho2] at he
  obtain ⟨e0, hr2, H2⟩ := he
  have e0' : ¬ (e == 0) = true := by simpa using e0
  simp only
  rw [ite_eq_right e0'] at hne ⊢
  -- which of the two is in parentheses
  have b1 : bget t (t0 t i) = 6 ↔ E1 ≠ [] := by
    rcases H1 with ⟨h1, -, h3, -⟩ | ⟨h1, h3, -⟩
    · exact ⟨fun _ => h1, fun _ => h3⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h1 h⟩
  have b2 : bget t u = 6 ↔ E2 ≠ [] := by
    rcases H2 with ⟨h1, -, h3, -⟩ | ⟨h1, h3, -⟩
    · exact ⟨fun _ => h1, fun _ => h3⟩
    · exact ⟨fun h => absurd h h3, fun h => absurd h1 h⟩
  have l1 : E1.length + r1.length ≤ L.length := by
    rcases H1 with ⟨-, -, -, -, -, -, -, h⟩ | ⟨h, -, -, h', -⟩
    · omega
    · rw [h, h']; simp; try omega
  have l2 : E2.length + r2.length ≤ r1.length := by
    rcases H2 with ⟨-, -, -, -, -, -, -, h⟩ | ⟨h, -, -, h', -⟩
    · omega
    · rw [h, h']; simp; try omega
  by_cases both : E1 = [] ∧ E2 = []
  · have n1 : ¬ (bget t (t0 t i) == 6) = true := by rw [beq_iff_eq, b1]; exact not_not_intro both.1
    have n2 : ¬ (bget t u == 6) = true := by rw [beq_iff_eq, b2]; exact not_not_intro both.2
    rw [ite_eq_right n1, ite_eq_right n2] at hne ⊢
    rw [ite_eq_left both]
    exact plain hne
  rw [ite_eq_right both]
  have either : ((if bget t (t0 t i) == 6 then k1 else if bget t u == 6 then 1 else 0) == 1) = true := by
    by_cases x1 : E1 = []
    · have x2 : E2 ≠ [] := fun h => both ⟨x1, h⟩
      have y1 : ¬ (bget t (t0 t i) == 6) = true := by rw [beq_iff_eq, b1]; exact not_not_intro x1
      rw [ite_eq_right y1, ite_eq_left (bT (b2.2 x2))]; rfl
    · rw [ite_eq_left (bT (b1.2 x1))]; rfl
  rw [ite_eq_left either] at hne ⊢
  -- the call with the two words
  have call : ∀ o2, t522 t i u o2 = o2 ++ (a ++ x ++ y ++ [7]) := by
    intro o2
    unfold t522; dsimp only
    rw [tok_cp T h]
    have X1 : (if bget t (t0 t i) == 6 then t280 103 (o2 ++ a) else t6 16777216 t (t0 t i) u (o2 ++ a)) = o2 ++ a ++ x := by
      rcases H1 with ⟨-, h1, h3, -⟩ | ⟨-, h3, -, -, h4⟩
      · rw [ite_eq_left (bT h3), m1_eq, h1]
      · rw [ite_eq_right (by simpa using h3), cp T h4 (by have := hr1.le; omega)]; simp
    have X2 : ∀ q, (if bget t u == 6 then t280 104 q else t6 16777216 t u (t0 t u) q) = q ++ y := by
      intro q
      rcases H2 with ⟨-, h1, h3, -⟩ | ⟨-, h3, h5, h6, h4⟩
      · rw [ite_eq_left (bT h3), m2_eq, h1]
      · rw [ite_eq_right (by simpa using h3), ← h5, cp T h4 (by have := hr2.le; omega)]; simp
    rw [X1, X2]; simp [t26, bpush]
  have fin : ∀ (o2 Y : Buf) (m : Nat), Y.length + 5 * r2.length ≤ 5 * (L.length + 1) → t524 m t e 7 (s ++ Y) k (t522 t i u o2) ≠ [] →
      ∃ R2 n' q' X, mm f [7] r2 = some R2 ∧ X.length ≤ 5 * (L.length + 1) ∧ t524 m t e 7 (s ++ Y) k (t522 t i u o2) = t524 n' t (bget s (k + 1)) q' (s ++ X) k (o2 ++ (a ++ x ++ y ++ [7]) ++ R2.flatten) := by
    intro o2 Y m hY hn'
    rw [call] at hn' ⊢
    exact tail r2 Y m e 7 [7] _ hr2 (.inr ⟨rfl, fun _ _ => rfl⟩) (by omega) hY hn'
  -- the second operand, in parentheses
  have second : E2 ≠ [] → ∀ (o2 Y : Buf) (m : Nat), Y.length + 5 + 5 * E2.length + 5 * r2.length ≤ 5 * (L.length + 1) → t524 m t (u + 1) 9 (s ++ Y ++ [k, e - 1, i, u, e]) (bsize (s ++ Y)) (t523 104 o2) ≠ [] →
      ∃ R1 R2 n' q' X, mm f [9] E2 = some R1 ∧ mm f [7] r2 = some R2 ∧ X.length ≤ 5 * (L.length + 1) ∧
        t524 m t (u + 1) 9 (s ++ Y ++ [k, e - 1, i, u, e]) (bsize (s ++ Y)) (t523 104 o2) = t524 n' t (bget s (k + 1)) q' (s ++ X) k (o2 ++ (side M2 E2 R1).flatten ++ (a ++ x ++ y ++ [7]) ++ R2.flatten) := by
    intro hE o2 Y m hY hn'
    have H2' := H2.resolve_right fun h => hE h.1
    obtain ⟨-, -, -, k1, k2, k3, k4, -⟩ := H2'
    have t2' : t523 104 o2 = o2 ++ ([2] ++ M2 ++ [9]) := by unfold t523; rw [m2_eq]; simp [t26, bpush]
    rw [t2'] at hn' ⊢
    obtain ⟨R1, m1, X1, p1, p2, p3⟩ := inner m E2 (e - 1) (u + 1) i u e Y _ k1 (by have := k2.1; omega) (by omega) (by omega) hn'
    rw [p3] at hn' ⊢
    have nl : ¬ ((if e - 1 < u then bget t u else 0) == 6) = true := by
      rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; omega)]; decide
    unfold popped at hn' ⊢
    rw [ite_eq_right nl] at hn' ⊢
    obtain ⟨R2, n', q', X, q1, q2, q3⟩ := fin _ _ m1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hn'
    refine ⟨R1, R2, n', q', X, p1, q1, q2, ?_⟩
    rw [q3]; simp [side, hE, LET, t26, bpush]
  have F0 : E1 = [] → ¬ ((if bget t (t0 t i) == 6 then k1 else 0) == 1) = true := fun x => by
    rw [ite_eq_right (by rw [beq_iff_eq, b1]; exact not_not_intro x)]; decide
  have F1 : E1 ≠ [] → ((if bget t (t0 t i) == 6 then k1 else 0) == 1) = true := fun x => by
    rw [ite_eq_left (bT (b1.2 x))]; decide
  generalize (if bget t (t0 t i) == 6 then k1 else 0) = F at F0 F1 hne ⊢
  by_cases x1 : E1 = []
  · have x2 : E2 ≠ [] := fun h => both ⟨x1, h⟩
    have y1 : ¬ (bget t (t0 t i) == 6) = true := by rw [beq_iff_eq, b1]; exact not_not_intro x1
    have z0 := F0 x1
    rw [ite_eq_right z0, ite_eq_right z0, ite_eq_right z0] at hne ⊢
    rw [push5] at hne ⊢
    have sec := second x2 (t26 o 6) [] n (by simp; omega)
    rw [List.append_nil] at sec
    obtain ⟨R1, R2, n', q', X, p1, p2, p3, p4⟩ := sec hne
    subst x1
    refine ⟨_, n', q', X, by rw [show mm f [9] [] = some [] by cases f with | zero => omega | succ f => rfl, p1, p2]; rfl, p3, ?_⟩
    rw [p4]; simp [side, t26, bpush]
  · have y1 := b1.2 x1
    have z1 := F1 x1
    rw [ite_eq_left z1, ite_eq_left z1, ite_eq_left z1] at hne ⊢
    rw [push5] at hne ⊢
    have H1' := H1.resolve_right fun h => x1 h.1
    obtain ⟨-, -, -, k1, k2, k3, k4, k5⟩ := H1'
    have t2' : t523 103 (t26 o 6) = o ++ ([6] ++ [2] ++ M1 ++ [9]) := by unfold t523; rw [m1_eq]; simp [t26, bpush]
    rw [t2'] at hne ⊢
    have inn := inner n E1 (u - 1) (t0 t i + 1) i u e [] (o ++ ([6] ++ [2] ++ M1 ++ [9])) k1 (by have := k2.1; omega) (by omega) (by simp; omega)
    rw [List.append_nil] at inn
    obtain ⟨R1, m1, X1, p1, p2, p3⟩ := inn hne
    rw [p3] at hne ⊢
    have lu : u - 1 < u := by rw [UInt64.lt_iff_toNat_lt]; omega
    unfold popped at hne ⊢
    rw [ite_eq_left lu] at hne ⊢
    by_cases x2 : E2 = []
    · have y2 : ¬ (bget t u == 6) = true := by rw [beq_iff_eq, b2]; exact not_not_intro x2
      rw [ite_eq_right y2] at hne ⊢
      obtain ⟨R2, n', q', X, q1, q2, q3⟩ := fin _ _ m1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hne
      subst x2
      refine ⟨_, n', q', X, by rw [p1, show mm f [9] [] = some [] by cases f with | zero => omega | succ f => rfl, q1]; rfl, q2, ?_⟩
      rw [q3]; simp [side, x1, LET, t26, bpush]
    · rw [ite_eq_left (bT (b2.2 x2))] at hne ⊢
      obtain ⟨R2, R3, n', q', X, q1, q2, q3, q4⟩ := second x2 (t26 (o ++ ([6] ++ [2] ++ M1 ++ [9]) ++ R1.flatten) 13) _ m1 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hne
      refine ⟨_, n', q', X, by rw [p1, q1, q2]; rfl, q3, ?_⟩
      rw [q4]; simp [side, x1, LET, t26, bpush]

/-- **`t524` on the tokens `L` from `i` to `e`: if it gives anything, it is `mm`'s text** -/
theorem t524_sound (T : t.length < 16777216) {e i : UInt64} (he : e.toNat ≤ t.length) {L : List W} (n : Nat) (o : Buf) (h : TokIn t e i L) (hne : t524 n t i 0 [0, e, 0, 0, 0] 0 o ≠ []) :
    ∃ R, mm (L.length + 1) [] L = some R ∧ t524 n t i 0 [0, e, 0, 0, 0] 0 o = o ++ R.flatten := by
  have b : bget ([0, e, 0, 0, 0] : Buf) (0 + 1) = e := rfl
  obtain ⟨R, n', q', X, r1, -, r3⟩ := t524_run T (L.length + 1) L n i 0 0 [0, e, 0, 0, 0] o [] h he (show 1 < 5 by decide) (by have := len_lt T h he; simp; omega) (.inl ⟨rfl, rfl⟩) (by omega) hne
  rw [b] at r3
  refine ⟨R, r1, ?_⟩
  cases n' with
  | zero => rw [r3] at hne; exact absurd rfl hne
  | succ m =>
    rw [r3, t524]; dsimp only
    rw [show bget ([0, e, 0, 0, 0] ++ X) (0 + 1) = e from rfl, ite_eq_right (UInt64.lt_irrefl e), ite_eq_left (by rfl)]

/-! ### `mm` keeps whole tokens -/
theorem opnd_tks {n : W} (hn : TkW n) {L E R : List W} {x : W} (h : opnd n L = some (E, x, R)) (hL : Tks L) : Tks E ∧ TkW x ∧ Tks R := by
  rw [opnd.eq_def] at h
  split at h
  · rename_i r
    have hr := (tks_cons.1 hL).2
    have ua := upTo_app [[8], [15]] r 0
    generalize upTo [[8], [15]] r 0 = u at h ua
    obtain ⟨E', r1⟩ := u
    simp only at h ua
    rw [ua] at hr; obtain ⟨h1, h2⟩ := tks_app.1 hr
    split at h
    · split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨h1, hn, (tks_cons.1 h2).2⟩
    · cases h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨tks_nil, (tks_cons.1 hL).1, (tks_cons.1 hL).2⟩
    · cases h
  · cases h
theorem tk_m1 : TkW M1 := fun r => by simp [M1, splitTok, identTok]
theorem tk_m2 : TkW M2 := fun r => by simp [M2, splitTok, identTok]
theorem side_tks {n : W} (hn : TkW n) (E : List W) {o : List W} (h : Tks o) : Tks (side n E o) := by
  unfold side; split
  · exact tks_nil
  · simp only [tks_app, tks_cons]; exact ⟨⟨⟨tkW_one (by decide) (by decide), hn, tkW_one (by decide) (by decide), tks_nil⟩, h⟩, tkW_one (by decide) (by decide), tks_nil⟩
theorem mm_tks : ∀ (f : Nat) (p : W) (L R : List W), mm f p L = some R → Tks L → Tks R
  | 0, _, _, _, h, _ => by simp [mm] at h
  | f + 1, _, [], R, h, _ => by simp only [mm, Option.some.injEq] at h; subst h; exact tks_nil
  | f + 1, p, a :: L, R, h, hL => by
    obtain ⟨ha, hL'⟩ := tks_cons.1 hL
    have pl : ∀ p R, (mm f p L).map (a :: ·) = some R → Tks R := by
      intro p R h; simp only [Option.map_eq_some_iff] at h; obtain ⟨R', h1, rfl⟩ := h; exact tks_cons.2 ⟨ha, mm_tks f _ L R' h1 hL'⟩
    rw [mm] at h
    split at h
    · split at h
      · rename_i E1 x r1 h1
        obtain ⟨t1, t2, t3⟩ := opnd_tks tk_m1 h1 hL'
        split at h
        · rename_i E2 y r2 h2
          obtain ⟨t4, t5, t6⟩ := opnd_tks tk_m2 h2 t3
          split at h
          · exact pl _ _ h
          · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
            obtain ⟨o1, g1, o2, g2, o3, g3, rfl⟩ := h
            have s1 := side_tks tk_m1 E1 (mm_tks f _ _ _ g1 t1); have s2 := side_tks tk_m2 E2 (mm_tks f _ _ _ g2 t4)
            have s3 := mm_tks f _ _ _ g3 t6
            simp only [tks_app, tks_cons]
            exact ⟨⟨⟨⟨⟨tkW_one (by decide) (by decide), tks_nil⟩, s1⟩, s2⟩, ha, t2, t5, tkW_one (by decide) (by decide), tks_nil⟩, s3⟩
        · exact pl _ _ h
      · exact pl _ _ h
    · exact pl _ _ h
end SmlSpec
