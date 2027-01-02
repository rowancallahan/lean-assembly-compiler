/- Nano/Lexer/SmlSound9: the code of the small forms (Nano/Lexer/Sml5.lean) against `SmlSpec`, part 9: the whole stage (`t545_sound`). -/
import Nano.Lexer.SmlSound10
import Nano.Lexer.SmlQuick
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-- the tokens that the stage writes are whole -/
theorem own_tks : Own TkW where
  ks := fun k hk => by rcases (by simpa using hk) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact tkW_one (by decide) (by decide)
  nm := fun a ha r => by rcases (by simpa using ha) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [U, M1, M2, FA, FB, OP, PT, PY, PZ, splitTok, identTok]
  tn := tk_tn

/-! ### the stage -/
theorem t539_ok {d : Buf} (hd : d.length < 2 ^ 63) (h : ¬ (t539 d == 0) = true) : d.length < 16777216 := by
  unfold t539 at h
  by_cases y : bsize d < 16777216
  · have := UInt64.lt_iff_toNat_lt.1 y; rw [szN hd] at this; exact this
  · rw [ite_eq_right y] at h; exact absurd rfl h

theorem t541_ok {D : List W} (hD : Tks D) (hd : sz D < 2 ^ 60) {o : Buf} (ho : o.length < 2 ^ 60) (hne : t541 D.flatten o ≠ []) :
    ∃ M B, mm (D.length + 1) [] D = some M ∧ body (M.length + 1) M = some B ∧ t541 D.flatten o = o ++ B.flatten ∧ sz B ≤ 2 ^ 30 := by
  unfold t541 at hne ⊢
  by_cases c : (t539 D.flatten == 0) = true
  · rw [ite_eq_left c] at hne; exact absurd rfl hne
  rw [ite_eq_right c] at hne ⊢
  have T := t539_ok (by unfold sz at hd; omega) c
  have z := szN (w := D.flatten) (by omega)
  have e5 : ∀ e, bpush (bpush (bpush (bpush (bpush bnew 0) e) 0) 0) 0 = [0, e, 0, 0, 0] := fun e => rfl
  have e3 : ∀ e, bpush (bpush (bpush bnew 0) e) 0 = [0, e, 0] := fun e => rfl
  rw [e5] at hne ⊢
  by_cases m0 : t524 16777216 D.flatten 0 0 [0, bsize D.flatten, 0, 0, 0] 0 bnew = []
  · rw [m0] at hne; exact absurd rfl hne
  obtain ⟨M, m1, m2⟩ := t524_sound T (by omega) 16777216 bnew (tokIn_all hD T z) m0
  have hM := mm_tks _ _ _ _ m1 hD
  have m2 : t524 16777216 D.flatten 0 0 [0, bsize D.flatten, 0, 0, 0] 0 bnew = M.flatten := m2
  have ms := mm_sz _ _ _ _ m1
  rw [m2] at hne ⊢
  unfold t540 at hne ⊢
  by_cases c2 : (t539 M.flatten == 0) = true
  · rw [ite_eq_left c2] at hne; exact absurd rfl hne
  rw [ite_eq_right c2] at hne ⊢
  have T2 := t539_ok (d := M.flatten) (by unfold sz at ms hd; omega) c2
  have z2 := szN (w := M.flatten) (by omega)
  rw [e3] at hne ⊢
  obtain ⟨B, b1, b2⟩ := t519_sound T2 (by omega) 16777216 o (tokIn_all hM T2 z2) hne
  have bs := body_sz _ _ _ b1
  exact ⟨M, B, m1, b1, b2, by unfold sz at bs ⊢; omega⟩

theorem t542_ok (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n f : Nat) (L : List W) (i : UInt64) (o : Buf), TokIn t e i L → Tks L → L.length < f → o.length + 2 ^ 31 * L.length < 2 ^ 60 →
    t542 n t e i o ≠ [] → ∃ R, go f L = some R ∧ t542 n t e i o = o ++ R.flatten ∧ sz R ≤ 2 ^ 31 * L.length
  | 0, _, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, 0, _, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, [], i, o, hi, _, _, _, _ => by
    have hi : i = e := hi
    subst hi; rw [t542, ite_eq_right (UInt64.lt_irrefl i)]; exact ⟨[], rfl, by simp, by simp [sz]⟩
  | n + 1, f + 1, a :: L, i, o, hi, ht, hf, ho, hne => by
    obtain ⟨ta, tl⟩ := tks_cons.1 ht
    have h1 := hi.2.2.2.2
    simp only [List.length_cons] at hf ho ⊢
    obtain ⟨d1, d2⟩ := t531_sound T 16777216 L (t0 t i) h1 (len_lt T h1 he)
    have Ls : sz L < 2 ^ 24 := by have := h1.pos he; unfold sz; omega
    rw [t542, ite_eq_left hi.lt] at hne ⊢; dsimp only at hne ⊢
    rw [go, span_eq]
    have ud := (List.takeWhile_append_dropWhile (p := notDecl) (l := L))
    generalize L.takeWhile notDecl = D at d1 ud ⊢
    generalize L.dropWhile notDecl = R at d2 ud ⊢
    generalize t531 16777216 t e (t0 t i) = u at d1 d2 hne ⊢
    have ul : D.length + R.length = L.length := by rw [← ud, List.length_append]
    have us : sz D + sz R = sz L := by rw [← ud, sz_app]
    have tD : Tks D := fun x hx => tl x (by rw [← ud]; exact List.mem_append_left _ hx)
    have tR : Tks R := fun x hx => tl x (by rw [← ud]; exact List.mem_append_right _ hx)
    have hu : u.toNat ≤ t.length := by have := d2.le; omega
    have la : a.length < 16777216 := by rw [hi.2.2.2.1, slice_len (by have := hi.2.1; omega) hi.2.2.1]; have := hi.2.2.1; omega
    rw [tok_cp T hi] at hne ⊢
    dsimp only
    have O : ¬ (bsize (t541 (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) (o ++ a)) == 0) = true ∧
        t541 (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) (o ++ a) ≠ [] := by
      have x : ¬ (bsize (t541 (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) (o ++ a)) == 0) = true := fun x => by rw [ite_eq_left x] at hne; exact absurd rfl hne
      exact ⟨x, fun y => x (by rw [y]; rfl)⟩
    obtain ⟨O1, O2⟩ := O
    rw [ite_eq_right O1] at hne ⊢
    have X : (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) = (if a = [1] then defn D else D).flatten ∨ (if (bget t i == 1) = true then t512 t u (t0 t i) bnew else t6 16777216 t (t0 t i) u bnew) = [] := by
      have o1 := hi.one T 1 (by decide) (by decide)
      by_cases c : bget t i = 1
      · rw [ite_eq_left (bT c), ite_eq_left (o1.2 c)]
        by_cases y : t512 t u (t0 t i) bnew = []
        · exact .inr y
        · exact .inl (t512_sound T hu bnew d1 y)
      · rw [ite_eq_right (by simpa using c), ite_eq_right (mt o1.1 c)]; exact .inl (cp T d1 hu bnew)
    rcases X with X | X
    case inr => rw [X] at O2; exact absurd rfl O2
    rw [X] at hne O2 ⊢
    have Y : Tks (if a = [1] then defn D else D) ∧ sz (if a = [1] then defn D else D) < 2 ^ 60 := by
      split
      · exact ⟨defn_all own_tks tD, by have := defn_sz (L := D) (by omega); omega⟩
      · exact ⟨tD, by omega⟩
    generalize (if a = [1] then defn D else D) = D' at hne O2 Y ⊢
    obtain ⟨M, B, m1, m2, m3, m4⟩ := t541_ok Y.1 Y.2 (by rw [List.length_append]; omega) O2
    rw [m3] at hne ⊢
    obtain ⟨R', r1, r2, r3⟩ := t542_ok T he n f R u _ d2 tR (by omega) (by simp only [List.length_append]; unfold sz at m4; omega) hne
    refine ⟨a :: B ++ R', by rw [m1, Option.bind_some, m2, Option.bind_some, r1]; rfl, by rw [r2]; simp, ?_⟩
    rw [List.cons_append, sz_cons, sz_app]; omega

theorem ampK_sz : ∀ (L R : List W) (k : Bool), ampK k L = some R → sz R ≤ sz L := by
  intro L
  induction L with
  | nil => intro R k h; simp only [ampK, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | cons a L ih =>
    intro R k h
    simp only [ampK] at h
    split at h
    · split at h
      · have := ih _ _ h; rw [sz_cons]; omega
      · cases h
    · obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h; have := ih _ _ h1; rw [sz_cons, sz_cons]; omega
/-- **the small forms: if `t545` gives anything, it is `sml` of the text** -/
theorem t545_sound (T : t.length < 16777216) {L : List W} (hL : Tks L) (ht : L.flatten = t) (hne : t545 t ≠ []) : sml t = some (t545 t) ∧ (t545 t).length < 16777216 := by
  unfold t545 at hne ⊢
  by_cases quick : (t558 16777216 t (bsize t) 0 0 0 0 0 0 == 1) = true
  · rw [ite_eq_left quick]; exact ⟨t558_sound T hL ht quick, T⟩
  rw [ite_eq_right quick] at hne ⊢
  subst ht
  have z := szN (w := L.flatten) (by omega)
  have hi := tokIn_all hL T (e := bsize L.flatten) z
  have hn := len_lt T hi (by omega)
  have ln : L.length ≤ L.flatten.length := by have := hi.le; omega
  dsimp only at hne ⊢
  by_cases c : (t539 (t544 (t500 16777216 L.flatten (bsize L.flatten) 0 0 bnew)) == 0) = true
  · rw [ite_eq_left c] at hne; exact absurd rfl hne
  rw [ite_eq_right c] at hne ⊢
  by_cases a0 : t500 16777216 L.flatten (bsize L.flatten) 0 0 bnew = []
  · rw [a0] at hne; exact absurd rfl hne
  obtain ⟨A, a1, a2⟩ := t500_sound T 16777216 L 0 0 bnew hi a0
  have a1 : ampK false L = some A := a1
  have tA := ampK_tks _ _ _ a1 hL
  have sA := ampK_sz _ _ _ a1
  have a2 : t500 16777216 L.flatten (bsize L.flatten) 0 0 bnew = A.flatten := a2
  rw [a2] at hne c ⊢
  have TA : A.flatten.length < 16777216 := by unfold sz at sA; omega
  unfold sml
  rw [toks_flat L _ hL (by omega), Option.bind_some, ← ampK_eq, a1, Option.bind_some]
  unfold t544 at hne c ⊢
  by_cases c1 : (t539 A.flatten == 0) = true
  · rw [ite_eq_left c1] at hne; exact absurd rfl hne
  rw [ite_eq_right c1] at hne c ⊢; dsimp only at hne c ⊢
  have n1 : t543 [] = [] := by decide
  have n2 : t553 [] = [] := by decide
  by_cases b0 : (t537 A.flatten).1 = []
  · rw [b0, n1, n2] at hne; exact absurd (ite_self _) hne
  obtain ⟨b1, b2, b3, b4⟩ := t537_sound tA TA b0
  rw [b1] at hne c b3 ⊢
  rw [b4] at hne c ⊢
  -- def by def
  have run : ∀ D : List W, Tks D → D.flatten.length < 2 ^ 60 → t543 D.flatten ≠ [] → ∃ R, go (D.length + 1) D = some R ∧ t543 D.flatten = R.flatten ∧ R.flatten.length < 2 ^ 60 := by
    intro D b2 b3 hne
    unfold t543 at hne ⊢
    by_cases c2 : (t539 D.flatten == 0) = true
    · rw [ite_eq_left c2] at hne; exact absurd rfl hne
    rw [ite_eq_right c2] at hne ⊢
    have TD := t539_ok (by omega) c2
    have zD := szN (w := D.flatten) (by omega)
    have iD := tokIn_all b2 TD zD
    have nD := len_lt TD iD (by omega)
    obtain ⟨R, r1, r2, r3⟩ := t542_ok TD (by omega) 16777216 (D.length + 1) D 0 bnew iD b2 (by omega) (by show 0 + _ < _; omega) hne
    exact ⟨R, r1, r2, by unfold sz at r3; omega⟩
  by_cases x : nomT A = true
  · have ex : tupled A = tups (A.length + 1) [] A := by unfold tupled; rw [ite_eq_left x]
    rw [ite_eq_left x] at hne c ⊢; rw [ite_eq_left x]
    have h3 : t543 (tupled A).flatten ≠ [] := by intro y; rw [y, n2] at hne; exact hne rfl
    obtain ⟨R, r1, r2, r3⟩ := run _ b2 b3 h3
    rw [r2] at hne c ⊢
    rw [← ex, r1, Option.bind_some]
    have tR := go_all own_tks _ _ _ r1 b2
    unfold t553 at hne c ⊢
    by_cases c2 : (t539 R.flatten == 0) = true
    · rw [ite_eq_left c2] at hne; exact absurd rfl hne
    rw [ite_eq_right c2] at hne c ⊢
    have TR := t539_ok (by omega) c2
    have zR := szN (w := R.flatten) (by omega)
    have iR := tokIn_all tR TR zR
    obtain ⟨Q, q1, q2⟩ := t552_sound TR (by omega) iR hne
    have q3 := prs_sz _ _ _ _ q1 tR
    rw [q2] at c ⊢
    exact ⟨by rw [q1]; rfl, t539_ok (by unfold sz at q3; simp only [pot] at q3; omega) c⟩
  · have ex : tupled A = A := by unfold tupled; rw [ite_eq_right x]
    rw [ite_eq_right x] at hne c ⊢; rw [ite_eq_right x]
    obtain ⟨R, r1, r2, r3⟩ := run _ b2 b3 hne
    rw [r2] at c ⊢
    exact ⟨by rw [← ex, r1]; rfl, t539_ok (by omega) c⟩
end SmlSpec
