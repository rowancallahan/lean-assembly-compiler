/- Nano/Lexer/LstTop: **the list stage meets its specification** (`t309_sound`). -/
import Nano.Lexer.LstSound
import Nano.Lexer.LstLen
namespace LstSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

theorem t279_eq (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < f →
    (t279 n t i = 1 → has f (t.drop i.toNat) = false) ∧ (t279 n t i = 2 → has f (t.drop i.toNat) = true)
  | 0, _, _, _, _ => ⟨fun c => absurd c (show ¬ (0 : UInt64) = 1 by decide), fun c => absurd c (show ¬ (0 : UInt64) = 2 by decide)⟩
  | _ + 1, 0, _, _, h => by omega
  | n + 1, f + 1, i, hi, hf => by
    simp only [t279]
    by_cases hl : i < bsize t
    · have l := (lt_bsize L).1 hl
      rw [ite_eq_left hl]
      by_cases h0 : t0 t i = 0
      · rw [ite_eq_left (bT h0)]; exact ⟨fun c => absurd c (by decide), fun c => absurd c (by decide)⟩
      rw [ite_eq_right (bN h0)]
      obtain ⟨a1, a2, a3⟩ := t0_sound t i L l h0
      unfold has
      rw [a3]
      dsimp only
      have IH := t279_eq L n f (t0 t i) a2 (by omega)
      by_cases k : bget t i = 86
      · rw [ite_eq_left (bT k)]
        obtain ⟨-, e⟩ := t0_one t i L l (by rw [k]; decide) (by rw [k]; decide)
        rw [e, k]; exact ⟨fun c => absurd c (by decide), fun _ => rfl⟩
      · rw [ite_eq_right (bN k)]
        have : (slice t i.toNat (t0 t i).toNat == [CONS]) = false := by
          rw [Bool.eq_false_iff]; intro c
          have c := eq_of_beq c
          have h := splitTok_head a3
          rw [c, drop_cons' l, ← BufL.bget_eq_getD] at h
          exact k (by simpa [CONS] using h.symm)
        rw [this, Bool.false_or]; exact IH
    · have l := (not_congr (lt_bsize L)).1 hl
      rw [ite_eq_right hl]
      refine ⟨fun _ => ?_, fun c => absurd c (by decide)⟩
      rw [List.drop_eq_nil_of_le (by omega)]; unfold has; rfl

theorem upto_pos {k x : UInt64} {f : Nat} {ts w r : W} (h : upto k f ts 0 = some (w, r)) (hx : ts.head? = some x) (n1 : x ≠ 1) (nk : x ≠ k) : 1 ≤ w.length := by
  match f, ts, h with
  | f + 1, y :: ys, h =>
    simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
    simp only [upto] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    have hd := splitTok_head e
    dsimp only at h
    rw [ite_eq_right] at h
    · obtain ⟨⟨w', r'⟩, h', h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
      have := splitTok_len e
      rw [List.length_append]; omega
    · rintro (c | ⟨c, -⟩) <;> (subst c; simp only [List.head?_cons, Option.some.injEq] at hd)
      · exact n1 hd.symm
      · exact nk hd.symm

theorem repW_none : RepW t (t26 (t26 (t26 (t26 (t26 (t26 bnew 0) 0) 0) 0) 0) 0) [] [] [] := ⟨rng_none, rng_none, rng_none⟩

theorem t307_sound (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (s : Buf) (ds : Defs) (o : Buf), i.toNat ≤ t.length → t.length - i.toNat < f → RepD t s ds → s.length ≤ i.toNat →
    t307 n t i s o ≠ [] → ∃ w, go f ds (t.drop i.toNat) = some w ∧ t307 n t i s o = o ++ w
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | _ + 1, 0, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, f + 1, i, s, ds, o, hi, hf, hs, hsl, h => by
    simp only [t307] at h ⊢
    unfold go
    by_cases hl : i < bsize t
    case neg =>
      have l := (not_congr (lt_bsize L)).1 hl
      rw [ite_eq_right hl, List.drop_eq_nil_of_le (by omega), ite_eq_left rfl]
      exact ⟨[], rfl, by simp⟩
    have l := (lt_bsize L).1 hl
    rw [ite_eq_left hl] at h ⊢
    have ne : t.drop i.toNat ≠ [] := by rw [drop_cons' l]; simp
    rw [ite_eq_right ne]
    have hw := repW_none (t := t)
    generalize t26 (t26 (t26 (t26 (t26 (t26 bnew 0) 0) 0) 0) 0) 0 = w0 at *
    by_cases k : bget t i = 1
    · have ei := add1 (p := i) (by omega)
      rw [ite_eq_left (bT k), ite_eq_left (bT k)] at h ⊢
      rw [ite_eq_left ((head_drop t i 1 (by decide)).2 k), tail_drop L l]
      rcases tk L (i + 1) with ⟨r0, -⟩ | ⟨r0, a1, a2, a3, -, -⟩
      · rw [r0] at h
        by_cases i0 : i = 0
        · subst i0; rw [k] at h; exact (h rfl).elim
        · rw [ite_eq_left (show ((0 : UInt64) == 0) = true from rfl), ite_eq_right (bN i0)] at h; exact (h rfl).elim
      rw [a3, Option.bind_some]
      dsimp only
      rw [ite_eq_right (bN r0)] at h ⊢
      generalize t147 t (i + 1) = r at *
      by_cases e0 : t140 16777216 t r 1 0 = 0
      · rw [e0] at h; exact (h rfl).elim
      obtain ⟨e1, e2, e3⟩ := up L 1 (by decide) (by decide) ((t.drop i.toNat).length + 1) (i := r) a2 (by simp; omega) e0
      rw [ite_eq_right (bN e0), ite_eq_left (bT k)] at h ⊢
      rw [e3, Option.bind_some]
      dsimp only
      generalize t140 16777216 t r 1 0 = e at *
      have O : t6 16777216 t i r o = o ++ ([1] ++ slice t (i + 1).toNat r.toNat) := by
        rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), slice_cons (i := i.toNat) (by omega) a2, ← BufL.bget_eq_getD, k, ei]; rfl
      rw [O] at h ⊢
      generalize hR : t305 t (i + 1) r e s (o ++ ([1] ++ slice t (i + 1).toNat r.toNat)) = R at *
      by_cases R0 : R.1 = 0
      · rw [R0] at h; exact (h rfl).elim
      rw [ite_eq_right (bN R0)] at h ⊢
      rw [List.length_drop (i := e.toNat)]
      rcases t305_sound (a := i + 1) L hs (by omega) (by omega) e1 e2 (by rw [hR]; exact R0) with ⟨b1, b2, b3⟩ | ⟨b1, b2, w, j, b3, b4, b5, b6⟩
      · rw [hR] at b1 b2
        have b2' := congrArg Prod.fst b2; have b2'' := congrArg Prod.snd b2
        dsimp only at b2' b2''
        rw [b1, b2', b2''] at h ⊢
        rw [b3, Option.bind_some]
        dsimp only
        rw [ite_eq_right (show ¬ ((1 : UInt64) == 2) = true by decide)] at h ⊢
        by_cases z : (bsize (t289 16777216 t s w0 e r bnew 0 (o ++ ([1] ++ slice t (i + 1).toNat r.toNat))) == 0) = true
        · rw [ite_eq_left z] at h; exact (h rfl).elim
        rw [ite_eq_right z] at h ⊢
        obtain ⟨w1, W1, W2⟩ := t289_sound L hs (by omega) hw e2 16777216 ((t.drop i.toNat).length + 1) r bnew 0 _ [] a2 (by simp; omega) repQ_nil (by simp [bnew]) (by simp) (bs0 z)
        rw [W2] at h ⊢
        obtain ⟨w2, W3, W4⟩ := t307_sound L n f e s ds _ e2 (by omega) hs (by omega) h
        rw [W1, Option.bind_some, W3]
        exact ⟨_, rfl, by rw [W4]; simp⟩
      · rw [hR] at b1 b4 b5 b6
        rw [b1] at h ⊢
        rw [b3, Option.bind_some]
        dsimp only
        rw [ite_eq_left (show ((2 : UInt64) == 2) = true from rfl)] at h ⊢
        rw [b4] at h ⊢
        obtain ⟨w2, W3, W4⟩ := t307_sound L n f e _ _ _ e2 (by omega) b5 (by omega) h
        rw [W3]
        exact ⟨_, rfl, by rw [W4]; simp⟩
    · rw [ite_eq_right (bN k), ite_eq_right (bN k)] at h ⊢
      rw [ite_eq_right (fun c => k ((head_drop t i 1 (by decide)).1 c))]
      have E : (if (i == 0) = true then if (i == 0) = true then t140 16777216 t i 1 0 else 0 else t140 16777216 t i 1 0) = t140 16777216 t i 1 0 := by
        split <;> rfl
      rw [E] at h ⊢
      by_cases e0 : t140 16777216 t i 1 0 = 0
      · rw [e0] at h; exact (h rfl).elim
      obtain ⟨e1, e2, e3⟩ := up L 1 (by decide) (by decide) ((t.drop i.toNat).length + 1) (i := i) hi (by simp) e0
      have e4 := upto_pos (x := bget t i) e3 (by rw [head_bget t i l]; rfl) k k
      rw [slice_len e1 e2] at e4
      rw [ite_eq_right (bN e0), ite_eq_right (bN k)] at h ⊢
      rw [e3, Option.bind_some]
      dsimp only
      generalize t140 16777216 t i 1 0 = e at *
      by_cases z : (bsize (t289 16777216 t s w0 e i bnew 0 o) == 0) = true
      · rw [ite_eq_left z] at h; exact (h rfl).elim
      rw [ite_eq_right z] at h ⊢
      obtain ⟨w1, W1, W2⟩ := t289_sound L hs (by omega) hw e2 16777216 ((t.drop i.toNat).length + 1) i bnew 0 _ [] hi (by simp) repQ_nil (by simp [bnew]) (by simp) (bs0 z)
      rw [W2] at h ⊢
      obtain ⟨w2, W3, W4⟩ := t307_sound L n f e s ds _ e2 (by omega) hs (by omega) h
      rw [List.length_drop (i := e.toNat), W1, Option.bind_some, W3]
      exact ⟨_, rfl, by rw [W4]; simp⟩

/-- **the list stage meets its specification** -/
theorem t309_sound (t : Buf) (L : t.length < 16777216) (h : t309 t ≠ []) : lst t = some (t309 t) ∧ (t309 t).length < 16777216 := by
  unfold t309 at h ⊢
  unfold lst
  dsimp only at h ⊢
  have H := t279_eq L 16777216 (t.length + 1) 0 (by simp) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero] at H
  by_cases k1 : t279 16777216 t 0 = 1
  · rw [ite_eq_left (bT k1)]; rw [ite_eq_left (H.1 k1)]; exact ⟨rfl, L⟩
  rw [ite_eq_right (bN k1)] at h ⊢
  by_cases k2 : t279 16777216 t 0 = 2
  case neg => rw [ite_eq_right (bN k2)] at h; exact (h rfl).elim
  rw [ite_eq_left (bT k2)] at h ⊢
  rw [H.2 k2, ite_eq_right (by decide)]
  by_cases b : bsize (t307 16777216 t 0 bnew bnew) < 16777216
  case neg => rw [ite_eq_right b] at h; exact (h rfl).elim
  rw [ite_eq_left b] at h ⊢
  by_cases c : t279 16777216 (t307 16777216 t 0 bnew bnew) 0 = 1
  case neg => rw [ite_eq_right (bN c)] at h; exact (h rfl).elim
  rw [ite_eq_left (bT c)] at h ⊢
  obtain ⟨w, w1, w2⟩ := t307_sound L 16777216 (t.length + 1) 0 bnew [] bnew (by simp) (by simp) (by simp [RepD, bnew]) (by simp [bnew]) h
  rw [show (bnew : Buf) ++ w = w from rfl] at w2
  rw [w2] at b c h ⊢
  rw [UInt64.toNat_zero, List.drop_zero] at w1
  have g := go_len (2 ^ 24) _ _ _ _ (Nat.le_of_lt L) w1
  have g1 : (t.length + 1) * (170 * 2 ^ 24 + 210) ≤ (2 ^ 24 + 1) * (170 * 2 ^ 24 + 210) := Nat.mul_le_mul_right _ (by omega)
  have g2 : w.length < 2 ^ 24 := by
    have := UInt64.lt_iff_toNat_lt.1 b
    rw [show bsize w = UInt64.ofNat w.length from rfl, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)] at this
    simpa using this
  have C := (t279_eq (t := w) g2 16777216 (w.length + 1) 0 (by simp) (by simp)).1 c
  simp only [UInt64.toNat_zero, List.drop_zero] at C
  rw [w1, Option.bind_some, ite_eq_left ⟨g2, C⟩]
  exact ⟨rfl, g2⟩

end LstSpec
