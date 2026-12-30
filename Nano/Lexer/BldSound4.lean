/- Nano/Lexer/BldSound4: the building stage against `BldSpec`, fourth part: modes 2 (a condition or a number) and 3 (arguments) of `t415`. -/
import Nano.Lexer.BldSound3
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
variable {t : Buf}

/-- **`t435`: a list is built before the next `;`** -/
theorem t435_eq (L : t.length < 16777216) {i : UInt64} (hi : i.toNat ≤ t.length) (h : t435 t i ≠ 1) :
    ((upto 13 ((t.drop i.toNat).length + 1) (t.drop i.toNat) 0).all fun (_, e) => has e.length ((t.drop i.toNat).length + 1) (t.drop i.toNat)) = false := by
  unfold t435 at h
  have T := t140_sound 13 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t i 0 L hi (by simp) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl] at T
  dsimp only at h
  generalize t140 16777216 t i 13 0 = c at *
  by_cases c0 : c = 0
  · rw [ite_eq_left (bT c0)] at h; exact absurd rfl h
  obtain ⟨T1, T2, T3⟩ := T c0
  rw [ite_eq_right (bN c0)] at h
  have H := t402_eq L (e := c) T2 16777216 ((t.drop i.toNat).length + 1) i (by omega) (by simp) hi
  rw [T3, Option.all_some]
  dsimp only
  rw [show (t.drop c.toNat).length = t.length - c.toNat from List.length_drop, ← H, bF h]

theorem not_ds {s : Buf} {cx : Cx} (S : RepS t s cx) {A : W} (h : A.head? ≠ some 14) : cx.ds.contains A = false := by
  rw [Bool.eq_false_iff]; intro c; exact h (S.hd A (by simpa using c))

theorem modeC (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} (S : RepS t s cx) {n : Nat} (G : Good t s cx n) (f : Nat) (m z q p i : UInt64) (o : Buf) (qw : W)
    (hm : m = 2 ∨ m = 3) (z5 : z ≠ 5) (z14 : z ≠ 14) (hq : q = 0 ∧ qw = [] ∨ q = 1 ∧ qw = [1]) (hi : i.toNat ≤ t.length) (hf : 2 * (t.length - i.toNat) + 1 < f) (h : (t415 (n + 1) t s m z q p i o).1 ≠ 0) :
    Res t cx f m z qw [] i o (t415 (n + 1) t s m z q p i o) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have i0 := i_ne h
  have mm : (if (m == 2) = true then 1 else if (m == 3) = true then 1 else 0 : Nat) = 1 := by rcases hm with rfl | rfl <;> rfl
  have m1 : ¬ ((if (m == 1) = true then m else if (m == 7) = true then 1 else 0) == 1) = true := by rcases hm with rfl | rfl <;> decide
  have M : m.toNat ≠ 4 ∧ m.toNat ≠ 8 ∧ m.toNat ≠ 5 ∧ ¬ (m.toNat = 1 ∨ m.toNat = 7) ∧ (m == 4) = false ∧ (m == 8) = false ∧ (m == 5) = false ∧ (m.toNat = 2 ∨ m.toNat = 3) := by rcases hm with rfl | rfl <;> decide
  obtain ⟨M4, M8, M5, M1, c4, c8, c5, M2⟩ := M
  -- the next part, in the same mode
  have next : ∀ (q' : UInt64) (qw' : W) (r : UInt64) (O : Buf), (q' = 0 ∧ qw' = [] ∨ q' = 1 ∧ qw' = [1]) → i.toNat < r.toNat → r.toNat ≤ t.length → (t415 n t s m z q' 0 r O).1 ≠ 0 → Res t cx f m z qw' [] r O (t415 n t s m z q' 0 r O) :=
    fun q' qw' r O h1 h2 h3 h4 => G f m z q' 0 r O qw' [] (.inr (.inr (.inr (.inr ⟨hm, h1, rfl⟩)))) z5 z14 h3 (by unfold rk; split <;> omega) h4
  have one : (1 : UInt64) = 0 ∧ ([1] : W) = [] ∨ (1 : UInt64) = 1 ∧ ([1] : W) = [1] := .inr ⟨rfl, rfl⟩
  simp only [t415] at h ⊢
  rw [ite_eq_right (bN i0), c4, ite_eq_right Bool.false_ne_true, c8, ite_eq_right Bool.false_ne_true, c5, ite_eq_right Bool.false_ne_true, ite_eq_right m1, mm, ite_eq_left (by decide)] at h ⊢
  unfold Res
  rw [tr.eq_5 _ _ _ _ _ _ _ M4 M8 M5, ite_eq_right M1, ite_eq_left M2]
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · rw [ite_eq_left (bT c0)] at h ⊢
    dsimp only at h ⊢
    by_cases hl : i < bsize t
    · rw [ite_eq_left hl] at h; exact absurd rfl h
    have hl' := (not_congr (lt_bsize L)).1 hl
    have e0 : t.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [ite_eq_right hl] at h ⊢
    rw [ite_eq_left e0]
    rcases hm with rfl | rfl
    · rw [ite_eq_right (show ¬ ((2 : UInt64) == 3) = true by decide)] at h ⊢
      by_cases z0 : z = 0
      · rw [ite_eq_left (bT z0), ite_eq_left (.inr z0)]; exact ⟨[], by rw [e0], by simp, hi, Nat.le_refl _, fun c => absurd rfl c, fun _ c => absurd z0 c⟩
      · rw [ite_eq_right (bN z0)] at h; exact absurd rfl h
    · rw [ite_eq_left (show ((3 : UInt64) == 3) = true by decide), ite_eq_left (.inl rfl)]; exact ⟨[], by rw [e0], by simp, hi, Nat.le_refl _, fun _ c => absurd rfl c, fun c => absurd c (by decide)⟩
  rw [ite_eq_right (bN c0)] at h ⊢
  rw [ite_eq_right (show ¬ t.drop i.toNat = [] by intro e; rw [e] at sp; simp [splitTok] at sp), sp, Option.bind_some]
  have cp : ∀ O, t6 16777216 t i (t147 t i) O = O ++ A := fun O => by rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), sA]
  dsimp only
  by_cases kz : (if (m == 2) = true then bget t i else z + 1) = z
  · rw [ite_eq_left (bT kz)] at h ⊢
    have e2 : m = 2 := by
      rcases hm with rfl | rfl
      · rfl
      · rw [ite_eq_right (by decide)] at kz; have := congrArg UInt64.toNat kz; simp [UInt64.toNat_add] at this; have := z.toNat_lt; omega
    subst e2
    rw [ite_eq_left (by decide)] at kz
    rw [ite_eq_left ⟨rfl, (a.one z z5 z14).2 kz⟩]
    exact ⟨[], rfl, by simp, hi, Nat.le_refl _, fun c => absurd rfl c, fun _ c => lt_of_hd c kz⟩
  rw [ite_eq_right (bN kz)] at h ⊢
  rw [ite_eq_right (show ¬ (m.toNat = 2 ∧ A = [z]) by
    rintro ⟨e1, e2⟩; rcases hm with rfl | rfl
    · exact kz (by rw [ite_eq_left (by decide)]; exact (a.one z z5 z14).1 e2)
    · exact absurd e1 (by decide))]
  simp only [a.one 30 (by decide) (by decide), a.one 6 (by decide) (by decide), a.one 7 (by decide) (by decide), a.one 86 (by decide) (by decide), a.one 87 (by decide) (by decide), a.one 31 (by decide) (by decide), show LET = 2 from rfl, a.one 2 (by decide) (by decide)]
  by_cases k6 : bget t i = 6
  · rw [ite_eq_left (bT k6)] at h ⊢; rw [ite_eq_left k6]
    have I := G f 2 7 0 0 (t147 t i) (t26 o 6) [] [] (.inr (.inr (.inr (.inr ⟨.inl rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) a2 (by simp [rk]; omega)
    generalize t415 n t s 2 7 0 0 (t147 t i) (t26 o 6) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases k7 : bget t r = 7
    case neg => rw [ite_eq_right (bN k7)] at h; exact (fst0 h).elim
    obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k7
    rw [ite_eq_left (bT k7)] at h ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 2) rfl
    dsimp only at I1 I2 I3 I4
    rw [I1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => c r1), r4]
    obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next 1 [1] (r + 1) (t26 o1 7) one (by omega) (by omega) h
    rw [J1]
    exact ⟨_, rfl, by rw [J2, I2]; simp [bpush], J3, by omega, fun x y => by omega, J6⟩
  rw [ite_eq_right (bN k6)] at h ⊢; rw [ite_eq_right k6]
  by_cases k30 : bget t i = 30
  · rw [ite_eq_left (bT k30)] at h ⊢; rw [ite_eq_left k30]
    by_cases k31 : bget t (t147 t i) = 31
    · obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k31
      rw [ite_eq_left (bT k31)] at h ⊢; rw [ite_eq_left r1, r4]
      obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next 1 [1] (t147 t i + 1) _ one (by omega) (by omega) h
      rw [J1]
      exact ⟨_, rfl, by rw [J2]; simp [bpush], J3, by omega, fun x y => by omega, J6⟩
    · rw [ite_eq_right (bN k31)] at h ⊢; rw [ite_eq_right (fun c => k31 ((head_drop t _ 31 (by decide)).1 c))]
      have I := G f 1 z 4 0 i o [30, 31] [] (.inr (.inr (.inl ⟨.inl rfl, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩))) z5 z14 hi (by simp [rk]; omega)
      generalize t415 n t s 1 z 4 0 i o = q1 at *
      obtain ⟨r, o1⟩ := q1
      dsimp only at h I ⊢
      obtain ⟨w, I1, I2, I3, I4, I5, -⟩ := use (I (i_ne h)) (k := 1) rfl
      have I5 := I5 (by decide) (by decide)
      dsimp only at I1 I2 I3 I4 I5
      rw [I1, Option.bind_some]
      dsimp only
      obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next 1 [1] r o1 one I5 I3 h
      rw [J1]
      exact ⟨_, rfl, by rw [J2, I2]; simp, J3, by omega, fun x y => by omega, J6⟩
  rw [ite_eq_right (bN k30)] at h ⊢; rw [ite_eq_right k30]
  have tA := at_tk a
  -- whether it is a building def
  have D : ((if (bget t i == 14) = true then t414 16777216 s 3 t i (t147 t i) else 0) == 1) = cx.ds.contains A := by
    by_cases k14 : bget t i = 14
    · rw [ite_eq_left (bT k14)]; exact in_ds L S a1 a2 tA sA
    · rw [ite_eq_right (bN k14), not_ds S (by rw [a.hd]; simpa using k14)]; rfl
  generalize (if (bget t i == 14) = true then t414 16777216 s 3 t i (t147 t i) else 0) = b at D h ⊢
  rcases hm with rfl | rfl
  case inr =>
    rw [ite_eq_left (show ((3 : UInt64) == 3) = true by decide)] at h ⊢
    rw [ite_eq_left (show (3 : UInt64).toNat = 3 from rfl)]
    have AT := t410_eq L a1 a2 a sA
    by_cases at1 : t410 t i (t147 t i) = 1
    case neg =>
      rw [ite_eq_right (bN at1)] at h ⊢; rw [ite_eq_right (by rw [← AT]; exact bN at1)]
      exact ⟨[], rfl, by simp, hi, Nat.le_refl _, fun _ c => absurd rfl c, fun c => absurd c (by decide)⟩
    rw [ite_eq_left (bT at1)] at h ⊢; rw [ite_eq_left (by rw [← AT]; exact bT at1)]
    by_cases b1 : b = 1
    · rw [ite_eq_left (bT b1)] at h; exact (fst0 h).elim
    rw [ite_eq_right (bN b1)] at h ⊢; rw [ite_eq_right (by rw [← D]; exact bN b1)]
    obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next 1 [1] (t147 t i) _ one a1 a2 h
    rw [show (3 : UInt64).toNat = 3 from rfl] at J1
    rw [J1]
    exact ⟨_, rfl, by rw [J2, cp]; simp, J3, by omega, fun x y => by omega, J6⟩
  rw [ite_eq_right (show ¬ ((2 : UInt64) == 3) = true by decide)] at h ⊢
  rw [ite_eq_right (show ¬ (2 : UInt64).toNat = 3 by decide)]
  by_cases bad : (if (bget t i == 7) = true then k1 else if (bget t i == 86) = true then 1 else if (bget t i == 87) = true then 1 else if (bget t i == 31) = true then 1 else if (bget t i == 2) = true then t435 t (t147 t i) else 0) = 1
  · rw [ite_eq_left (bT bad)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN bad)] at h ⊢
  have n7 : bget t i ≠ 7 := fun c => bad (by rw [c]; rfl)
  have n86 : bget t i ≠ 86 := fun c => bad (by rw [c]; rfl)
  have n87 : bget t i ≠ 87 := fun c => bad (by rw [c]; rfl)
  have n31 : bget t i ≠ 31 := fun c => bad (by rw [c]; rfl)
  rw [ite_eq_right (by rintro (c | c | c | c) <;> contradiction)]
  rw [ite_eq_right (by
    rintro ⟨c1, c2⟩
    have : t435 t (t147 t i) ≠ 1 := fun e => bad (by rw [c1]; exact e)
    exact absurd (c2.symm.trans (t435_eq L a2 this)) (by decide))]
  by_cases b1 : b = 1
  · rw [ite_eq_left (bT b1)] at h ⊢; rw [ite_eq_left (by rw [← D]; exact bT b1)]
    by_cases sf : (if (q == 0) = true then t413 16777216 s (bget s 0) t i (t147 t i) else 1) = 1
    · rw [ite_eq_left (bT sf)] at h; exact (fst0 h).elim
    rw [ite_eq_right (bN sf)] at h ⊢
    have q0 : q = 0 := by apply Classical.byContradiction; intro c; exact sf (by rw [ite_eq_right (bN c)])
    have qw0 : qw = [] := by rcases hq with e | e; exact e.2; rw [q0] at e; exact absurd e.1 (by decide)
    rw [ite_eq_left (bT q0)] at sf
    rw [ite_eq_right (by rintro (c | c); exact c qw0; exact sf (beq_iff_eq.1 ((is_self L S a1 a2 tA sA).trans (beq_iff_eq.2 c))))]
    have I := G f 3 0 0 0 (t147 t i) (t6 16777216 t i (t147 t i) (t26 o 6)) [] [] (.inr (.inr (.inr (.inr ⟨.inr rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) a2 (by simp [rk]; omega)
    generalize t415 n t s 3 0 0 0 (t147 t i) (t6 16777216 t i (t147 t i) (t26 o 6)) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I (i_ne h)) (k := 3) rfl
    dsimp only at I1 I2 I3 I4
    rw [I1, Option.bind_some]
    dsimp only
    obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next 1 [1] r _ one (by omega) I3 h
    rw [show (2 : UInt64).toNat = 2 from rfl] at J1
    rw [J1]
    exact ⟨_, rfl, by rw [J2, I2, cp]; simp [bpush], J3, by omega, fun x y => by omega, J6⟩
  rw [ite_eq_right (bN b1)] at h ⊢; rw [ite_eq_right (by rw [← D]; exact bN b1)]
  have C87 : ((if ((if (q == 0) = true then bget t i else 0) == 14) = true then bget t (t147 t i) else 0) == 87) = true ↔ (qw = [] ∧ A.head? = some 14 ∧ (t.drop (t147 t i).toNat).head? = some 87) := by
    rw [a.hd, head_drop t _ 87 (by decide)]
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show (if ((0 : UInt64) == 0) = true then bget t i else 0) = bget t i from rfl]
      by_cases k14 : bget t i = 14
      · rw [ite_eq_left (bT k14)]; simp [k14]
      · rw [ite_eq_right (bN k14)]; simp [k14]
    · rw [show (if ((1 : UInt64) == 0) = true then bget t i else 0) = 0 from rfl, ite_eq_right (by decide)]; simp
  by_cases C0 : ((if ((if (q == 0) = true then bget t i else 0) == 14) = true then bget t (t147 t i) else 0) == 87) = true
  · rw [ite_eq_left C0] at h ⊢; rw [ite_eq_left (C87.1 C0)]
    have k87 := (head_drop t _ 87 (by decide)).1 (C87.1 C0).2.2
    obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k87
    have ip : 0 < i.toNat := Nat.pos_of_ne_zero (fun c => i0 (UInt64.toNat_inj.1 c))
    have LQ := lq_pack L ip (Nat.le_of_lt a1) a2
    rw [sA] at LQ
    have I := G f 1 z (i * 4294967296 + t147 t i) 0 (t147 t i + 1) (t26 o 6) A [] (.inr (.inr (.inl ⟨.inl rfl, LQ, rfl⟩))) z5 z14 (by omega) (by simp [rk]; omega)
    generalize t415 n t s 1 z (i * 4294967296 + t147 t i) 0 (t147 t i + 1) (t26 o 6) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I (i_ne h)) (k := 1) rfl
    dsimp only at I1 I2 I3 I4
    rw [r4, I1, Option.bind_some]
    dsimp only
    obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next 1 [1] r _ one (by omega) I3 h
    rw [show (2 : UInt64).toNat = 2 from rfl] at J1
    rw [J1]
    exact ⟨_, rfl, by rw [J2, I2]; simp [bpush], J3, by omega, fun x y => by omega, J6⟩
  rw [ite_eq_right C0] at h ⊢; rw [ite_eq_right (fun c => C0 (C87.2 c))]
  have FW := t412_eq L a1 a2 a sA
  obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next (if (t412 t i (t147 t i) == 1) = true then 1 else 0) (if fnW A = true then [1] else []) (t147 t i) _ (by rw [← FW]; split <;> simp) a1 a2 h
  rw [show (2 : UInt64).toNat = 2 from rfl] at J1
  rw [J1]
  exact ⟨_, rfl, by rw [J2, cp]; simp, J3, by omega, fun x y => by omega, J6⟩

end BldSpec
