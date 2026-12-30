/- Nano/Lexer/BldSound5: the building stage against `BldSpec`, fifth part: modes 0 (a result) and 6 (a sequence) of `t415`; all modes together. -/
import Nano.Lexer.BldSound4
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
variable {t : Buf}

theorem t402_bit : ∀ (n : Nat) (t : Buf) (i e : UInt64), t402 n t i e = 0 ∨ t402 n t i e = 1
  | 0, _, _, _ => .inl rfl
  | n + 1, t, i, e => by
    simp only [t402]
    repeat' split
    all_goals first | exact .inl rfl | exact .inr rfl | exact t402_bit n _ _ _

theorem slice_app {i j k : Nat} (h1 : i ≤ j) (h2 : j ≤ k) : slice t i k = slice t i j ++ slice t j k := by
  unfold slice; rw [show k - i = (j - i) + (k - j) by omega, List.take_add, List.drop_drop, show i + (j - i) = j by omega]
theorem slice_one {i : UInt64} {c : UInt64} (c0 : c ≠ 0) (h : bget t i = c) : slice t i.toNat (i.toNat + 1) = [c] := by
  have h1 := (head_drop t i c c0).2 h
  unfold slice; rw [show i.toNat + 1 - i.toNat = 1 by omega]
  cases hd : t.drop i.toNat with
  | nil => rw [hd] at h1; cases h1
  | cons x l => rw [hd] at h1; injection h1 with h1; subst h1; rfl

/-- a list `let`: the value, then the rest -/
theorem letGo (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} {n : Nat} (G : Good t s cx n) (f : Nat) (z i pq : UInt64) (o : Buf) (pn : W) (z5 : z ≠ 5) (z14 : z ≠ 14)
    (MM : Md t 6 3 pq BldSpec.P ([LET] ++ pn ++ [9])) (hf : 2 * (t.length - i.toNat) + 1 < f + 1) (w' : UInt64) (Z : W) (g1 : i.toNat + 1 < w'.toNat) (g2 : w'.toNat ≤ t.length) (h : 
        (if (bget t (t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).1 == 13) = true then t415 n t s 0 z 2 0 ((t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).1 + 1) (t26 (t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).2 13)
          else (0, (t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).2)).1 ≠ 0) :
        ∃ w1 w2 R, ∃ r2 : W, tr cx f 6 13 BldSpec.P ([LET] ++ pn ++ [9]) (t.drop w'.toNat) = some (w1, r2) ∧ r2.head? = some 13 ∧ tr cx f 0 z BldSpec.O [] r2.tail = some (w2, t.drop R.toNat) ∧
          (if (bget t (t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).1 == 13) = true then t415 n t s 0 z 2 0 ((t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).1 + 1) (t26 (t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).2 13)
          else (0, (t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13)).2)) = (R, o ++ ([LET] ++ BldSpec.P ++ [9] ++ Z ++ [13] ++ w1 ++ [13] ++ w2)) ∧ R.toNat ≤ t.length ∧ i.toNat < R.toNat := by
  have I := G f 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13) BldSpec.P ([LET] ++ pn ++ [9]) MM (by decide) (by decide) g2 (by simp [rk]; omega)
  generalize t415 n t s 6 13 3 pq w' (t26 (o ++ ([LET] ++ BldSpec.P ++ [9]) ++ Z) 13) = q1 at *
  obtain ⟨r, o1⟩ := q1
  dsimp only at h I ⊢
  by_cases k13 : bget t r = 13
  case neg => rw [ite_eq_right (bN k13)] at h; exact (fst0 h).elim
  obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k13
  rw [ite_eq_left (bT k13)] at h ⊢
  obtain ⟨w1, I1, I2, I3, I4, -⟩ := use (I r0) (k := 6) rfl
  dsimp only at I1 I2 I3 I4
  obtain ⟨w2, K1, K2, K3, K4, -⟩ := use (G f 0 z 2 0 (r + 1) (t26 o1 13) BldSpec.O [] (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) z5 z14 (by omega) (by simp [rk]; omega) h) (k := 0) rfl
  refine ⟨w1, w2, (t415 n t s 0 z 2 0 (r + 1) (t26 o1 13)).1, _, I1, r1, by rw [r4]; exact K1, ?_, K3, by omega⟩
  rw [Prod.ext_iff]; exact ⟨rfl, by rw [K2, I2]; simp [bpush]⟩

theorem modeLet (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} (S : RepS t s cx) {n : Nat} (G : Good t s cx n) (f : Nat) (m z i : UInt64) (o : Buf)
    (hm : m = 0) (k2 : bget t i = 2) (z5 : z ≠ 5) (z14 : z ≠ 14) (hi : i.toNat ≤ t.length) (hf : 2 * (t.length - i.toNat) + 1 < f) (h : (t415 (n + 1) t s m z 2 0 i o).1 ≠ 0) :
    Res t cx f m z O [] i o (t415 (n + 1) t s m z 2 0 i o) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have i0 := i_ne h
  have m2 : m ≠ 2 := by subst hm; decide
  have mm : ¬ ((if (m == 2) = true then 1 else if (m == 3) = true then 1 else 0 : Nat) == 1) = true := by subst hm; decide
  have m1 : ¬ ((if (m == 1) = true then m else if (m == 7) = true then 1 else 0) == 1) = true := by subst hm; decide
  have M : m.toNat ≠ 4 ∧ m.toNat ≠ 8 ∧ m.toNat ≠ 5 ∧ ¬ (m.toNat = 1 ∨ m.toNat = 7) ∧ (m == 4) = false ∧ (m == 8) = false ∧ (m == 5) = false ∧ ¬ (m.toNat = 2 ∨ m.toNat = 3) := by subst hm; decide
  obtain ⟨M4, M8, M5, M1, c4, c8, c5, M2⟩ := M
  have m00 : m.toNat = 0 ↔ m = 0 := by rw [← UInt64.toNat_inj]; rfl
  -- a result
  have res : ∀ (z' r : UInt64) (O : Buf), z' ≠ 5 → z' ≠ 14 → i.toNat < r.toNat → r.toNat ≤ t.length → (t415 n t s 0 z' 2 0 r O).1 ≠ 0 → Res t cx f 0 z' BldSpec.O [] r O (t415 n t s 0 z' 2 0 r O) :=
    fun z' r O h1 h2 h3 h4 h5 => G f 0 z' 2 0 r O BldSpec.O [] (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) h1 h2 h4 (by simp [rk]; omega) h5
  simp only [t415] at h ⊢
  rw [ite_eq_right (bN i0), c4, ite_eq_right Bool.false_ne_true, c8, ite_eq_right Bool.false_ne_true, c5, ite_eq_right Bool.false_ne_true, ite_eq_right m1, ite_eq_right mm] at h ⊢
  unfold Res
  rw [tr.eq_5 _ _ _ _ _ _ _ M4 M8 M5, ite_eq_right M1, ite_eq_right M2]
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · rw [ite_eq_left (bT c0)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN c0)] at h ⊢
  rw [sp, Option.bind_some]
  have cp : ∀ O, t6 16777216 t i (t147 t i) O = O ++ A := fun O => by rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), sA]
  dsimp only
  simp only [m00, a.one 30 (by decide) (by decide), a.one 6 (by decide) (by decide), a.one 32 (by decide) (by decide), show LET = 2 from rfl, a.one 2 (by decide) (by decide)]
  have HM := t2_eq t _ _ L a1 a2
  rw [sA] at HM
  have HN := t405_eq L z5 z14 16777216 ((t.drop i.toNat).length + 1) i 0 0 0 0 0 (by omega) (by simp) hi (by simp) (by simp) (.inl rfl) (by decide)
  rw [show ((0 : UInt64) == 1) = false from rfl, show (0 : UInt64).toNat = 0 from rfl] at HN
  generalize hH : (if (m == 0) = true then (if (bget t i == 2) = true then 1 else if (bget t i == 32) = true then 2 else if (t2 t i (t147 t i) == 1) = true then 3 else if (t405 16777216 t i z 0 0 0 0 0 == 1) = true then 4 else 0) else 0 : Nat) = H at h ⊢
  subst hm
  have hH : H = 1 := by rw [← hH, ite_eq_left (by decide), ite_eq_left (bT k2)]
  subst hH
  have A2 : A = [2] := (a.one 2 (by decide) (by decide)).2 k2
  have hj1 : (t147 t i).toNat = i.toNat + 1 := by
    have hl := lt_of_hd (by decide) k2
    have j1 : t147 t i = i + 1 := by unfold t147 t0; rw [ite_eq_left ((lt_bsize L).2 hl), k2]; rfl
    rw [j1]; exact add1 (by omega)
  rw [ite_eq_left ⟨rfl, k2⟩]
  rw [ite_eq_right (show ¬ ((1 : Nat) == 0) = true by decide), ite_eq_left (show ((1 : Nat) == 1) = true by decide)] at h ⊢
  have T := t140_sound 9 (by decide) (by decide) 16777216 ((t.drop (t147 t i).toNat).length + 1) t (t147 t i) 0 L a2 (by simp) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl] at T
  generalize t140 16777216 t (t147 t i) 9 0 = c at *
  by_cases k9 : bget t c = 9
  case neg => rw [ite_eq_right (bN k9), ite_eq_left (show ((0 : UInt64) == 0) = true by decide)] at h; exact (fst0 h).elim
  obtain ⟨c0', c1', c2', c3', c4'⟩ := at_c L h0 (by decide) (by decide) k9
  obtain ⟨T1, T2, T3⟩ := T c0'
  rw [ite_eq_left (bT k9)] at h ⊢
  have H := t402_eq L (e := c) T2 16777216 ((t.drop (t147 t i).toNat).length + 1) (t147 t i) (by omega) (by simp) a2
  by_cases hs : t402 16777216 t (t147 t i) c = 1
  · rw [ite_eq_left (bT hs), ite_eq_left (show ((0 : UInt64) == 0) = true by decide)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN hs)] at h ⊢
  rw [bF hs] at H
  rw [T3, Option.bind_some]
  dsimp only
  rw [show (t.drop c.toNat).length = t.length - c.toNat from List.length_drop, ← H, ite_eq_right (by rintro (x | x); exact x c1'; exact absurd x (by decide)), c4']
  have wi : i.toNat < (c + 1).toNat := by omega
  have wl : (c + 1).toNat ≤ t.length := by omega
  have w0 : c + 1 ≠ 0 := by intro x; rw [x] at wi; simp at wi
  have sW : slice t i.toNat (c + 1).toNat = [LET] ++ slice t (t147 t i).toNat c.toNat ++ [9] := by
    rw [c3', slice_app (t := t) (i := i.toNat) (j := (t147 t i).toNat) (k := c.toNat + 1) (by omega) (by omega), slice_app (t := t) (i := (t147 t i).toNat) (j := c.toNat) (k := c.toNat + 1) (by omega) (by omega), sA, A2, slice_one (by decide) k9]; simp [LET]
  have LP := lq_pack (u := t147 t i) (v := c) L (by omega) T1 T2
  have PQ : 1 < (t147 t i * 4294967296 + c).toNat := by rw [(pack (u := t147 t i) (v := c) (by omega) (by omega)).2.2]; omega
  generalize t147 t i * 4294967296 + c = pq at *
  generalize slice t (t147 t i).toNat c.toNat = pn at *
  generalize c + 1 = w at *
  have U := t140_sound 13 (by decide) (by decide) 16777216 ((t.drop w.toNat).length + 1) t w 0 L wl (by simp) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl] at U
  generalize t140 16777216 t w 13 0 = e at *
  by_cases e0 : e = 0
  · rw [ite_eq_left (bT e0), ite_eq_left (show ((0 : UInt64) == 0) = true by decide)] at h; exact (fst0 h).elim
  obtain ⟨U1, U2, U3⟩ := U e0
  rw [ite_eq_right (bN e0)] at h ⊢
  rw [U3, Option.bind_some]
  dsimp only
  have N := t405_eq L (z := 13) (by decide) (by decide) 16777216 ((t.drop w.toNat).length + 1) w 0 0 1 0 0 (by omega) (by simp) wl (by simp) (by simp) (.inl rfl) (by decide)
  rw [show ((0 : UInt64) == 1) = false from rfl, show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl] at N
  by_cases n1 : t405 16777216 t w 13 0 0 1 0 0 = 1
  · rw [ite_eq_left (bT n1), ite_eq_left (show ((0 : UInt64) == 0) = true by decide)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN n1)] at h ⊢
  rw [ite_eq_right (by rw [← N]; exact bN n1)]
  rcases tok_at L w with ⟨b0, -⟩ | ⟨b0, -, b1, b2, Y, y, spY, sY⟩
  · rw [ite_eq_left (bT b0)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN b0)] at h ⊢
  rw [spY, Option.bind_some]
  dsimp only
  have tY := at_tk y
  have X := is_inp L S b1 b2 tY sY
  have CP : ((if (t150 t w (t147 t w) (bget s 1) (bget s 2) == 1) = true then (if (bget t (t147 t w) == 13) = true then 1 else 0) else 0 : Nat) == 1) = true ↔ (Y = cx.inp ∧ (t.drop (t147 t w).toNat).head? = some 13) := by
    rw [head_drop t _ 13 (by decide), ← X]
    by_cases x : t150 t w (t147 t w) (bget s 1) (bget s 2) = 1 <;> by_cases z : bget t (t147 t w) = 13 <;> simp [x, z]
  generalize (if (t150 t w (t147 t w) (bget s 1) (bget s 2) == 1) = true then (if (bget t (t147 t w) == 13) = true then 1 else 0) else 0 : Nat) = yy at CP h ⊢
  have HL := t402_eq L (e := e) U2 16777216 ((t.drop w.toNat).length + 1) w (by omega) (by simp) wl
  rw [show (t.drop e.toNat).length = t.length - e.toNat from List.length_drop, ← HL]
  have TY := t403_eq L (e := e) U2 16777216 ((t.drop w.toNat).length + 1) w (by omega) (by simp) wl
  rw [← TY]
  by_cases u0 : (if (yy == 1) = true then 1 else t402 16777216 t w e) = 0
  · rw [ite_eq_left (bT u0)] at h ⊢
    have y1 : ¬ (yy == 1) = true := by intro x; rw [ite_eq_left x] at u0; exact absurd u0 (by decide)
    rw [ite_eq_right y1] at u0
    rw [u0, ite_eq_right (by rintro (x | x); exact absurd x (by decide); exact y1 (CP.2 x))]
    have I := G f 2 13 0 0 w (t6 16777216 t i w o) [] [] (.inr (.inr (.inr (.inr ⟨.inl rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) wl (by simp [rk]; omega)
    rw [t6_eq _ t _ _ _ L wl (by omega) (by omega), sW] at I h ⊢
    generalize t415 n t s 2 13 0 0 w (o ++ ([LET] ++ pn ++ [9])) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases r0 : r = 0
    · rw [ite_eq_left (bT r0)] at h; exact (fst0 h).elim
    rw [ite_eq_right (bN r0)] at h ⊢
    obtain ⟨w1, I1, I2, I3, I4, -, I6⟩ := use (I r0) (k := 2) rfl
    have I6 := I6 rfl (by decide)
    dsimp only at I1 I2 I3 I4 I6
    have r3 := add1 (p := r) (by omega)
    rw [I1, Option.bind_some]
    dsimp only
    rw [tail_drop L I6]
    obtain ⟨w2, K1, K2, K3, K4, -⟩ := use (res z (r + 1) (t26 o1 13) z5 z14 (by omega) (by omega) h) (k := 0) rfl
    rw [K1]
    exact ⟨_, rfl, by rw [K2, I2]; simp [bpush, LET], K3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right (bN u0)] at h ⊢
  rw [ite_eq_left (show ((t402 16777216 t w e == 1) = true ∨ (Y = cx.inp ∧ (t.drop (t147 t w).toNat).head? = some 13)) by
    by_cases y1 : (yy == 1) = true
    · exact .inr (CP.1 y1)
    · rw [ite_eq_right y1] at u0; exact .inl (bT ((t402_bit _ _ _ _).resolve_left u0)))]
  by_cases ty : (if (yy == 1) = true then 1 else t403 16777216 t w e) = 1
  case neg => rw [ite_eq_right (bN ty)] at h; exact (fst0 h).elim
  rw [ite_eq_left (bT ty)] at h ⊢
  rw [ite_eq_right (show ¬ (¬ (Y = cx.inp ∧ (t.drop (t147 t w).toNat).head? = some 13) ∧ (t403 16777216 t w e == 1) = false) by
    rintro ⟨x1, x2⟩
    rw [ite_eq_right (fun x => x1 (CP.1 x))] at ty; rw [ty] at x2; exact absurd x2 (by decide))]
  have cpY : ∀ O, t6 16777216 t w (t147 t w) O = O ++ Y := fun O => by rw [t6_eq _ t _ _ _ L b2 (by omega) (by omega), sY]
  -- `y ++ ..`: the list `y` itself goes on
  have OW : ((if ((if (t150 t w (t147 t w) (bget s 1) (bget s 2) == 1) = true then 0 else bget t w) == 14) = true then (if (bget t (t147 t w) == 87) = true then 1 else 0) else 0 : Nat) == 1) = true ↔
      (Y.head? = some 14 ∧ Y ≠ cx.inp ∧ (t.drop (t147 t w).toNat).head? = some 87) := by
    rw [head_drop t _ 87 (by decide), ne_eq, ← X, y.hd]
    by_cases x : t150 t w (t147 t w) (bget s 1) (bget s 2) = 1 <;> by_cases z : bget t (t147 t w) = 87 <;> by_cases v : bget t w = 14 <;> simp [x, z, v]
  generalize (if ((if (t150 t w (t147 t w) (bget s 1) (bget s 2) == 1) = true then 0 else bget t w) == 14) = true then (if (bget t (t147 t w) == 87) = true then 1 else 0) else 0 : Nat) = b at OW h ⊢
  have LP3 : Lq t 3 BldSpec.P := .inr (.inl ⟨rfl, rfl⟩)
  have MM : Md t 6 3 pq BldSpec.P ([LET] ++ pn ++ [9]) := .inr (.inl ⟨rfl, LP3, .inr (.inr ⟨PQ, pn, LP, rfl⟩)⟩)
  rw [t409_eq L LP3] at h ⊢
  by_cases b1' : (b == 1) = true
  · have O3 := OW.1 b1'
    have k87 := (head_drop t _ 87 (by decide)).1 O3.2.2
    obtain ⟨-, -, l2, l3, l4⟩ := at_c L h0 (by decide) (by decide) k87
    simp only [ite_eq_left b1', ite_eq_left O3, cpY] at h ⊢
    obtain ⟨w1, w2, R, r2, g1, g2, g3, g4, g5, g6⟩   := letGo L h0 G f z i pq o pn z5 z14 MM hf (t147 t w + 1) Y (by omega) (by omega) h
    replace g1 : tr cx f 6 13 BldSpec.P ([2] ++ pn ++ [9]) _ = _ := g1
    rw [g4, l4, g1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => c g2), g3]
    exact ⟨_, rfl, rfl, g5, Nat.le_of_lt g6, fun _ _ => g6, fun c => absurd c m2⟩
  · simp only [ite_eq_right b1', ite_eq_right (fun x => b1' (OW.2 x)), t280_nm] at h ⊢
    obtain ⟨w1, w2, R, r2, g1, g2, g3, g4, g5, g6⟩ := letGo L h0 G f z i pq o pn z5 z14 MM hf w (nm 101) (by omega) wl h
    replace g1 : tr cx f 6 13 BldSpec.P ([2] ++ pn ++ [9]) _ = _ := g1
    rw [g4, g1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => c g2), g3]
    exact ⟨_, rfl, rfl, g5, Nat.le_of_lt g6, fun _ _ => g6, fun c => absurd c m2⟩

theorem modeR (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} (S : RepS t s cx) {n : Nat} (G : Good t s cx n) (f : Nat) (m z q p i : UInt64) (o : Buf) (qw pw : W)
    (hm : m = 0 ∨ m = 6) (z5 : z ≠ 5) (z14 : z ≠ 14) (hq : Lq t q qw) (hp : Lp t q p pw) (hM : Md t m q p qw pw) (hi : i.toNat ≤ t.length) (hf : 2 * (t.length - i.toNat) + 1 < f) (hL : ¬ (m = 0 ∧ bget t i = 2)) (h : (t415 (n + 1) t s m z q p i o).1 ≠ 0) :
    Res t cx f m z qw pw i o (t415 (n + 1) t s m z q p i o) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have i0 := i_ne h
  have m2 : m ≠ 2 := by rcases hm with rfl | rfl <;> decide
  have mm : ¬ ((if (m == 2) = true then 1 else if (m == 3) = true then 1 else 0 : Nat) == 1) = true := by rcases hm with rfl | rfl <;> decide
  have m1 : ¬ ((if (m == 1) = true then m else if (m == 7) = true then 1 else 0) == 1) = true := by rcases hm with rfl | rfl <;> decide
  have M : m.toNat ≠ 4 ∧ m.toNat ≠ 8 ∧ m.toNat ≠ 5 ∧ ¬ (m.toNat = 1 ∨ m.toNat = 7) ∧ (m == 4) = false ∧ (m == 8) = false ∧ (m == 5) = false ∧ ¬ (m.toNat = 2 ∨ m.toNat = 3) := by rcases hm with rfl | rfl <;> decide
  obtain ⟨M4, M8, M5, M1, c4, c8, c5, M2⟩ := M
  have m00 : m.toNat = 0 ↔ m = 0 := by rw [← UInt64.toNat_inj]; rfl
  have k1' : rk m = 1 := by rcases hm with rfl | rfl <;> decide
  -- the rest of a sequence
  have next : ∀ (r : UInt64) (O : Buf), i.toNat < r.toNat → r.toNat ≤ t.length → (t415 n t s m z q p r O).1 ≠ 0 → Res t cx f m z qw pw r O (t415 n t s m z q p r O) :=
    fun r O h2 h3 h4 => G f m z q p r O qw pw hM z5 z14 h3 (by rw [k1']; omega) h4
  -- a result
  have res : ∀ (z' r : UInt64) (O : Buf), z' ≠ 5 → z' ≠ 14 → i.toNat < r.toNat → r.toNat ≤ t.length → (t415 n t s 0 z' 2 0 r O).1 ≠ 0 → Res t cx f 0 z' BldSpec.O [] r O (t415 n t s 0 z' 2 0 r O) :=
    fun z' r O h1 h2 h3 h4 h5 => G f 0 z' 2 0 r O BldSpec.O [] (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) h1 h2 h4 (by simp [rk]; omega) h5
  simp only [t415] at h ⊢
  rw [ite_eq_right (bN i0), c4, ite_eq_right Bool.false_ne_true, c8, ite_eq_right Bool.false_ne_true, c5, ite_eq_right Bool.false_ne_true, ite_eq_right m1, ite_eq_right mm] at h ⊢
  unfold Res
  rw [tr.eq_5 _ _ _ _ _ _ _ M4 M8 M5, ite_eq_right M1, ite_eq_right M2]
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · rw [ite_eq_left (bT c0)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN c0)] at h ⊢
  rw [sp, Option.bind_some]
  have cp : ∀ O, t6 16777216 t i (t147 t i) O = O ++ A := fun O => by rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), sA]
  dsimp only
  simp only [m00, a.one 30 (by decide) (by decide), a.one 6 (by decide) (by decide), a.one 32 (by decide) (by decide), show LET = 2 from rfl, a.one 2 (by decide) (by decide)]
  have HM := t2_eq t _ _ L a1 a2
  rw [sA] at HM
  have HN := t405_eq L z5 z14 16777216 ((t.drop i.toNat).length + 1) i 0 0 0 0 0 (by omega) (by simp) hi (by simp) (by simp) (.inl rfl) (by decide)
  rw [show ((0 : UInt64) == 1) = false from rfl, show (0 : UInt64).toNat = 0 from rfl] at HN
  generalize hH : (if (m == 0) = true then (if (bget t i == 2) = true then 1 else if (bget t i == 32) = true then 2 else if (t2 t i (t147 t i) == 1) = true then 3 else if (t405 16777216 t i z 0 0 0 0 0 == 1) = true then 4 else 0) else 0 : Nat) = H at h ⊢
  have c1 : ¬ (m = 0 ∧ bget t i = 2) := hL
  rw [ite_eq_right c1]
  by_cases c2 : m = 0 ∧ bget t i = 32
  · obtain ⟨rfl, k32⟩ := c2
    have hH : H = 2 := by rw [← hH, ite_eq_left (by decide), k32]; rfl
    subst hH
    rw [ite_eq_left ⟨rfl, k32⟩]
    rw [ite_eq_right (show ¬ ((2 : Nat) == 0) = true by decide), ite_eq_right (show ¬ ((2 : Nat) == 1) = true by decide), ite_eq_left (show ((2 : Nat) == 2) = true by decide)] at h ⊢
    have I := G f 2 33 0 0 (t147 t i) (t26 o 32) [] [] (.inr (.inr (.inr (.inr ⟨.inl rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) a2 (by simp [rk]; omega)
    generalize t415 n t s 2 33 0 0 (t147 t i) (t26 o 32) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases r0 : r = 0
    · rw [ite_eq_left (bT r0)] at h; exact (fst0 h).elim
    rw [ite_eq_right (bN r0)] at h ⊢
    obtain ⟨w, I1, I2, I3, I4, -, I6⟩ := use (I r0) (k := 2) rfl
    have I6 := I6 rfl (by decide)
    dsimp only at I1 I2 I3 I4 I6
    have r3 := add1 (p := r) (by omega)
    rw [I1, Option.bind_some]
    dsimp only
    rw [tail_drop L I6]
    have J := res 34 (r + 1) (t26 o1 33) (by decide) (by decide) (by omega) (by omega)
    generalize t415 n t s 0 34 2 0 (r + 1) (t26 o1 33) = q2 at *
    obtain ⟨e, o2⟩ := q2
    dsimp only at h J ⊢
    by_cases k34 : bget t e = 34
    case neg => rw [ite_eq_right (bN k34)] at h; exact (fst0 h).elim
    obtain ⟨e0, e1, e2, e3, e4⟩ := at_c L h0 (by decide) (by decide) k34
    rw [ite_eq_left (bT k34)] at h ⊢
    obtain ⟨w1, J1, J2, J3, J4, -⟩ := use (J e0) (k := 0) rfl
    dsimp only at J1 J2 J3 J4
    rw [J1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => c e1), e4]
    obtain ⟨w2, K1, K2, K3, K4, -⟩ := use (res z (e + 1) (t26 o2 34) z5 z14 (by omega) (by omega) h) (k := 0) rfl
    rw [K1]
    exact ⟨_, rfl, by rw [K2, J2, I2]; simp [bpush], K3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right c2]
  have HM' : (t2 t i (t147 t i) = 1) ↔ A = MATCH := by rw [HM]; by_cases e : A = MATCH <;> simp [e]
  by_cases c3 : m = 0 ∧ t2 t i (t147 t i) = 1
  · obtain ⟨rfl, kM⟩ := c3
    have hH : H = 3 := by rw [← hH, ite_eq_left (by decide), ite_eq_right (bN (fun c => c1 ⟨rfl, c⟩)), ite_eq_right (bN (fun c => c2 ⟨rfl, c⟩)), ite_eq_left (bT kM)]
    subst hH
    have AM := HM'.1 kM
    rw [ite_eq_left ⟨rfl, AM⟩]
    rw [ite_eq_right (show ¬ ((3 : Nat) == 0) = true by decide), ite_eq_right (show ¬ ((3 : Nat) == 1) = true by decide), ite_eq_right (show ¬ ((3 : Nat) == 2) = true by decide), ite_eq_left (show ((3 : Nat) == 3) = true by decide), cp] at h ⊢
    have I := G f 2 18 0 0 (t147 t i) (o ++ A) [] [] (.inr (.inr (.inr (.inr ⟨.inl rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) a2 (by simp [rk]; omega)
    generalize t415 n t s 2 18 0 0 (t147 t i) (o ++ A) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I (i_ne h)) (k := 2) rfl
    dsimp only at I1 I2 I3 I4
    rw [I1, Option.bind_some]
    dsimp only
    obtain ⟨w', J1, J2, J3, J4, J5, -⟩ := use (G f 4 z 0 0 r o1 [] [] (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))) z5 z14 I3 (by simp [rk]; omega) h) (k := 4) rfl
    rw [J1]
    exact ⟨_, rfl, by rw [J2, I2, AM]; simp, J3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right (fun c => c3 ⟨c.1, HM'.2 c.2⟩)]
  by_cases c4 : m = 0 ∧ t405 16777216 t i z 0 0 0 0 0 = 1
  · obtain ⟨rfl, kN⟩ := c4
    have hH : H = 4 := by rw [← hH, ite_eq_left (by decide), ite_eq_right (bN (fun c => c1 ⟨rfl, c⟩)), ite_eq_right (bN (fun c => c2 ⟨rfl, c⟩)), ite_eq_right (bN (fun c => c3 ⟨rfl, c⟩)), ite_eq_left (bT kN)]
    subst hH
    rw [ite_eq_right (show ¬ ((4 : Nat) == 0) = true by decide), ite_eq_right (show ¬ ((4 : Nat) == 1) = true by decide), ite_eq_right (show ¬ ((4 : Nat) == 2) = true by decide), ite_eq_right (show ¬ ((4 : Nat) == 3) = true by decide)] at h
    exact (fst0 h).elim
  rw [ite_eq_right (show ¬ (m = 0 ∧ nsh z ((t.drop i.toNat).length + 1) (t.drop i.toNat) false false 0 0 0 = true) by
    rintro ⟨e1, e2⟩; exact c4 ⟨e1, beq_iff_eq.1 (HN.trans e2)⟩)]
  have hH : H = 0 := by
    rw [← hH]
    by_cases m0 : m = 0
    · rw [ite_eq_left (bT m0), ite_eq_right (bN (fun c => c1 ⟨m0, c⟩)), ite_eq_right (bN (fun c => c2 ⟨m0, c⟩)), ite_eq_right (bN (fun c => c3 ⟨m0, c⟩)), ite_eq_right (bN (fun c => c4 ⟨m0, c⟩))]
    · rw [ite_eq_right (bN m0)]
  subst hH
  rw [ite_eq_left (show ((0 : Nat) == 0) = true by decide)] at h ⊢
  have HE := t406_eq L i
  by_cases e1 : t406 t i = 1
  · rw [ite_eq_left (bT e1)] at h ⊢; rw [ite_eq_left (by rw [← HE]; exact bT e1)]
    have I := G f 8 z q 0 i o qw [] (.inr (.inr (.inl ⟨.inr (.inr (.inl rfl)), hq, rfl⟩))) z5 z14 hi (by simp [rk]; omega)
    generalize t415 n t s 8 z q 0 i o = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases k86 : bget t r = 86
    case neg => rw [ite_eq_right (bN k86)] at h; exact (fst0 h).elim
    obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k86
    rw [ite_eq_left (bT k86)] at h ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 8) rfl
    dsimp only at I1 I2 I3 I4
    rw [I1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => c r1), r4]
    obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next (r + 1) o1 (by omega) (by omega) h
    rw [J1]
    exact ⟨_, rfl, by rw [J2, I2]; simp, J3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right (bN e1)] at h ⊢; rw [ite_eq_right (by rw [← HE]; exact bN e1)]
  have CL : ((if (bget t i == 30) = true then (if (bget t (t147 t i) == 31) = true then 0 else 1) else 0 : Nat) == 1) = true ↔ (bget t i = 30 ∧ (t.drop (t147 t i).toNat).head? ≠ some 31) := by
    rw [ne_eq, head_drop t _ 31 (by decide)]
    by_cases x : bget t i = 30 <;> by_cases y : bget t (t147 t i) = 31 <;> simp [x, y]
  by_cases C1 : bget t i = 30 ∧ (t.drop (t147 t i).toNat).head? ≠ some 31
  · rw [ite_eq_left (CL.2 C1)] at h ⊢; rw [ite_eq_left C1]
    have I := G f 5 z q 0 (t147 t i) o qw [] (.inr (.inr (.inl ⟨.inr (.inr (.inr rfl)), hq, rfl⟩))) z5 z14 a2 (by simp [rk]; omega)
    generalize t415 n t s 5 z q 0 (t147 t i) o = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases r0 : r = 0
    · rw [ite_eq_left (bT r0)] at h; exact (fst0 h).elim
    rw [ite_eq_right (bN r0)] at h ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 5) rfl
    dsimp only at I1 I2 I3 I4
    rw [I1, Option.bind_some]
    dsimp only
    by_cases k87 : bget t r = 87
    · obtain ⟨-, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k87
      rw [ite_eq_left (bT k87)] at h ⊢; rw [ite_eq_left r1, r4]
      obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next (r + 1) o1 (by omega) (by omega) h
      rw [J1]
      exact ⟨_, rfl, by rw [J2, I2]; simp, J3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
    · rw [ite_eq_right (bN k87)] at h ⊢; rw [ite_eq_right (fun x => k87 ((head_drop t r 87 (by decide)).1 x))]
      exact ⟨_, rfl, by dsimp only; rw [t411_eq L hp, t408_eq L hq, I2]; simp, I3, by dsimp only; omega, fun _ _ => by dsimp only; omega, fun c => absurd c m2⟩
  rw [ite_eq_right (fun c => C1 (CL.1 c))] at h ⊢; rw [ite_eq_right C1]
  -- a parenthesis with a list in it
  have TE : (t400 t (t147 t i) == 116) = T.isPrefixOf (t.drop (t147 t i).toNat) := t400_eq L (by decide)
  have CB : ((if (bget t i == 6) = true then (if (t400 t (t147 t i) == 116) = true then 0 else 1) else 0 : Nat) == 1) = true ↔ (bget t i = 6 ∧ T.isPrefixOf (t.drop (t147 t i).toNat) = false) := by
    rw [← TE]
    by_cases x : bget t i = 6 <;> by_cases y : t400 t (t147 t i) = 116 <;> simp [x, y]
  generalize (if (bget t i == 6) = true then (if (t400 t (t147 t i) == 116) = true then 0 else 1) else 0 : Nat) = b at CB h ⊢
  have PL := t416_eq L z5 z14 16777216 ((t.drop i.toNat).length + 1) i 0 (by omega) (by simp) hi (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl] at PL
  by_cases p1 : t416 16777216 t i z 0 = 1
  · rw [ite_eq_left (bT p1)] at h ⊢; rw [ite_eq_left (by rw [← PL]; exact bT p1)]
    by_cases b1 : (b == 1) = true
    · simp only [ite_eq_left b1] at h ⊢; rw [ite_eq_left (CB.1 b1)]
      have I := G f 6 7 q 1 (t147 t i) o qw ([LET] ++ qw ++ [9]) (.inr (.inl ⟨rfl, hq, .inr (.inl ⟨rfl, qw, hq, rfl⟩)⟩)) (by decide) (by decide) a2 (by simp [rk]; omega)
      generalize t415 n t s 6 7 q 1 (t147 t i) o = q1 at *
      obtain ⟨r, o1⟩ := q1
      dsimp only at h I ⊢
      by_cases k7 : bget t r = 7
      case neg => rw [ite_eq_right (bN k7), h0, ite_eq_right (by decide)] at h; exact (fst0 h).elim
      obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k7
      rw [ite_eq_left (bT k7)] at h ⊢
      by_cases k87 : bget t (r + 1) = 87
      case neg => rw [ite_eq_right (bN k87)] at h; exact (fst0 h).elim
      obtain ⟨e0, e1, e2, e3, e4⟩ := at_c L h0 (by decide) (by decide) k87
      rw [ite_eq_left (bT k87)] at h ⊢
      obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 6) rfl
      dsimp only at I1 I2 I3 I4
      rw [show ([2] : W) = [LET] from rfl, I1, Option.bind_some]
      dsimp only
      rw [r4, ite_eq_right (by rintro (c | c); exact c r1; exact c e1), e4]
      obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next (r + 1 + 1) (t26 o1 13) (by omega) (by omega) h
      rw [J1]
      exact ⟨_, rfl, by rw [J2, I2]; simp [bpush], J3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
    · simp only [ite_eq_right b1] at h ⊢; rw [ite_eq_right (fun c => b1 (CB.2 c))]
      have I := G f 1 z q 0 i (t409 t q o) qw [] (.inr (.inr (.inl ⟨.inl rfl, hq, rfl⟩))) z5 z14 hi (by simp [rk]; omega)
      generalize t415 n t s 1 z q 0 i (t409 t q o) = q1 at *
      obtain ⟨r, o1⟩ := q1
      dsimp only at h I ⊢
      by_cases k87 : bget t r = 87
      case neg => rw [ite_eq_right (bN k87)] at h; exact (fst0 h).elim
      obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k87
      rw [ite_eq_left (bT k87)] at h ⊢
      obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 1) rfl
      dsimp only at I1 I2 I3 I4
      rw [I1, Option.bind_some]
      dsimp only
      rw [ite_eq_right (fun c => c r1), r4]
      obtain ⟨w', J1, J2, J3, J4, J5, J6⟩ := next (r + 1) (t26 o1 13) (by omega) (by omega) h
      rw [J1]
      exact ⟨_, rfl, by rw [J2, I2, t409_eq L hq]; simp [bpush, LET], J3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right (bN p1)] at h ⊢; rw [ite_eq_right (by rw [← PL]; exact bN p1)]
  by_cases b1 : m = 0 ∧ (b == 1) = true
  · obtain ⟨rfl, b1⟩ := b1
    rw [ite_eq_left (show ((0 : UInt64) == 0) = true by decide), ite_eq_left b1] at h ⊢; rw [ite_eq_left ⟨rfl, CB.1 b1⟩]
    have I := res 7 (t147 t i) (t26 o 6) (by decide) (by decide) a1 a2
    generalize t415 n t s 0 7 2 0 (t147 t i) (t26 o 6) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := t434_eq L h0 h
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 0) rfl
    dsimp only at I1 I2 I3 I4
    rw [r3, I1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => c r1), r5]
    exact ⟨_, rfl, by rw [I2]; simp [bpush], by omega, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  have nb : ¬ ((if (m == 0) = true then b else 0) == 1) = true := by
    by_cases m0 : m = 0
    · rw [ite_eq_left (bT m0)]; exact fun c => b1 ⟨m0, c⟩
    · rw [ite_eq_right (bN m0)]; decide
  rw [ite_eq_right nb] at h ⊢; rw [ite_eq_right (fun c => b1 ⟨c.1, CB.2 c.2⟩)]
  have I := G f 1 z q 0 i (t411 t q p o) qw [] (.inr (.inr (.inl ⟨.inl rfl, hq, rfl⟩))) z5 z14 hi (by simp [rk]; omega)
  generalize t415 n t s 1 z q 0 i (t411 t q p o) = q1 at *
  obtain ⟨r, o1⟩ := q1
  dsimp only at h I ⊢
  by_cases k87 : bget t r = 87
  · rw [ite_eq_left (bT k87)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k87)] at h ⊢
  obtain ⟨w, I1, I2, I3, I4, I5, -⟩ := use (I h) (k := 1) rfl
  have I5 := I5 (by decide) (by decide)
  dsimp only at I1 I2 I3 I4 I5
  rw [I1, Option.bind_some]
  dsimp only
  rw [ite_eq_right (fun x => k87 ((head_drop t r 87 (by decide)).1 x))]
  exact ⟨_, rfl, by rw [I2, t411_eq L hp]; simp, I3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩

/-- **`t415` is `tr`** -/
theorem t415_good (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} (S : RepS t s cx) : ∀ n, Good t s cx n
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd rfl h
  | n + 1 => by
    have G := t415_good L h0 S n
    intro f m z q p i o qw pw hM z5 z14 hi hf h
    have hM' := hM
    rcases hM with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl | rfl | rfl | rfl, h1, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hm, h1, rfl⟩
    · by_cases k2 : bget t i = 2
      · exact modeLet L h0 S G f 0 z i o rfl k2 z5 z14 hi hf h
      · exact modeR L h0 S G f 0 z 2 0 i o O [] (.inl rfl) z5 z14 (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) hM' hi hf (fun c => k2 c.2) h
    · exact modeR L h0 S G f 6 z q p i o qw pw (.inr rfl) z5 z14 h1 h2 hM' hi hf (fun c => absurd c.1 (by decide)) h
    · exact modeQ L h0 S G f 1 z q p i o qw (.inl rfl) z5 z14 h1 hi hf h
    · exact modeQ L h0 S G f 7 z q p i o qw (.inr rfl) z5 z14 h1 hi hf h
    · exact mode8 L h0 G f z q p i o qw h1 hi hf h
    · exact mode5 L h0 G f z q p i o qw z5 z14 h1 hi hf h
    · exact mode4 L h0 G f z i o z5 z14 q p hi hf h
    · exact modeC L h0 S G f m z q p i o qw hm z5 z14 h1 hi (by rcases hm with rfl | rfl <;> exact hf) h

end BldSpec
