/- Nano/Lexer/ElmSound: the two passes for `UInt8` in the desugaring, the code against its rules: `t446` is `BldSpec.elms` (elements that are any `UInt8` expression), `t448` is `BldSpec.dot8` (the marks). -/
import Nano.Lexer.BldSound2
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec PrjSpec
variable {t : Buf}

/-! ## the sets of words -/
theorem one_mem {i : UInt64} {A : W} (a : At t i A) : ∀ (L : W), 5 ∉ L → 14 ∉ L → (L.map ([·])).contains A = L.contains (bget t i)
  | [], _, _ => rfl
  | x :: L, h5, h14 => by
    simp only [List.mem_cons, not_or] at h5 h14
    simp only [List.map_cons, List.contains_cons, one_mem a L h5.2 h14.2]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact a.one x (Ne.symm h5.1) (Ne.symm h14.1)
theorem t438_eq (k : UInt64) : (t438 k == 1) = ([1, 2, 7, 8, 9, 13, 18, 19, 30, 33, 34, 87] : W).contains k := by
  have m1 : k - 1 < 2 ↔ (k = 1 ∨ k = 2) := by
    have := k.toNat_lt; simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]; omega
  have m2 : k - 7 < 3 ↔ (k = 7 ∨ k = 8 ∨ k = 9) := by
    have := k.toNat_lt; simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]; omega
  rw [Bool.eq_iff_iff]
  simp only [t438, m1, m2, beq_iff_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  clear m1 m2
  repeat' split
  all_goals first | (simp_all; done) | (refine iff_of_true rfl ?_; simp_all; done) | (rename_i h; rcases h with rfl | rfl | rfl <;> simp) | (rename_i h; rcases h with rfl | rfl <;> simp)
theorem t439_eq (k : UInt64) : (t439 k == 1) = ([32, 10, 11, 22, 26, 27, 20, 23] : W).contains k := by
  have m1 : k - 10 < 2 ↔ (k = 10 ∨ k = 11) := by
    have := k.toNat_lt; simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]; omega
  rw [Bool.eq_iff_iff]
  simp only [t439, m1, beq_iff_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  clear m1
  repeat' split
  all_goals first | (simp_all; done) | (rename_i h; rcases h with rfl | rfl <;> simp)
theorem t440_eq (k : UInt64) : (t440 k == 1) = ([9, 13, 19, 33, 34, 87] : W).contains k := by
  rw [Bool.eq_iff_iff]
  simp only [t440, beq_iff_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  repeat' split
  all_goals simp_all

/-! ## `t441`: where an element ends -/
theorem t441_eq (L : t.length < 16777216) : ∀ (n f : Nat) (i d o : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → d.toNat ≤ i.toNat → 0 < i.toNat → o.toNat ≤ 1 →
    (t441 n t i d o = 0 ∧ elE f (t.drop i.toNat) d.toNat (o == 1) = none) ∨
    (t441 n t i d o ≠ 0 ∧ i.toNat ≤ (t441 n t i d o).toNat ∧ (t441 n t i d o).toNat < t.length ∧ elE f (t.drop i.toNat) d.toNat (o == 1) = some (t.drop (t441 n t i d o).toNat))
  | 0, _, _, _, _, h, _, _, _, _, _ => by omega
  | _, 0, _, _, _, _, h, _, _, _, _ => by omega
  | n + 1, f + 1, i, d, o, h1, h2, h3, h4, h5, h6 => by
    simp only [t441, elE]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, tj, a1, a2, A, a, sp, sA⟩
    · rw [ite_eq_left (bT c0), sn]; exact .inl ⟨rfl, rfl⟩
    rw [ite_eq_right (bN c0), sp, Option.bind_some]
    have IH := fun d o => t441_eq L n f (t147 t i) d o (by omega) (by omega) a2
    have i0 : i ≠ 0 := by rintro rfl; simp at h5
    have here : (i ≠ 0 ∧ i.toNat ≤ i.toNat ∧ i.toNat < t.length ∧ some (t.drop i.toNat) = some (t.drop i.toNat)) := ⟨i0, Nat.le_refl _, by omega, rfl⟩
    have M1 := one_mem a [1, 2, 7, 8, 9, 13, 18, 19, 30, 33, 34, 87] (by decide) (by decide)
    have M2 := one_mem a [32, 10, 11, 22, 26, 27, 20, 23] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil] at M1 M2
    have Mm : (t2 t i (t147 t i) = 1) ↔ A = MATCH := by
      rw [t2_eq t _ _ L a1 a2, sA]; by_cases e : A = MATCH <;> simp [e]
    dsimp only
    rw [show LET = 2 from rfl, M1, M2, ← t438_eq, ← t439_eq]
    simp only [a.one 15 (by decide) (by decide), a.one 31 (by decide) (by decide), a.one 86 (by decide) (by decide), a.one 6 (by decide) (by decide), a.one 7 (by decide) (by decide), ← Mm]
    generalize bget t i = k at *
    by_cases hd : d = 0
    · subst hd
      rw [ite_eq_left (by rfl)]
      simp only [UInt64.toNat_zero, true_and, beq_self_eq_true, Bool.true_and]
      by_cases k15 : k = 15
      · rw [ite_eq_left (bT k15), ite_eq_left (.inl k15)]; exact .inr here
      by_cases k31 : k = 31
      · rw [ite_eq_right (bN k15), ite_eq_left (bT k31), ite_eq_left (.inr k31)]; exact .inr here
      rw [ite_eq_right (bN k15), ite_eq_right (bN k31), ite_eq_right (c := k = 15 ∨ k = 31) (fun h => h.elim k15 k31)]
      by_cases k86 : k = 86
      · rw [ite_eq_left (bT k86), ite_eq_left k86]
        by_cases o1 : o = 1
        · rw [ite_eq_left (bT o1), ite_eq_left (bT o1)]; exact .inl ⟨rfl, rfl⟩
        · rw [ite_eq_right (bN o1), ite_eq_right (bN o1)]; exact .inr here
      rw [ite_eq_right (bN k86), ite_eq_right k86]
      have e : ((if (t438 k == 1) = true then 1 else t2 t i (t147 t i)) == 1) = true ↔ ((t438 k == 1) = true ∨ t2 t i (t147 t i) = 1) := by
        by_cases q : (t438 k == 1) = true <;> simp [q]
      by_cases en : (t438 k == 1) = true ∨ t2 t i (t147 t i) = 1
      · rw [ite_eq_left (e.2 en), ite_eq_left en]; exact .inl ⟨rfl, rfl⟩
      rw [ite_eq_right (mt e.1 en), ite_eq_right en]
      have k7 : k ≠ 7 := by rintro rfl; exact en (.inl rfl)
      have := IH (if (k == 6) = true then 1 else 0) (if (t439 k == 1) = true then 1 else o) (by split <;> simp; omega) (by omega) (by split <;> first | decide | exact h6)
      have d1 : (if (k == 6) = true then (1 : UInt64) else 0).toNat = if k = 6 then 0 + 1 else if k = 7 then 0 - 1 else 0 := by by_cases k6 : k = 6 <;> simp [k6]
      have o1 : ((if (t439 k == 1) = true then (1 : UInt64) else o) == 1) = (o == 1 || t439 k == 1) := by
        by_cases q : (t439 k == 1) = true
        · simp [q]
        · simp [Bool.eq_false_iff.2 q]
      rw [d1, o1] at this
      rcases this with h | ⟨g1, g2, g3, g4⟩
      · exact .inl h
      · exact .inr ⟨g1, by omega, g3, g4⟩
    · rw [ite_eq_right (bN hd)]
      have hn := dn0 hd
      simp only [hn, false_and, ite_false, show (d.toNat == 0) = false by simpa using hn, Bool.false_and, Bool.or_false]
      have dp : (d + 1).toNat = d.toNat + 1 := add1 (by omega)
      have dm := dn1 hd
      have e : (if (k == 6) = true then d + 1 else if (k == 7) = true then d - 1 else d).toNat = (if k = 6 then d.toNat + 1 else if k = 7 then d.toNat - 1 else d.toNat) := by
        by_cases k6 : k = 6
        · simp [k6, dp]
        by_cases k7 : k = 7
        · simp [k7, dm]
        simp [k6, k7]
      have le : (if (k == 6) = true then d + 1 else if (k == 7) = true then d - 1 else d).toNat ≤ (t147 t i).toNat := by
        rw [e]; repeat' split
        all_goals omega
      have := IH _ o le (by omega) h6
      rw [e] at this
      rcases this with h | ⟨g1, g2, g3, g4⟩
      · exact .inl h
      · exact .inr ⟨g1, by omega, g3, g4⟩

/-- **`t442` is `stdE`** -/
theorem t442_eq (L : t.length < 16777216) (i e : UInt64) (he : e.toNat ≤ t.length) (e0 : e ≠ 0) : (t442 t i e == 1) = stdE (t.drop i.toNat) (t.length - e.toNat) := by
  unfold t442 stdE
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · dsimp only; rw [ite_eq_left (bT c0), sn]; rfl
  dsimp only
  rw [ite_eq_right (bN c0), sp]
  have E := (t404_eq L a1 a2).1
  rw [sA] at E
  have z : bget t i ≠ 14 → t404 t i (t147 t i) = 0 := fun h => by unfold t404; simp [h]
  dsimp only
  rw [← E, show B = nm 98 from rfl, show C = nm 99 from rfl, ← t400_eq L (by decide), ← t400_eq L (by decide), a.hd, List.length_drop,
    show (A == [6]) = (bget t i == 6) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact a.one 6 (by decide) (by decide)]
  have le : (t.length - (t147 t i).toNat == t.length - e.toNat) = (t147 t i == e) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj]; omega
  rw [le]
  by_cases k6 : bget t i = 6
  · rw [ite_eq_left (bT k6), z (by rw [k6]; decide), k6]
    have K := t164_ok L 16777216 (t.length - (t147 t i).toNat + 1) (t147 t i) 0 a2 (by omega) (by simp) (by simp; omega)
    simp only [UInt64.toNat_zero] at K
    have m : ((if (t400 t (t147 t i) == 98) = true then k1 else if (t400 t (t147 t i) == 99) = true then 1 else 0) == 1) = (t400 t (t147 t i) == 98 || t400 t (t147 t i) == 99) := by
      by_cases x1 : t400 t (t147 t i) = 98
      · simp [x1, C.k1]
      by_cases x2 : t400 t (t147 t i) = 99 <;> simp [x1, x2]
    rw [m]
    have c : ((if (t164 16777216 t (t147 t i) 0 == e) = true then (1 : UInt64) else 0) == 1) = (PrjSpec.close (t.length - (t147 t i).toNat + 1) (t.drop (t147 t i).toNat) 0).any fun r1 => r1.length == t.length - e.toNat := by
      cases hc : PrjSpec.close (t.length - (t147 t i).toNat + 1) (t.drop (t147 t i).toNat) 0 with
      | none => rw [hc] at K; simp only at K; rw [K]; simp [Ne.symm e0]
      | some r =>
        rw [hc] at K; obtain ⟨K1, K2, K3, rfl⟩ := K
        rw [Option.any_some, List.length_drop, Bool.eq_iff_iff, beq_iff_eq (a := t.length - _)]
        by_cases q : t164 16777216 t (t147 t i) 0 = e
        · simp [q]
        · simp [q]; rw [← UInt64.toNat_inj] at q; omega
    rw [← c]
    cases (t400 t (t147 t i) == 98 || t400 t (t147 t i) == 99) <;> simp
  · rw [ite_eq_right (bN k6), bF k6]
    by_cases q : t147 t i = e
    · rw [q]; by_cases k5 : bget t i = 5 <;> simp [k5]
    · simp [q]

/-- **`t443` is `genE`** -/
theorem t443_eq (L : t.length < 16777216) {i l : UInt64} (hi : 0 < i.toNat) (h : i.toNat ≤ t.length) : (t443 t l i == 1) = genE (l == 1) (t.drop i.toNat) := by
  unfold t443 genE
  have K := t441_eq L 16777216 (t.length - i.toNat + 1) i 0 0 (by omega) (by omega) h (by simp) hi (by simp)
  simp only [UInt64.toNat_zero, show ((0 : UInt64) == 1) = false from rfl] at K
  rw [List.length_drop]
  dsimp only
  rcases K with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩
  · rw [k1, k2]; rfl
  rw [k4]
  generalize t441 16777216 t i 0 0 = e at *
  dsimp only
  rw [ite_eq_right (bN k1), List.length_drop, ← t442_eq L i e (by omega) k1, hdB _ _ (by decide)]
  have le : (t.length - e.toNat != t.length - i.toNat) = !(e == i) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ne_eq, ← UInt64.toNat_inj]; omega
  rw [le]
  by_cases q : e = i
  · simp [q]
  rw [ite_eq_right (bN q)]
  by_cases l1 : l = 1
  · by_cases w : t442 t i e = 1 <;> simp [q, l1, w]
  · by_cases b : bget t e = 86 <;> by_cases w : t442 t i e = 1 <;> simp [q, l1, w, b]
theorem t444_eq (c : UInt64) (o : Buf) : t444 c o = o ++ (if (c == 1) = true then [7, 7, 7, 7] else []) := by
  by_cases h : c = 1 <;> simp [t444, h, t26, bpush]

/-- **`t445` is `elm`** -/
theorem t445_eq (L : t.length < 16777216) : ∀ (n f : Nat) (l c s i : UInt64) (o : Buf), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → (s = 1 → 0 < i.toNat) →
    ∃ w, elm f (l == 1) (c == 1) (s == 1) (t.drop i.toNat) = (w, t.drop (t445 n t l c s i o).1.toNat) ∧ (t445 n t l c s i o).2 = o ++ w ∧
      i.toNat ≤ (t445 n t l c s i o).1.toNat ∧ (t445 n t l c s i o).1.toNat ≤ t.length
  | 0, _, _, _, _, _, _, h, _, _, _ => by omega
  | _, 0, _, _, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, l, c, s, i, o, h1, h2, h3, h4 => by
    simp only [t445, elm]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, tj, a1, a2, A, a, sp, sA⟩
    · rw [ite_eq_left (bT c0), sn]; exact ⟨[], rfl, by simp, Nat.le_refl _, h3⟩
    rw [ite_eq_right (bN c0), sp]
    have IH := fun l c s o => t445_eq L n f l c s (t147 t i) o (by omega) (by omega) a2 (fun _ => by omega)
    have M := one_mem a [9, 13, 19, 33, 34, 87] (by decide) (by decide)
    simp only [List.map_cons, List.map_nil] at M
    dsimp only
    rw [M, ← t440_eq]
    simp only [a.one 7 (by decide) (by decide), a.one 31 (by decide) (by decide), a.one 6 (by decide) (by decide), a.one 30 (by decide) (by decide), a.one 86 (by decide) (by decide), a.one 15 (by decide) (by decide)]
    have e30 : (A == [30]) = (bget t i == 30) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact a.one 30 (by decide) (by decide)
    rw [e30]
    have c1 : ((if (bget t i == 7) = true then (31 : UInt64) else bget t i) == 31) = true ↔ (bget t i = 7 ∨ bget t i = 31) := by by_cases q : bget t i = 7 <;> simp [q]
    have c2 : ((if (bget t i == 15) = true then (86 : UInt64) else bget t i) == 86) = true ↔ (bget t i = 86 ∨ bget t i = 15) := by by_cases q : bget t i = 15 <;> simp [q]
    have c3 : ((if (bget t i == 30) = true then (6 : UInt64) else bget t i) == 6) = true ↔ (bget t i = 6 ∨ bget t i = 30) := by by_cases q : bget t i = 30 <;> simp [q]
    by_cases q1 : bget t i = 7 ∨ bget t i = 31
    · rw [ite_eq_left (c1.2 q1), ite_eq_left q1]
      exact ⟨_, rfl, t444_eq _ _, Nat.le_refl _, h3⟩
    rw [ite_eq_right (mt c1.1 q1), ite_eq_right q1]
    by_cases q2 : bget t i = 86 ∨ bget t i = 15
    · have q3 : ¬ (bget t i = 6 ∨ bget t i = 30) := by rcases q2 with q | q <;> rw [q] <;> decide
      have eA : A = [bget t i] := by
        rcases q2 with q | q <;> rw [q]
        · exact (a.one 86 (by decide) (by decide)).2 q
        · exact (a.one 15 (by decide) (by decide)).2 q
      rw [ite_eq_left (c2.2 q2), ite_eq_right q3, ite_eq_left q2]
      obtain ⟨w, I1, I2, I3, I4⟩ := IH l 0 1 (t26 (t444 c o) (bget t i))
      simp only [show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl] at I1
      rw [I1]
      refine ⟨_, rfl, ?_, by omega, I4⟩
      rw [I2, t444_eq, eA]; simp [t26, bpush]
    rw [ite_eq_right (mt c2.1 q2)]
    have gE : ((if (s == 1) = true then t443 t l i else 0) == 1) = (s == 1 && genE (l == 1) (t.drop i.toNat)) := by
      by_cases s1 : s = 1
      · rw [← t443_eq L (h4 s1) h3]; simp [s1]
      · simp [s1]
    generalize (if (s == 1) = true then t443 t l i else 0) = g at *
    rw [← gE]
    have bE : ((if (c == 1) = true then 1 else g) == 1) = (c == 1 || g == 1) := by by_cases x : c = 1 <;> simp [x]
    generalize (if (c == 1) = true then 1 else g) = b at *
    rw [← bE]
    have oE : t6 16777216 t i (t147 t i) (if (g == 1) = true then t26 (t280 100 (t26 (t26 (t280 99 (t26 o 6)) 6) 6)) 6 else o) =
        o ++ ((if (g == 1) = true then [6] ++ C ++ [6, 6] ++ D ++ [6] else []) ++ A) := by
      rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), sA]
      by_cases x : g = 1 <;> simp [x, t26, bpush, t280_nm, C, D]
    rw [oE]
    generalize (if (g == 1) = true then [6] ++ C ++ [6, 6] ++ D ++ [6] else []) = p at *
    by_cases q3 : bget t i = 6 ∨ bget t i = 30
    · rw [ite_eq_left (c3.2 q3), ite_eq_left q3]
      obtain ⟨w, I1, I2, I3, I4⟩ := IH (if (bget t i == 30) = true then 1 else 0) 0 1 (o ++ (p ++ A))
      have l1 : ((if (bget t i == 30) = true then (1 : UInt64) else 0) == 1) = (bget t i == 30) := by by_cases x : bget t i = 30 <;> simp [x]
      simp only [l1, show ((0 : UInt64) == 1) = false from rfl, show ((1 : UInt64) == 1) = true from rfl] at I1
      rw [I1]
      generalize t445 n t (if (bget t i == 30) = true then 1 else 0) 0 1 (t147 t i) (o ++ (p ++ A)) = z at *
      obtain ⟨r, o2⟩ := z
      dsimp only at I2 I3 I4 ⊢
      by_cases hr : r < bsize t
      · have hl := (lt_bsize L).1 hr
        have e1 := add1 (p := r) (by omega)
        rw [ite_eq_left hr]
        obtain ⟨w', J1, J2, J3, J4⟩ := t445_eq L n f l b 0 (r + 1) (t26 o2 (bget t r)) (by omega) (by omega) (by omega) (fun h => absurd h (by decide))
        rw [show ((0 : UInt64) == 1) = false from rfl] at J1
        rw [show (t.drop r.toNat).tail = t.drop (r + 1).toNat by rw [List.tail_drop, e1], J1]
        refine ⟨_, rfl, ?_, by omega, J4⟩
        rw [J2, I2, drop_cons' hl, ← BufL.bget_eq_getD]; simp [t26, bpush]
      · have hl : t.drop r.toNat = [] := List.drop_eq_nil_of_le (by have := mt (lt_bsize L).2 hr; omega)
        rw [ite_eq_right hr]
        have e : elm f (l == 1) (b == 1) false [] = ([], []) := by cases f <;> simp [elm, splitTok]
        refine ⟨p ++ A ++ w, ?_, by dsimp only; rw [I2]; simp, by dsimp only; omega, I4⟩
        dsimp only; rw [hl, List.tail_nil, e]; simp
    · rw [ite_eq_right (mt c3.1 q3), ite_eq_right q3, ite_eq_right q2]
      obtain ⟨w, I1, I2, I3, I4⟩ := IH l b (t440 (bget t i)) (o ++ (p ++ A))
      rw [I1]
      exact ⟨_, rfl, by rw [I2]; simp, by omega, I4⟩

theorem elm_len : ∀ (f : Nat) (l o s : Bool) (ts : W), (elm f l o s ts).1.length + 25 * (elm f l o s ts).2.length ≤ 25 * ts.length + 4
  | 0, l, o, s, ts => by simp [elm]
  | f + 1, l, o, s, ts => by
    simp only [elm]
    rcases sp : splitTok ts with _ | ⟨a, r⟩
    · simp
    have h := PrjSpec.splitTok_len sp
    have h1 := DsSpec.splitTok_len sp
    dsimp only
    have hp : ∀ b : Bool, (if b = true then [6] ++ C ++ [6, 6] ++ D ++ [6] else ([] : W)).length ≤ 16 := fun b => by cases b <;> decide
    have he : ∀ b : Bool, (if b = true then [7, 7, 7, 7] else ([] : W)).length ≤ 4 := fun b => by cases b <;> decide
    have hp := hp (s && genE l ts); have he := he o
    generalize (if (s && genE l ts) = true then [6] ++ C ++ [6, 6] ++ D ++ [6] else []) = p at *
    generalize (if o = true then [7, 7, 7, 7] else []) = e at *
    split
    · dsimp only; omega
    split
    · have i1 := elm_len f (a == [30]) false true r
      generalize elm f (a == [30]) false true r = q at *
      have i2 := elm_len f l (o || (s && genE l ts)) false q.2.tail
      have : q.2.length = (q.2.take 1).length + q.2.tail.length := by cases q.2 <;> simp; omega
      simp only [List.length_append]; omega
    split
    · have i1 := elm_len f l false true r
      simp only [List.length_append]; omega
    · have i1 := elm_len f l (o || (s && genE l ts)) ([[9], [13], [19], [33], [34], [87]].contains a) r
      simp only [List.length_append]; omega

/-- **`t446` is `elms`** -/
theorem t446_sound (t : Buf) (L : t.length < 16777216) (h : t446 t ≠ []) : elms t = some (t446 t) ∧ (t446 t).length < 16777216 := by
  unfold t446 at h ⊢
  unfold elms
  have bs := bsize_toNatL (t := t) (by omega)
  have H := t402_eq L (e := bsize t) (by omega) 16777216 (t.length + 1) 0 (by simp; omega) (by simp) (by simp)
  rw [bs, Nat.sub_self, UInt64.toNat_zero, List.drop_zero] at H
  rw [← H]
  by_cases z : t402 16777216 t 0 (bsize t) = 1
  case neg => rw [ite_eq_right (bN z), bF z]; exact ⟨rfl, L⟩
  rw [ite_eq_left (bT z)] at h ⊢
  obtain ⟨w, I1, I2, I3, I4⟩ := t445_eq L 16777216 (t.length + 1) 0 0 0 0 bnew (by simp; omega) (by simp) (by simp) (fun h => absurd h (by decide))
  have ln := elm_len (t.length + 1) false false false t
  simp only [UInt64.toNat_zero, List.drop_zero, show ((0 : UInt64) == 1) = false from rfl] at I1
  rw [I1] at ln
  rw [bT z, ite_eq_right (by decide), I1]
  generalize t445 16777216 t 0 0 0 0 bnew = q at *
  obtain ⟨r, o⟩ := q
  dsimp only at *
  rw [show bnew = ([] : W) from rfl, List.nil_append] at I2; subst I2
  by_cases hr : r = bsize t
  · rw [ite_eq_left (bT hr)] at h ⊢
    have e : t.drop r.toNat = [] := List.drop_eq_nil_of_le (by rw [hr, bs]; exact Nat.le_refl _)
    by_cases hs : bsize o < 16777216
    · rw [ite_eq_left hs]
      have := UInt64.lt_iff_toNat_lt.1 hs; rw [bsize_toNatL (by omega)] at this; simp only [UInt64.reduceToNat] at this
      exact ⟨ite_eq_left ⟨e, this⟩, this⟩
    · rw [ite_eq_right hs] at h; exact absurd rfl h
  · rw [ite_eq_right (bN hr)] at h; exact absurd rfl h

/-! ## the marks: `t448` is `dot8` -/
/-- a name with a dot `n + n + 3` words before its end, and then the characters `a` -/
theorem t447_eq (L : t.length < 16777216) {i j m a : UInt64} (n : Nat) (hij : i.toNat < j.toNat) (hj : j.toNat ≤ t.length) (hm : m.toNat = 2 * n + 3) (hn : n < 20) (P : W) (hP : P = 1 :: 46 :: chars n a) (lP : P.length = 2 * n + 3) :
    ((if (t447 t i j m == 0) = true then 0 else t284 n t (t447 t i j m) a) == 1) = true ↔
      ((slice t i.toNat j.toNat).head? = some 14 ∧ P.isSuffixOf (slice t i.toNat j.toNat) = true ∧ m.toNat + 1 < (slice t i.toNat j.toNat).length ∧
        RES.contains ((slice t i.toNat j.toNat).take ((slice t i.toNat j.toNat).length - m.toNat) ++ [0]) = false) := by
  have hdA : (slice t i.toNat j.toNat).head? = some (bget t i) := by rw [slice_head t _ _ hij hj, BufL.bget_eq_getD]
  have R : bget t i = 14 → m.toNat + 1 < j.toNat - i.toNat → (t437 t (i + 1) (j - m) == 1) = RES.contains ((slice t i.toNat j.toNat).take (j.toNat - i.toNat - m.toNat) ++ [0]) := fun k14 l => by
    have s0 : (j - m).toNat = j.toNat - m.toNat := subU (by omega)
    have s1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
    rw [t437_eq L (by omega) (by omega), s0, s1]
    have e : (slice t i.toNat j.toNat).take (j.toNat - i.toNat - m.toNat) = 14 :: slice t (i.toNat + 1) (j.toNat - m.toNat) := by
      have g : t.drop i.toNat = 14 :: t.drop (i.toNat + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]; congr 1; rw [← k14, BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      simp only [slice]; rw [g, List.take_take, show min (j.toNat - i.toNat - m.toNat) (j.toNat - i.toNat) = (j.toNat - m.toNat - (i.toNat + 1)) + 1 by omega, List.take_succ_cons]
    rw [e]
  rw [hdA, slice_len (by omega) hj, List.isSuffixOf_iff_suffix, sfx P (by omega) hj, lP]
  unfold t447
  have e1 : (i + m + 1).toNat = i.toNat + m.toNat + 1 := by
    have e := addU (p := i) (k := m) (by omega) (by omega)
    rw [UInt64.toNat_add, e, show ((1 : UInt64).toNat) = 1 from rfl]; omega
  by_cases k14 : bget t i = 14
  case neg => simp [k14]
  by_cases kl : i + m + 1 < j
  case neg =>
    have := (not_congr UInt64.lt_iff_toNat_lt).1 kl
    simp [k14, kl]; intro _ _; omega
  have kl' := UInt64.lt_iff_toNat_lt.1 kl
  have s0 : (j - m).toNat = j.toNat - m.toNat := subU (by omega)
  have s1 : (j - m + 1).toNat = j.toNat - m.toNat + 1 := by rw [add1 (by omega), s0]
  have s2 : (j - m + 2).toNat = j.toNat - m.toNat + 2 := by rw [addU (k := 2) (by omega) (by decide), s0]; rfl
  have T284 := t284_eq L n (j - m + 2) a (by omega)
  have c1 := head_bget t (j - m) (by omega)
  have c2 := head_bget t (j - m + 1) (by omega)
  rw [s0, show j.toNat - m.toNat + 1 = (j - m + 1).toNat by omega] at c1
  rw [show (j - m + 1).toNat + 1 = (j - m + 2).toNat by omega] at c2
  have sl : slice t (j.toNat - P.length) j.toNat = P ↔ P.isPrefixOf (t.drop (j.toNat - m.toNat)) = true := by
    rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
    simp only [slice, lP, hm, show j.toNat - (j.toNat - (2 * n + 3)) = 2 * n + 3 by omega]
    exact eq_comm
  rw [lP] at sl
  have nz : j - m + 2 ≠ 0 := by intro e; rw [e] at s2; simp at s2
  rw [sl, c1, c2, hP]
  simp only [List.isPrefixOf, ← T284]
  by_cases b1 : bget t (j - m) = 1
  · by_cases b2 : bget t (j - m + 1) = 46
    · rw [← R k14 (by omega)]
      by_cases r : (t437 t (i + 1) (j - m) == 1) = true
      · simp [k14, kl, b1, b2, r]
      · simp only [k14, kl, b1, b2, beq_self_eq_true, ite_true, Bool.true_and, r, Bool.false_eq_true, ite_false]
        rw [ite_eq_right (bN nz)]
        exact ⟨fun h => ⟨trivial, ⟨by omega, h⟩, by omega, trivial⟩, fun h => h.2.1.2⟩
    · simp [k14, kl, b1, b2, Ne.symm b2]
  · simp [k14, kl, b1, Ne.symm b1]

theorem t448_eq (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (o : Buf), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length →
    t448 n t i o = o ++ dot8 f (t.drop i.toNat)
  | 0, _, _, _, h, _, _ => by omega
  | _, 0, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, o, h1, h2, h3 => by
    simp only [t448, dot8]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, tj, a1, a2, A, a, sp, sA⟩
    · rw [ite_eq_left (bT c0), sn]; simp
    rw [ite_eq_right (bN c0), sp]
    have IH := fun o => t448_eq L n f (t147 t i) o (by omega) (by omega) a2
    have n1 := nm_tokB L (c := 98) (by decide) a; have n2 := nm_tokB L (c := 99) (by decide) a; have n3 := nm_tokB L (c := 100) (by decide) a
    have n4 := nm_tokB L (c := 54) (by decide) a; have n5 := nm_tokB L (c := 51) (by decide) a
    have E1 := t447_eq L (m := 17) (a := 15890615721357172) 7 a1 a2 (by decide) (by decide) TOU8 (by decide) (by decide)
    have E2 := t447_eq L (m := 19) (a := 3762322555740188532) 8 a1 a2 (by decide) (by decide) TOU64 (by decide) (by decide)
    have E3 := t447_eq L (m := 19) (a := 3617362942734200692) 8 a1 a2 (by decide) (by decide) TOU32 (by decide) (by decide)
    rw [sA] at E1 E2 E3
    have lA : A.length = (t147 t i).toNat - i.toNat := by rw [← sA, slice_len (by omega) a2]
    have m1 : t400 t i - 98 < 3 ↔ (t400 t i = 98 ∨ t400 t i = 99 ∨ t400 t i = 100) := by
      have := (t400 t i).toNat_lt; simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]; omega
    dsimp only
    -- the marks are no names with a dot
    have nd : ∀ c : UInt64, A = nm c → ¬ (A.head? = some 14 ∧ TOU8.isSuffixOf A = true ∧ 18 < A.length ∧ RES.contains (A.take (A.length - 17) ++ [0]) = false) ∧ ¬ (A.head? = some 14 ∧ TOU64.isSuffixOf A = true ∧ 20 < A.length ∧ RES.contains (A.take (A.length - 19) ++ [0]) = false) ∧ ¬ (A.head? = some 14 ∧ TOU32.isSuffixOf A = true ∧ 20 < A.length ∧ RES.contains (A.take (A.length - 19) ++ [0]) = false) := fun c h => by
      rw [h]; refine ⟨?_, ?_, ?_⟩ <;> (rintro ⟨-, -, q, -⟩; exact absurd q (by simp [nm]))
    by_cases q : t400 t i = 98 ∨ t400 t i = 99 ∨ t400 t i = 100
    · rw [ite_eq_left (m1.2 q), IH]
      rcases q with q | q | q <;> rw [q] at n1 n2 n3 ⊢
      · have h : A = B := eq_of_beq n1
        rw [ite_eq_right (nd _ h).1, ite_eq_right (nd _ h).2.1, ite_eq_right (nd _ h).2.2, ite_eq_left h]; simp [t26, bpush]
      · have h : A = C := eq_of_beq n2
        have h1 : ¬ A = B := by rw [h]; decide
        rw [ite_eq_right (nd _ h).1, ite_eq_right (nd _ h).2.1, ite_eq_right (nd _ h).2.2, ite_eq_right h1, ite_eq_left h]; simp [t26, bpush]
      · have h : A = D := eq_of_beq n3
        have h1 : ¬ A = B := by rw [h]; decide
        have h2 : ¬ A = C := by rw [h]; decide
        rw [ite_eq_right (nd _ h).1, ite_eq_right (nd _ h).2.1, ite_eq_right (nd _ h).2.2, ite_eq_right h1, ite_eq_right h2, ite_eq_left h]; simp [t26, bpush]
    rw [ite_eq_right (mt m1.1 q)]
    by_cases q' : t400 t i = 54 ∨ t400 t i = 51
    · rw [ite_eq_left (by rcases q' with e | e <;> rw [e] <;> rfl), IH]
      rcases q' with q' | q' <;> rw [q'] at n4 n5 ⊢
      · have h : A = M64 := eq_of_beq n4
        rw [ite_eq_right (nd _ h).1, ite_eq_right (nd _ h).2.1, ite_eq_right (nd _ h).2.2, h,
          show (if M64 = B then ([129] : W) else if M64 = C then [130] else if M64 = D then [131] else if M64 = M64 then [133] else if M64 = M32 then [132] else M64) = [133] by decide]
        simp [t26, bpush]
      · have h : A = M32 := eq_of_beq n5
        rw [ite_eq_right (nd _ h).1, ite_eq_right (nd _ h).2.1, ite_eq_right (nd _ h).2.2, h,
          show (if M32 = B then ([129] : W) else if M32 = C then [130] else if M32 = D then [131] else if M32 = M64 then [133] else if M32 = M32 then [132] else M32) = [132] by decide]
        simp [t26, bpush]
    rw [ite_eq_right (by simp only [not_or] at q'; simp [q'.1, q'.2])]
    have h4' : ¬ A = M64 := by intro h; rw [show (A == nm 54) = true from beq_iff_eq.2 h] at n4; exact q' (.inl (by simpa using n4.symm))
    have h5' : ¬ A = M32 := by intro h; rw [show (A == nm 51) = true from beq_iff_eq.2 h] at n5; exact q' (.inr (by simpa using n5.symm))
    simp only [not_or] at q
    have h1 : ¬ A = B := by intro h; rw [show (A == nm 98) = true from beq_iff_eq.2 h] at n1; exact q.1 (by simpa using n1.symm)
    have h2 : ¬ A = C := by intro h; rw [show (A == nm 99) = true from beq_iff_eq.2 h] at n2; exact q.2.1 (by simpa using n2.symm)
    have h3' : ¬ A = D := by intro h; rw [show (A == nm 100) = true from beq_iff_eq.2 h] at n3; exact q.2.2 (by simpa using n3.symm)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3', ite_eq_right h4', ite_eq_right h5']
    have cut : ∀ (m : UInt64) (o : Buf), m.toNat < A.length → t6 16777216 t i (t147 t i - m) o = o ++ A.take (A.length - m.toNat) := fun m o hm => by
      have s1 : (t147 t i - m).toNat = (t147 t i).toNat - m.toNat := subU (by omega)
      rw [t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), s1, ← sA]
      simp only [slice, List.take_take, List.length_take, List.length_drop]; congr 2; omega
    by_cases g1 : A.head? = some 14 ∧ TOU8.isSuffixOf A = true ∧ 18 < A.length ∧ RES.contains (A.take (A.length - 17) ++ [0]) = false
    · rw [ite_eq_left (E1.2 g1), ite_eq_left g1, IH]
      rw [ite_eq_right (by decide), ite_eq_left (by decide), cut _ _ (by have := g1.2.2.1; simp; omega)]
      simp [C.k1, t26, bpush]
    rw [ite_eq_right (mt E1.1 g1), ite_eq_right g1]
    by_cases g2 : A.head? = some 14 ∧ TOU64.isSuffixOf A = true ∧ 20 < A.length ∧ RES.contains (A.take (A.length - 19) ++ [0]) = false
    · rw [ite_eq_left (E2.2 g2), ite_eq_left g2, IH]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), cut _ _ (by have := g2.2.2.1; simp; omega)]
      simp [C.k1, t26, bpush]
    rw [ite_eq_right (mt E2.1 g2), ite_eq_right g2]
    by_cases g3 : A.head? = some 14 ∧ TOU32.isSuffixOf A = true ∧ 20 < A.length ∧ RES.contains (A.take (A.length - 19) ++ [0]) = false
    · rw [ite_eq_left (E3.2 g3), ite_eq_left g3, IH]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), cut _ _ (by have := g3.2.2.1; simp; omega)]
      simp [C.k1, t26, bpush]
    rw [ite_eq_right (mt E3.1 g3), ite_eq_right g3, ite_eq_left (by rfl), IH, t6_eq _ t _ _ _ L a2 (by omega) (by omega), sA]; simp

/-- the marks take no more words than the names -/
theorem dot8_len : ∀ (f : Nat) (ts : W), (dot8 f ts).length ≤ ts.length
  | 0, _ => by simp [dot8]
  | f + 1, ts => by
    simp only [dot8]
    rcases sp : splitTok ts with _ | ⟨a, r⟩
    · simp
    have h := PrjSpec.splitTok_len sp
    have h1 := DsSpec.splitTok_len sp
    have ih := dot8_len f r
    dsimp only
    rw [List.length_append]
    have : (if a.head? = some 14 ∧ TOU8.isSuffixOf a ∧ 18 < a.length ∧ RES.contains (a.take (a.length - 17) ++ [0]) = false then [6, 130] ++ a.take (a.length - 17) ++ [0, 7]
      else if a.head? = some 14 ∧ TOU64.isSuffixOf a ∧ 20 < a.length ∧ RES.contains (a.take (a.length - 19) ++ [0]) = false then [6, 133] ++ a.take (a.length - 19) ++ [0, 7]
      else if a.head? = some 14 ∧ TOU32.isSuffixOf a ∧ 20 < a.length ∧ RES.contains (a.take (a.length - 19) ++ [0]) = false then [6, 132] ++ a.take (a.length - 19) ++ [0, 7]
      else if a = B then [129] else if a = C then [130] else if a = D then [131] else if a = M64 then [133] else if a = M32 then [132] else a).length ≤ a.length := by
      split
      · simp; omega
      split
      · simp; omega
      split
      · simp; omega
      repeat' split
      all_goals simp; try omega
    omega
end BldSpec
