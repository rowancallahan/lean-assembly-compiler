/- Nano/Lexer/SmlQuick: the one look at a text that says "no small form here" (`C.t558`, Nano/Lexer/Sml.lean): then `SmlSpec.sml` leaves the text as it is (`t558_sound`). -/
import Nano.Lexer.SmlId
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-- the words of the code for the state `s` -/
structure Rep (s : St) (b g p l q : UInt64) : Prop where
  b : (b == 1) = s.b
  g : g.toNat = s.g
  p : p.toNat = s.p
  l : l.toNat = s.l
  q : q.toNat = if s.e then s.d + 1 else 0
theorem no_if {c : Prop} [Decidable c] {x : UInt64} (h : ((if c then 0 else x) == 1) = true) : ¬ c ∧ (x == 1) = true := by
  by_cases z : c
  · rw [ite_eq_left z] at h; exact absurd h (by decide)
  · rw [ite_eq_right z] at h; exact ⟨z, h⟩
theorem nat_eq {x c : UInt64} {n : Nat} (h : x.toNat = n) : (x = c) = (n = c.toNat) := by rw [← h]; exact propext ⟨fun h => by rw [h], fun h => UInt64.toNat_inj.1 h⟩

theorem l_step {k l : UInt64} {n : Nat} (h : l.toNat = n) :
    (t554 k l).toNat = if k = 2 then 1 else if n = 1 then (if k = 6 then 2 else if k = 14 then 6 else 0) else if n = 2 then (if k = 14 then 3 else 0) else if n = 3 then (if k = 15 then 4 else 0)
      else if n = 4 then (if k = 14 then 5 else 0) else 0 := by
  unfold t554; simp only [beq_iff_eq, nat_eq h]
  by_cases c : k = 2; · simp [c]
  rw [ite_eq_right c, ite_eq_right c]
  have z0 : (0 : UInt64).toNat = 0 := rfl
  have z1 : (1 : UInt64).toNat = 1 := rfl
  have z2 : (2 : UInt64).toNat = 2 := rfl
  have z3 : (3 : UInt64).toNat = 3 := rfl
  have z4 : (4 : UInt64).toNat = 4 := rfl
  rw [z0, z1, z2, z3, z4]
  by_cases n0 : n = 0; · subst n0; simp
  by_cases n1 : n = 1; · subst n1; simp; split <;> (try split) <;> rfl
  by_cases n2 : n = 2; · subst n2; simp; split <;> rfl
  by_cases n3 : n = 3; · subst n3; simp; split <;> rfl
  by_cases n4 : n = 4; · subst n4; simp; split <;> rfl
  simp [n0, n1, n2, n3, n4]
theorem g_step {k g : UInt64} {n : Nat} (h : g.toNat = n) : (t555 k g).toNat = if k = 1 then 1 else if n = 1 then 2 else if n = 2 then (if k = 6 then 3 else 0) else n := by
  unfold t555; simp only [beq_iff_eq, nat_eq h]
  by_cases c : k = 1; · simp [c]
  rw [ite_eq_right c, ite_eq_right c]
  by_cases n1 : n = 1; · subst n1; simp
  by_cases n2 : n = 2; · subst n2; simp; split <;> rfl
  simp [n1, n2, h]
theorem p_step {k p : UInt64} {n : Nat} (h : p.toNat = n) : (t559 k p).toNat = if k = 1 then 0 else if n ≤ 1 then (if n = 1 ∧ k = 14 then 2 else if k = 6 then 1 else 0) else if k = 7 then 3 else 2 := by
  have lt : (p < 2) = (n ≤ 1) := by rw [UInt64.lt_iff_toNat_lt, h]; simp; omega
  unfold t559; simp only [beq_iff_eq, nat_eq h, lt]
  by_cases c : k = 1; · simp [c]
  rw [ite_eq_right c, ite_eq_right c]
  have z1 : (1 : UInt64).toNat = 1 := rfl
  rw [z1]
  by_cases n1 : n ≤ 1
  · rw [ite_eq_left n1, ite_eq_left n1]
    by_cases n2 : n = 1
    · subst n2; simp; split <;> (try split) <;> rfl
    · simp [n2]; split <;> rfl
  · rw [ite_eq_right n1, ite_eq_right n1]; split <;> rfl

theorem t558_ok (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L : List W) (i b g p l q : UInt64) (s : St), TokIn t e i L → Rep s b g p l q → s.d + L.length < 16777216 →
    (t558 n t e i b g p l q == 1) = true → chk s L = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [t558] at h
  | n + 1, [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, a :: L, i, b, g, p, l, q, s, h, r, hd, hne => by
    simp only [List.length_cons] at hd
    have o := fun (c : UInt64) (h1 : c ≠ 5) (h2 : c ≠ 14) => (by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact h.one T c h1 h2 : (a == [c]) = (bget t i == c))
    have op := fun (c : UInt64) (h1 : c ≠ 5) (h2 : c ≠ 14) => propext (h.one T c h1 h2)
    have nm : isNm a = (bget t i == 14) := by rw [Bool.eq_iff_iff, beq_iff_eq]; exact isNm_iff h
    have nmp := propext (isNm_iff h)
    have fn := isFn T h
    have hm : (t2 t i (t0 t i) = 1) = (a = MATCH) := by rw [t2_eq t i _ T h.2.1 h.2.2.1, ← h.2.2.2.1]; by_cases c : a = MATCH <;> simp [c]
    have m14 : a = MATCH → bget t i = 14 := by rintro rfl; have := h.head; simpa [MATCH] using this.symm
    have fn14 : (OpSpec.fn a).isSome = true → bget t i = 14 := fun x => by
      unfold OpSpec.fn OpSpec.fns at x
      simp only [Option.isSome_map, List.find?_cons, List.find?_nil] at x
      have hh := h.head
      split at x
      · rename_i e; rw [← beq_iff_eq.1 e] at hh; simpa [OpSpec.ident] using hh.symm
      · split at x
        · rename_i e; rw [← beq_iff_eq.1 e] at hh; simpa [OpSpec.ident] using hh.symm
        · cases x
    rw [t558, ite_eq_left h.lt] at hne; dsimp only at hne
    obtain ⟨c1, hne⟩ := no_if hne
    obtain ⟨c2, hne⟩ := no_if hne
    obtain ⟨c3, hne⟩ := no_if hne
    have q0 : (q = 0) = (s.e = false) := by rw [nat_eq r.q]; cases s.e <;> simp
    have q1 : (q = 1) = (s.e = true ∧ s.d = 0) := by rw [nat_eq r.q]; cases s.e <;> simp
    have tt : tst s a = true := by
      have bb : s.b = (b == 1) := r.b.symm
      have w1 : bget t i ≠ 67 := by intro x; rw [x] at c1; exact c1 (by rfl)
      have w2 : (b == 1 && (bget t i == 14 || bget t i == 113)) = false := by
        rw [Bool.eq_false_iff]; intro x
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at x
        obtain ⟨x1, x2 | x2⟩ := x <;> (rw [x1, x2] at c1; exact c1 (by rfl))
      have w3 : (OpSpec.fn a).isSome = false := by
        rw [Bool.eq_false_iff]; intro x
        have x14 := fn14 x; have y := fn.2 x
        rw [x14] at c1
        by_cases b1 : (b == 1) = true
        · exact c1 (by simp [b1, k1])
        · exact c1 (by simpa [b1] using y)
      have e3 : (g == 3) = (s.g == 3) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, nat_eq r.g]; rfl
      have e4 : (p == 3) = (s.p == 3) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, nat_eq r.p]; rfl
      have e5 : (l == 5) = (s.l == 5) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, nat_eq r.l]; rfl
      rw [e3, e4, e5] at c2
      have w4 : (s.g == 3 && bget t i == 18) = false := by
        rw [Bool.eq_false_iff]; intro x; simp only [Bool.and_eq_true] at x; rw [beq_iff_eq.1 x.2, x.1] at c2; exact c2 (by rfl)
      have w5 : (s.p == 3 && bget t i == 17) = false := by
        rw [Bool.eq_false_iff]; intro x; simp only [Bool.and_eq_true] at x; rw [beq_iff_eq.1 x.2, x.1] at c2; exact c2 (by rfl)
      have w6 : (s.l == 5 && bget t i == 15) = false := by
        rw [Bool.eq_false_iff]; intro x; simp only [Bool.and_eq_true] at x; rw [beq_iff_eq.1 x.2, x.1] at c2; exact c2 (by rfl)
      have lt : LT.contains a = true → (t557 (bget t i) == 1) = true := fun x => by
        unfold LT at x; simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at x
        simp only [op 20 (by decide) (by decide), op 60 (by decide) (by decide), op 61 (by decide) (by decide), op 62 (by decide) (by decide), op 77 (by decide) (by decide), op 78 (by decide) (by decide),
          op 79 (by decide) (by decide), op 83 (by decide) (by decide)] at x
        rcases x with x | x | x | x | x | x | x | x <;> (rw [x]; rfl)
      have w7 : (s.e && ((s.d == 0 && LT.contains a) || (s.d != 0 && a == [2]) || a == [1])) = false := by
        rw [Bool.eq_false_iff]; intro x
        rw [o 2 (by decide) (by decide), o 1 (by decide) (by decide)] at x
        simp only [Bool.and_eq_true, Bool.or_eq_true] at x
        obtain ⟨x1, x2⟩ := x
        have q0' : ¬ (q == 0) = true := by rw [beq_iff_eq, q0, x1]; simp
        rw [ite_eq_right q0'] at c3
        by_cases k1' : (bget t i == 1) = true
        · rw [ite_eq_left k1'] at c3; exact c3 (by rfl)
        rw [ite_eq_right k1'] at c3
        rcases x2 with (⟨x2, x3⟩ | ⟨x2, x3⟩) | x2
        · have : (q == 1) = true := by rw [beq_iff_eq, q1]; exact ⟨x1, beq_iff_eq.1 x2⟩
          rw [ite_eq_left this] at c3; exact c3 (lt x3)
        · have : ¬ (q == 1) = true := by rw [beq_iff_eq, q1]; rintro ⟨-, y⟩; rw [y] at x2; cases x2
          rw [ite_eq_right this, ite_eq_left x3] at c3; exact c3 (by rfl)
        · exact k1' x2
      unfold tst
      rw [nm, o 67 (by decide) (by decide) |> fun h => (by rw [bne, h] : (a != [67]) = !(bget t i == 67)), o 113 (by decide) (by decide), o 18 (by decide) (by decide), o 17 (by decide) (by decide), o 15 (by decide) (by decide), w3, bb, w2, w4, w5, w6, w7]
      simpa using w1
    have rr : Rep (nxt s a) (if (bget t i == 8) = true then k1 else if (bget t i == 17) = true then k1 else if (bget t i == 16) = true then 1 else if (bget t i == 6) = true then b else 0) (t555 (bget t i) g)
        (t559 (bget t i) p) (t554 (bget t i) l) (t556 t i (t0 t i) (bget t i) l q) := by
      constructor
      · unfold nxt; dsimp only
        rw [o 8 (by decide) (by decide), o 17 (by decide) (by decide), o 16 (by decide) (by decide), o 6 (by decide) (by decide), ← r.b]
        by_cases x8 : bget t i = 8; · simp [x8, k1]
        by_cases x17 : bget t i = 17; · simp [x17, k1]
        by_cases x16 : bget t i = 16; · simp [x16]
        by_cases x6 : bget t i = 6 <;> simp [x8, x17, x16, x6]
      · rw [g_step r.g]; unfold nxt; dsimp only; simp only [op 1 (by decide) (by decide), op 6 (by decide) (by decide)]
      · rw [p_step r.p]; unfold nxt; dsimp only; simp only [op 1 (by decide) (by decide), op 6 (by decide) (by decide), op 7 (by decide) (by decide), nmp]
      · rw [l_step r.l]; unfold nxt; dsimp only; simp only [op 2 (by decide) (by decide), op 6 (by decide) (by decide), op 15 (by decide) (by decide), nmp]
      · rw [t556]; unfold nxt; dsimp only
        simp only [op 1 (by decide) (by decide), op 2 (by decide) (by decide), op 9 (by decide) (by decide)]
        by_cases x1 : bget t i = 1; · simp [x1]
        by_cases x2 : bget t i = 2; · simp [x2]
        rw [ite_eq_right (by simpa using x1), ite_eq_right (by simpa using x2), ite_eq_right (c := bget t i = 1 ∨ bget t i = 2) (by simp [x1, x2])]
        have l6 : ((if (l == 6) = true then bget t i else 0) == 9) = true ↔ (s.l = 6 ∧ bget t i = 9) := by
          have y0 : (l == 6) = true ↔ s.l = 6 := by rw [beq_iff_eq, nat_eq r.l]; rfl
          by_cases y : s.l = 6
          · rw [ite_eq_left (y0.2 y), beq_iff_eq]; simp [y]
          · rw [ite_eq_right (mt y0.1 y)]; simp [y]
        by_cases x3 : s.l = 6 ∧ bget t i = 9
        · rw [ite_eq_left (l6.2 x3), ite_eq_left x3, ite_eq_left x3]; rfl
        rw [ite_eq_right (mt l6.1 x3), ite_eq_right x3, ite_eq_right x3]
        by_cases e0 : s.e = false
        · rw [ite_eq_left (by rw [beq_iff_eq, q0]; exact e0), e0]; rfl
        have e1 : s.e = true := by simpa using e0
        rw [ite_eq_right (by rw [beq_iff_eq, q0]; exact e0), e1]
        have en : ENDE.contains a = true ↔ ((if (bget t i == 13) = true then k1 else if (bget t i == 7) = true then k1 else if (bget t i == 32) = true then k1 else if (bget t i == 72) = true then k1 else if (bget t i == 73) = true then k1
            else if (bget t i == 64) = true then k1 else if (bget t i == 65) = true then k1 else if (bget t i == 14) = true then t2 t i (t0 t i) else 0) == 1) = true := by
          unfold ENDE; simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
          rw [op 13 (by decide) (by decide), op 7 (by decide) (by decide), op 32 (by decide) (by decide), op 72 (by decide) (by decide), op 73 (by decide) (by decide), op 64 (by decide) (by decide), op 65 (by decide) (by decide), ← hm]
          have m14' : t2 t i (t0 t i) = 1 → bget t i = 14 := fun x => m14 (hm ▸ x)
          generalize t2 t i (t0 t i) = m at m14'
          by_cases y1 : bget t i = 13; · simp [y1, k1]
          by_cases y2 : bget t i = 7; · simp [y2, k1]
          by_cases y3 : bget t i = 32; · simp [y3, k1]
          by_cases y4 : bget t i = 72; · simp [y4, k1]
          by_cases y5 : bget t i = 73; · simp [y5, k1]
          by_cases y6 : bget t i = 64; · simp [y6, k1]
          by_cases y7 : bget t i = 65; · simp [y7, k1]
          by_cases y8 : bget t i = 14
          · simp [y8]
          · simp [y1, y2, y3, y4, y5, y6, y7, y8]; exact fun x => y8 (m14' x)
        have step : (t502 (bget t i) (q - 1) + 1).toNat = dep a s.d + 1 := by
          have qn := r.q; rw [e1, ite_eq_left rfl] at qn
          have qm : (q - 1).toNat = s.d := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), qn]; rfl
          have d1 := t502_eq T h (d := q - 1) (by omega)
          rw [qm] at d1
          have d2 := dep_le a s.d
          rw [UInt64.toNat_add, d1]; simp; omega
        by_cases d0 : s.d = 0
        · rw [ite_eq_left (c := (q == 1) = true) (by rw [beq_iff_eq, q1]; exact ⟨e1, d0⟩)]
          by_cases z : ENDE.contains a = true
          · rw [ite_eq_left (en.1 z), z, d0]; rfl
          · rw [ite_eq_right (mt en.2 z), step, Bool.eq_false_iff.2 z, Bool.and_false]; rfl
        · rw [ite_eq_right (c := (q == 1) = true) (by rw [beq_iff_eq, q1]; exact fun x => d0 x.2), ite_eq_right (by decide), step, show (s.d == 0) = false by simpa using d0]; rfl
    simp only [chk, Bool.and_eq_true]
    refine ⟨tt, t558_ok T n L _ _ _ _ _ _ _ h.2.2.2.2 rr ?_ hne⟩
    unfold nxt; dsimp only
    have := dep_le a s.d
    split <;> (try split) <;> omega

/-- **no small form: the text stays as it is** -/
theorem t558_sound (T : t.length < 16777216) {L : List W} (hL : Tks L) (ht : L.flatten = t) (h : (t558 16777216 t (bsize t) 0 0 0 0 0 0 == 1) = true) : sml t = some t := by
  subst ht
  have hi := tokIn_all hL T (e := bsize L.flatten) (szN (by omega))
  have hl := len_lt T hi (by rw [szN (by omega)]; exact Nat.le_refl _)
  exact sml_chk hL (s := s0) (by simp [Inv, s0]) (t558_ok T _ L 0 0 0 0 0 0 s0 hi ⟨rfl, rfl, rfl, rfl, rfl⟩ (by simpa [s0] using hl) h)
end SmlSpec
