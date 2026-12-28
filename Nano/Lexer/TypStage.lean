/- Nano/Lexer/TypStage: the types stage (`t254` to `t257`, `t259`, `t255`) against `TypSpec.tyDs`. -/
import Nano.Lexer.TypAll
namespace TypSound
open C DsSpec TypSpec
variable {t : Buf}

theorem ite01 {c : Prop} [Decidable c] : ((if c then (1 : UInt64) else 0) = 1) ↔ c := by by_cases h : c <;> simp [h]
/-- the token at `i` -/
theorem tok_at (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) :
    (t0 t i = 0 ∧ splitTok (t.drop i.toNat) = none) ∨ (t0 t i ≠ 0 ∧ i.toNat < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧
      splitTok (t.drop i.toNat) = some (slice t i.toNat (t0 t i).toNat, t.drop (t0 t i).toNat) ∧ (slice t i.toNat (t0 t i).toNat).head? = some (bget t i)) := by
  by_cases h0 : t0 t i = 0
  · exact .inl ⟨h0, t0_none t i L hi h0⟩
  · obtain ⟨a1, a2, a3⟩ := t0_sound t i L hi h0
    refine .inr ⟨h0, a1, a2, a3, ?_⟩
    rw [splitTok_head a3, drop_cons' hi, ← BufL.bget_eq_getD]; rfl
theorem name_tok (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) (h14 : bget t i = 14) (h0 : t0 t i ≠ 0) :
    (i + 1).toNat = i.toNat + 1 ∧ ∃ m, slice t i.toNat (t0 t i).toNat = 14 :: m ∧ identTok (t.drop (i + 1).toNat) = some (m, t.drop (t0 t i).toNat) := by
  obtain ⟨a1, a2, a3⟩ := t0_sound t i L hi h0
  have e1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
  rw [drop_cons' hi, ← BufL.bget_eq_getD, h14] at a3
  simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at a3
  obtain ⟨m, r, b1, b2, b3⟩ := a3
  exact ⟨e1, m, b2.symm, by rw [e1, b1, b3]⟩
theorem lt_size (L : t.length < 16777216) (i : UInt64) : i < bsize t ↔ i.toNat < t.length := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]

theorem t254_ok (L : t.length < 16777216) : ∀ (n F : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < F → (t254 n t i = 1 ↔ noTy F (t.drop i.toNat) = true)
  | 0, _, _, h, _ => by omega
  | _ + 1, 0, _, _, h => by omega
  | n + 1, F + 1, i, h1, h2 => by
    simp only [t254, lt_size L, beq_iff_eq]
    by_cases hi : i.toNat < t.length
    rotate_left
    · rw [List.drop_eq_nil_of_le (by omega)]; simp only [hi, ite_false, noTy]
    have D := drop_cons' hi
    have N : noTy (F + 1) (t.drop i.toNat) = match splitTok (t.drop i.toNat) with
        | none => false
        | some (a, r) => !(decide (99 < a.headD 0) || (a.head? == some 14 && (pieces a.tail).length != 1)) && noTy F r := by rw [D]; rfl
    rw [N]
    simp only [hi, ite_true]
    rcases tok_at L hi with ⟨h0, s⟩ | ⟨h0, a1, a2, s, hd⟩
    · simp [h0, s]
    · simp only [h0, ite_false, s]
      have IH := t254_ok L n F (t0 t i) (by omega) (by omega)
      have hd' : (slice t i.toNat (t0 t i).toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, hd]; rfl
      rw [hd', hd]
      by_cases h81 : 99 < bget t i
      · simp [h81]
      · by_cases h14 : bget t i = 14
        · obtain ⟨e1, m, em, im⟩ := name_tok L hi h14 h0
          have T := t201_ok L 16777216 (i + 1) m _ (by omega) im
          rw [em]; simp only [h81, h14, ite_false, ite_true, T, List.tail_cons]
          by_cases p1 : (pieces m).length = 1
          · simp [p1, IH]
          · simp [p1]
        · simp only [h81, h14, ite_false, ite_true]
          rw [IH]; simp [h14]

/-- the words that `t256` looks for: a name of `m - 2` words that starts with `@` and ends with `x` -/
def Mark (m x : UInt64) (w : W) : Prop := (m = 4 ∧ x = 64 ∧ w = UID) ∨ (m = 6 ∧ x = 98 ∧ w = BID) ∨ (m = 6 ∧ x = 108 ∧ w = LID)
/-- the test of `t256` at a token -/
theorem mark_ok (L : t.length < 16777216) {m x : UInt64} {w : W} (hw : Mark m x w) {i : UInt64} (hi : i.toNat < t.length) (h0 : t0 t i ≠ 0) (a1 : i.toNat < (t0 t i).toNat)
    (a2 : (t0 t i).toNat ≤ t.length) (hd : (slice t i.toNat (t0 t i).toNat).head? = some (bget t i)) :
    (if t0 t i = i + m then (if bget t i = 14 then (if bget t (i + 2) = 64 then bget t (i + m - 2) else 0) else 0) else 0) = x ↔ slice t i.toNat (t0 t i).toNat = w := by
  have i4 : (i + 4).toNat = i.toNat + 4 := by rw [toU (by simp; omega)]; rfl
  have i6 : (i + 6).toNat = i.toNat + 6 := by rw [toU (by simp; omega)]; rfl
  have i2 : (i + 2).toNat = i.toNat + 2 := by rw [toU (by simp; omega)]; rfl
  have m4 : i + 4 - 2 = i + 2 := by
    apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, i4]; simp), i4, i2]; simp
  have m6 : i + 6 - 2 = i + 4 := by
    apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, i6]; simp), i6, i4]; simp
  have sl := slice_len (t := t) (Nat.le_of_lt a1) a2
  have g : ∀ k, i.toNat + k < (t0 t i).toNat → (slice t i.toNat (t0 t i).toNat).getD k 0 = t.getD (i.toNat + k) 0 := by
    intro k hk
    simp only [slice, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  -- what a name token of 4 or 6 words is
  have nm : bget t i = 14 → ∃ m', slice t i.toNat (t0 t i).toNat = 14 :: m' ∧ ∃ r, identTok (t.drop (i + 1).toNat) = some (m', r) := fun h14 => by
    obtain ⟨e1, m', em, im⟩ := name_tok L hi h14 h0; exact ⟨m', em, _, im⟩
  constructor
  · intro h
    have x0 : x ≠ 0 := by rcases hw with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> decide
    by_cases jm : t0 t i = i + m
    rotate_left
    · rw [ite_eq_right jm] at h; exact absurd h.symm x0
    by_cases h14 : bget t i = 14
    rotate_left
    · rw [ite_eq_left jm, ite_eq_right h14] at h; exact absurd h.symm x0
    by_cases h64 : bget t (i + 2) = 64
    rotate_left
    · rw [ite_eq_left jm, ite_eq_left h14, ite_eq_right h64] at h; exact absurd h.symm x0
    rw [ite_eq_left jm, ite_eq_left h14, ite_eq_left h64] at h
    obtain ⟨m', em, r, im⟩ := nm h14
    have jn := congrArg UInt64.toNat jm
    rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [i4] at jn
      rw [BufL.bget_eq_getD, i2, ← g 2 (by omega), em] at h64
      rw [em] at sl ⊢
      simp only [List.length_cons, jn] at sl
      rcases ident_cases im with ⟨rfl, _⟩ | ⟨b, l', m1, _, rfl, h3⟩
      · simp at sl
      rcases ident_cases h3 with ⟨rfl, _⟩ | ⟨b2, l2, m2, _, rfl, h4⟩
      · simp at h64; rw [h64]; rfl
      · have := List.length_pos_iff.2 (ident_ne h4); simp at sl
    all_goals
      rw [i6] at jn; rw [m6] at h
      rw [BufL.bget_eq_getD, i2, ← g 2 (by omega), em] at h64
      rw [BufL.bget_eq_getD, i4, ← g 4 (by omega), em] at h
      rw [em] at sl ⊢
      simp only [List.length_cons, jn] at sl
      rcases ident_cases im with ⟨rfl, _⟩ | ⟨b, l', m1, _, rfl, h3⟩
      · simp at sl
      rcases ident_cases h3 with ⟨rfl, _⟩ | ⟨b2, l2, m2, _, rfl, h4⟩
      · simp at sl
      rcases ident_cases h4 with ⟨rfl, _⟩ | ⟨b3, l3, m3, _, rfl, h5⟩
      · simp at h64 h; rw [h64, h]; rfl
      · have := List.length_pos_iff.2 (ident_ne h5); simp at sl
  · intro h
    rw [h] at sl g hd
    rcases hw with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have jn : (t0 t i).toNat = i.toNat + 4 := by simp [UID, AscSpec.IDN] at sl; omega
      have h14 : bget t i = 14 := by simp [UID, AscSpec.IDN] at hd; exact hd.symm
      have h64 : bget t (i + 2) = 64 := by rw [BufL.bget_eq_getD, i2, ← g 2 (by omega)]; rfl
      rw [ite_eq_left (UInt64.toNat_inj.1 (by omega)), ite_eq_left h14, ite_eq_left h64, m4, h64]
    all_goals
      have jn : (t0 t i).toNat = i.toNat + 6 := by simp [BID, LID] at sl; omega
      have h14 : bget t i = 14 := by simp [BID, LID] at hd; exact hd.symm
      have h64 : bget t (i + 2) = 64 := by rw [BufL.bget_eq_getD, i2, ← g 2 (by omega)]; rfl
      rw [ite_eq_left (UInt64.toNat_inj.1 (by omega)), ite_eq_left h14, ite_eq_left h64, m6, BufL.bget_eq_getD, i4, ← g 4 (by omega)]; rfl
theorem t256_ok (L : t.length < 16777216) {m x : UInt64} {w : W} (hw : Mark m x w) : ∀ (n F : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < F →
    (t256 n t i m x = 1 ↔ occurs w F (t.drop i.toNat) = true)
  | 0, _, _, h, _ => by omega
  | _ + 1, 0, _, _, h => by omega
  | n + 1, F + 1, i, h1, h2 => by
    simp only [t256, lt_size L, beq_iff_eq, occurs]
    by_cases hi : i.toNat < t.length
    rotate_left
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [hi, splitTok]
    simp only [hi, ite_true]
    rcases tok_at L hi with ⟨h0, s⟩ | ⟨h0, a1, a2, s, hd⟩
    · simp [h0, s]
    · simp only [h0, ite_false, s]
      have IH := t256_ok L hw n F (t0 t i) (by omega) (by omega)
      have K := mark_ok L hw hi h0 a1 a2 hd
      by_cases k : slice t i.toNat (t0 t i).toNat = w
      · simp only [K.2 k, ite_true, k]; simp
      · simp only [mt K.1 k, ite_false, IH]
        simp [k]
theorem occ_ok (L : t.length < 16777216) {m x : UInt64} {w : W} (hw : Mark m x w) : t256 16777216 t 0 m x = 1 ↔ occurs w (t.length + 1) t = true := by
  have := t256_ok L hw 16777216 (t.length + 1) 0 (by simp; omega) (by simp)
  rwa [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at this

theorem copy_all (L : t.length < 16777216) (o : W) : t6 16777216 t 0 (bsize t) o = o ++ t := by
  exact t6_any 16777216 0 (bsize t) o t ⟨[], [], by simp, rfl⟩ (by rw [size_nat (by omega)]; simp) L (by omega)
theorem t259_eq (g : UInt64) : t259 g = [g, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0,
    0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27] := by
  simp only [t259, t260, t26, bpush, bnew, List.nil_append, List.cons_append]
  congr 1
theorem world0 (t : Buf) (g : UInt64) : World t [] [] (t259 g) := by
  rw [t259_eq]
  exact ⟨⟨[], [], by simp; rfl, rfl⟩, fun h => absurd rfl h, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
theorem scope0 (t : Buf) (u : Buf) : Scope t [] [] [] u 0 [] := ⟨[], [], .nil, .nil, fun n => ⟨by simp, by simp [codeOf]⟩, by simp [Kds]⟩

/-! ### a program with `Option` -/
theorem t390_ok {b : Buf} (hb : b.length < 100) : ∀ (n : Nat) (i : UInt64), b.length - i.toNat < n → i.toNat ≤ b.length → (t390 n t b i i = 1 ↔ ∀ k, i.toNat ≤ k → k < b.length → t.getD k 0 = b.getD k 0)
  | 0, _, h, _ => by omega
  | n + 1, i, h, hi => by
    have lt : i < bsize b ↔ i.toNat < b.length := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]
    simp only [t390, lt, beq_iff_eq]
    by_cases hl : i.toNat < b.length
    · have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
      have IH := t390_ok hb n (i + 1) (by omega) (by omega)
      rw [ite_eq_left hl, BufL.bget_eq_getD, BufL.bget_eq_getD]
      by_cases e : t.getD i.toNat 0 = b.getD i.toNat 0
      · rw [ite_eq_left e, IH]
        constructor
        · intro H k h1 h2
          by_cases ek : k = i.toNat
          · rw [ek, e]
          · exact H k (by omega) h2
        · intro H k h1 h2; exact H k (by omega) h2
      · rw [ite_eq_right e]; exact iff_of_false (by decide) fun H => e (H _ (Nat.le_refl _) hl)
    · rw [ite_eq_right hl]; exact iff_of_true rfl fun k h1 h2 => by omega
theorem opt_at : t390 16777216 t t366 0 0 = 1 ↔ DotSpec.OPT.isPrefixOf t = true := by
  have l : DotSpec.OPT.length = 50 := by decide
  rw [show t366 = DotSpec.OPT by decide, t390_ok (by omega) _ _ (by rw [l]; decide) (by simp), List.isPrefixOf_iff_prefix]
  constructor
  · intro H
    have lt : 49 < t.length := by
      rcases Nat.lt_or_ge 49 t.length with h | h
      · exact h
      · have := H 49 (by simp) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at this; exact absurd this (by decide)
    refine List.prefix_iff_eq_take.2 (List.ext_getElem (by rw [List.length_take]; omega) fun k h1 h2 => ?_)
    have := H k (by simp) h1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem h1] at this
    simpa using this.symm
  · rintro ⟨r, rfl⟩ k - h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem optTxt (r : W) : OptTxt (0 :: (DotSpec.OPT ++ r)) := by
  refine ⟨⟨_, _, rfl, rfl, by decide⟩, ⟨_, _, rfl, rfl, by decide⟩, ⟨_, _, rfl, rfl, by decide⟩, ⟨_, _, rfl, rfl, by decide⟩⟩
/-- the declarations of the text `t` -/
theorem decl_ok (ht : Txt (0 :: t)) {g : UInt64} (hg : g = t390 16777216 t t366 0 0) :
    let u := t259 g
    let u1 := if g == 1 then t388 (0 :: t) 0 10 u else u
    let h := if g == 1 then bsize u1 - 13 else 0
    let i := if g == 1 then k1 + 50 else 1
    let o := t253 16777216 (0 :: t) h i u1 (if g == 1 then t387 (0 :: t) u1 h i bnew else bnew)
    let s0 := if DotSpec.OPT.isPrefixOf t then [mkO [] 1] else []
    let r := if DotSpec.OPT.isPrefixOf t then t.drop DotSpec.OPT.length else t
    o = [] ∨ (top (r.length + 1) s0 [] r).map ((if s0 = [] then [] else tdef s0 4 r) ++ ·) = some o ∧ o.length ≤ 34359738368 * (t.length + 1) + 67108864 := by
  have L := ht.1
  simp only [List.length_cons] at L
  have l9 : ∀ g, (t259 g).length = 47 := fun g => by rw [t259_eq]; rfl
  simp only [beq_iff_eq]
  have G : g = 1 ↔ DotSpec.OPT.isPrefixOf t = true := by rw [hg]; exact opt_at
  by_cases g1 : g = 1
  · -- with `Option`
    simp only [g1, ite_true, G.1 g1]
    obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 (G.1 g1)
    have lO : DotSpec.OPT.length = 50 := by decide
    rw [List.length_append, lO] at L
    have dr : (0 :: (DotSpec.OPT ++ r) : W).drop (k1 + 50).toNat = r := rfl
    have lz : (0 :: (DotSpec.OPT ++ r) : W).length = r.length + 51 := by simp only [List.length_cons, List.length_append, lO]; omega
    have k5 : (k1 + 50).toNat = 51 := rfl
    rw [List.drop_left]
    simp only [show ([mkO [] 1] : List S) ≠ [] by simp, ite_false]
    have b0 : bget (t259 1) 0 = 1 := by rw [t259_eq]; rfl
    obtain ⟨T1, T2, T3⟩ := t388_ok (P := []) (ss := []) (ds := []) (u := t259 1) (h := 0) (cp := 10) (cn := 1) ht (optTxt r) (world0 _ 1) (.inl (.inl ⟨rfl, rfl⟩)) (scope0 _ _) rfl (by rw [l9]; decide) (by rw [l9]; decide) (.inl ⟨rfl, rfl⟩) (fun _ => b0)
    generalize t388 (0 :: (DotSpec.OPT ++ r)) 0 10 (t259 1) = u1 at *
    rw [l9] at T2
    have s1 : (bsize u1).toNat = u1.length := size_nat (by omega)
    have q1 : u1.length ≤ 16777216 → (bsize u1 - 13).toNat < 33554432 := fun _ => by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, s1]; simp; omega), s1]; omega
    have T := t253_ok ht 16777216 (r.length + 1) [mkO [] 1] [] (bsize u1 - 13) (k1 + 50) u1 (t387 (0 :: (DotSpec.OPT ++ r)) u1 (bsize u1 - 13) (k1 + 50) bnew)
      ⟨by omega, T1, fun sm => ⟨_, (T3 sm).1, (T3 sm).2, q1 sm, fun h => absurd h (by simp)⟩⟩ (fun _ => ⟨optTxt r, by rw [show codeOf [mkO [] 1] DotSpec.ON = some 4 from rfl]; simp⟩) (by omega) (by omega)
    rw [dr] at T
    by_cases sm : u1.length ≤ 16777216
    · rcases T with Z | ⟨w, f1, f2, f3⟩
      · exact .inl Z
      right
      obtain ⟨W1, S1⟩ := T3 sm
      have I := t387_ok ht (by omega) W1 (c := 4) (cp := bsize u1 - 13) (.inr ⟨by omega, rfl⟩) (by omega) S1 (q1 sm) (k1 + 50) bnew
      rw [dr] at I
      have dl := tdef_len (W1.small ht.1) 4 r
      rw [f2, I, f1]
      refine ⟨by simp [bnew], ?_⟩
      simp only [List.nil_append, bnew] at dl ⊢
      rw [List.length_append, List.length_append, lO]; omega
    · by_cases r0 : r = []
      · subst r0
        rw [t387_end ht.1 (by rw [lz, k5]; simp)] at T ⊢
        rcases T with Z | ⟨w, f1, f2, f3⟩
        · exact .inl Z
        · right; rw [f2, f1, tdef_nil]; refine ⟨by simp [bnew], ?_⟩
          have := Nat.mul_le_mul_left 34359738368 (show (0 :: (DotSpec.OPT ++ []) : W).length - (k1 + 50).toNat ≤ (DotSpec.OPT ++ []).length + 1 by rw [List.length_cons]; exact Nat.sub_le _ _)
          have e : (bnew ++ w : Buf).length = w.length := rfl
          rw [e]; exact Nat.le_trans f3 (Nat.le_trans this (Nat.le_add_right _ _))
      · left
        have := List.length_pos_iff.2 r0
        obtain ⟨F, hF⟩ : ∃ F : Nat, 16777216 = F + 1 := ⟨16777215, rfl⟩
        rw [hF, t253_eq]
        have kt : k1 + 50 < bsize (0 :: (DotSpec.OPT ++ r) : Buf) := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]; omega
        rw [ite_eq_right (by decide), ite_eq_left kt]
        by_cases hz : newC (0 :: (DotSpec.OPT ++ r)) u1 (bsize u1 - 13) (k1 + 50) = 0
        · rw [ite_eq_left (by simp [hz])]; rfl
        · exact absurd (newC_ok (ss := []) (P := []) (ds := []) ht (by omega) T1 (fun h => absurd h sm) hz).1 sm
  · have g2 : ¬ DotSpec.OPT.isPrefixOf t = true := mt G.2 g1
    simp only [g1, ite_false, Bool.eq_false_iff.2 g2, Bool.false_eq_true]
    have b0 : bget (t259 g) 0 = 0 := by
      have : g = 0 := by
        rw [hg] at g1 ⊢
        have : ∀ n i, t390 n t t366 i i = 0 ∨ t390 n t t366 i i = 1 := by
          intro n; induction n with
          | zero => intro i; exact .inl rfl
          | succ n ih => intro i; simp only [t390]; split
                         · split
                           · exact ih _
                           · exact .inl rfl
                         · exact .inr rfl
        exact (this _ _).resolve_right g1
      rw [t259_eq, this]; rfl
    have T := t253_ok ht 16777216 (t.length + 1) [] [] 0 1 (t259 g) bnew ⟨by rw [l9]; decide, by rw [l9]; decide, fun _ => ⟨[], world0 _ g, scope0 _ _, by decide, fun _ => b0⟩⟩ (fun h => by cases h) (by simp) (by simp)
    rw [show (0 :: t : W).drop (1 : UInt64).toNat = t from rfl] at T
    rcases T with Z | ⟨w, f1, f2, f3⟩
    · exact .inl Z
    · right; rw [f2, f1]; exact ⟨rfl, by simp only [List.length_cons] at f3; simp only [List.nil_append, bnew]; omega⟩

/-- copying stops when the fuel is gone -/
theorem t6_full : ∀ (n : Nat) (a b : UInt64) (o : W), a.toNat + n ≤ b.toNat → (t6 n t a b o).length = o.length + n
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, o, h => by
    have lt : a < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    have e : (a + 1).toNat = a.toNat + 1 := by have := b.toNat_lt; rw [toU (by simp; omega)]; rfl
    simp only [t6, lt, ite_true]
    rw [t6_full n (a + 1) b _ (by omega)]; simp [bpush]; omega

/-- the defs of `@`, `@b`, `@l` that are used -/
def pre3 (a b c : Bool) : W := (if a then AscSpec.IDDEF else []) ++ (if b then BDEF else []) ++ (if c then LDEF else [])
theorem t277_ok {x y z : UInt64} {a b c : Bool} (h1 : x = 1 ↔ a = true) (h2 : y = 1 ↔ b = true) (h3 : z = 1 ↔ c = true) : t277 x y z bnew = pre3 a b c := by
  have u0 : t136 bnew = AscSpec.IDDEF := by decide
  simp only [t277, beq_iff_eq, h1, h2, h3, u0, pre3]
  cases a <;> cases b <;> cases c <;> decide
theorem pre3_len (a b c : Bool) : (pre3 a b c).length ≤ 100 := by revert a b c; decide

/-- **the types stage**: it does what its rules say, or gives nothing.  `t` has only bytes: names have byte characters -/
theorem t255_ok (L : t.length < 16777216) (hb : ∀ w ∈ t, w.toNat < 256) : t255 t = [] ∨ tyDs t = some (t255 t) := by
  have N := t254_ok L 16777216 (t.length + 1) 0 (by simp; omega) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at N
  have st : (bsize t).toNat = t.length := size_nat (by omega)
  have E : t255 t = if t254 16777216 t 0 == 1 then t else
      let z := t6 16777216 t 0 (bsize t) (t26 bnew 0)
      let g := t390 16777216 t t366 0 0
      let u := t259 g
      let u1 := if g == 1 then t388 z 0 10 u else u
      let h := if g == 1 then bsize u1 - 13 else 0
      let i := if g == 1 then k1 + 50 else 1
      let o := t253 16777216 z h i u1 (if g == 1 then t387 z u1 h i bnew else bnew)
      let r := t6 16777216 o 0 (bsize o) (t277 (if t256 16777216 t 0 4 64 == 1 then 0 else t256 16777216 o 0 4 64) (t256 16777216 o 0 6 98) (t256 16777216 o 0 6 108) bnew)
      if (if bsize t < 16777215 then bsize r else 16777216) < 16777216 then r else bnew := rfl
  rw [E]
  by_cases h : t254 16777216 t 0 = 1
  · rw [ite_eq_left (by simp [h])]
    exact .inr (by simp only [tyDs, N.1 h, ite_true])
  rw [ite_eq_right (by simp [h])]
  have N0 : noTy (t.length + 1) t = false := by rw [← Bool.not_eq_true]; exact fun h' => h (N.2 h')
  rw [copy_all L (t26 bnew 0)]
  by_cases big : bsize t < 16777215
  rotate_left
  · simp only [big, ite_false]; exact .inl rfl
  have small : t.length + 1 < 16777216 := by rw [UInt64.lt_iff_toNat_lt, st] at big; simp at big; omega
  have ez : (t26 bnew 0 ++ t : Buf) = 0 :: t := by simp [bpush, bnew]
  rw [ez]
  have ht : Txt (0 :: t) := ⟨by simp; omega, fun w hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · decide
    · exact hb w hw, rfl⟩
  have T := decl_ok ht rfl
  dsimp only at T ⊢
  generalize ho : t253 16777216 (0 :: t) _ _ _ _ = o at T ⊢
  simp only [big, ite_true]
  have M1 : Mark 4 64 UID := .inl ⟨rfl, rfl, rfl⟩
  have M2 : Mark 6 98 BID := .inr (.inl ⟨rfl, rfl, rfl⟩)
  have M3 : Mark 6 108 LID := .inr (.inr ⟨rfl, rfl, rfl⟩)
  rcases T with rfl | ⟨w1, w3⟩
  · left
    have no : ∀ {m x : UInt64} {w : W}, Mark m x w → ¬ t256 16777216 ([] : Buf) 0 m x = 1 := fun hw h => by
      have := (occ_ok (t := []) (by simp) hw).1 h; simp [occurs, splitTok] at this
    have a1 : ¬ (if t256 16777216 t 0 4 64 == 1 then 0 else t256 16777216 ([] : Buf) 0 4 64) = 1 := by split <;> simp [no M1]
    rw [t277_ok (a := false) (b := false) (c := false) (by simpa using a1) (by simp [no M2]) (by simp [no M3])]
    split <;> rfl
  -- a long output is refused
  have long : ∀ r : Buf, 16777216 ≤ r.length → r.length < 2 ^ 62 → ¬ bsize r < 16777216 := fun r h1 h2 h => by
    rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)] at h; simp at h; omega
  by_cases lo : o.length < 16777216
  · have K0 := occ_ok L M1
    have K1 := occ_ok lo M1
    have R : t277 (if t256 16777216 t 0 4 64 == 1 then 0 else t256 16777216 o 0 4 64) (t256 16777216 o 0 6 98) (t256 16777216 o 0 6 108) bnew =
        pre3 (!occurs UID (t.length + 1) t && occurs UID (o.length + 1) o) (occurs BID (o.length + 1) o) (occurs LID (o.length + 1) o) := by
      refine t277_ok ?_ (occ_ok lo M2) (occ_ok lo M3)
      by_cases k : t256 16777216 t 0 4 64 = 1
      · simp [k, K0.1 k]
      · have := mt K0.2 k
        simp only [beq_iff_eq, k, ite_false, K1, this, Bool.not_false, Bool.true_and]
    rw [R, copy_all lo]
    have T0 : tyDs t = if (pre3 (!occurs UID (t.length + 1) t && occurs UID (o.length + 1) o) (occurs BID (o.length + 1) o) (occurs LID (o.length + 1) o) ++ o).length < 2 ^ 24 then
        some (pre3 (!occurs UID (t.length + 1) t && occurs UID (o.length + 1) o) (occurs BID (o.length + 1) o) (occurs LID (o.length + 1) o) ++ o) else none := by
      simp only [tyDs, N0, Bool.false_eq_true, ite_false, w1, Option.bind_some, pre3]
      cases occurs UID (t.length + 1) t <;> cases occurs UID (o.length + 1) o <;> simp
    rw [T0]
    have lp := pre3_len (!occurs UID (t.length + 1) t && occurs UID (o.length + 1) o) (occurs BID (o.length + 1) o) (occurs LID (o.length + 1) o)
    generalize pre3 _ _ _ = p at lp ⊢
    have lr : (p ++ o).length = p.length + o.length := List.length_append
    by_cases g : (p ++ o).length < 2 ^ 24
    · have : bsize (p ++ o) < 16777216 := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]; simp only [UInt64.reduceToNat]; omega
      simp only [this, g, ite_true]; exact .inr trivial
    · simp only [long (p ++ o) (by omega) (by omega), ite_false]; exact .inl rfl
  · left
    have so : (bsize o).toNat = o.length := size_nat (by omega)
    generalize hp : t277 _ _ _ bnew = p
    have lp : p.length ≤ 100 := by
      rw [← hp, t277_ok (a := _) (b := _) (c := _) (decide_eq_true_iff).symm (decide_eq_true_iff).symm (decide_eq_true_iff).symm]; exact pre3_len _ _ _
    have f := t6_full (t := o) 16777216 0 (bsize o) p (by rw [so]; simp; omega)
    rw [ite_eq_right (long _ (by omega) (by omega))]; rfl
end TypSound
