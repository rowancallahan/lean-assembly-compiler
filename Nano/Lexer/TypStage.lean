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

theorem t256_ok (L : t.length < 16777216) : ∀ (n F : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < F → (t256 n t i = 1 ↔ occurs UID F (t.drop i.toNat) = true)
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
      have IH := t256_ok L n F (t0 t i) (by omega) (by omega)
      have K : ((if (if t0 t i = i + 4 then (if bget t i = 14 then bget t (i + 2) else 0) else 0) = 64 then (1 : UInt64) else 0) = 1) ↔ slice t i.toNat (t0 t i).toNat = UID := by
        rw [ite01]
        have i4 : (i + 4).toNat = i.toNat + 4 := by rw [toU (by simp; omega)]; rfl
        have i2 : (i + 2).toNat = i.toNat + 2 := by rw [toU (by simp; omega)]; rfl
        have sl := slice_len (t := t) (Nat.le_of_lt a1) a2
        have g : ∀ k, i.toNat + k < (t0 t i).toNat → (slice t i.toNat (t0 t i).toNat).getD k 0 = t.getD (i.toNat + k) 0 := by
          intro k hk
          simp only [slice, List.getD_eq_getElem?_getD]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        constructor
        · intro h
          by_cases j6 : t0 t i = i + 4
          rotate_left
          · simp [j6] at h
          by_cases h14 : bget t i = 14
          rotate_left
          · simp [h14] at h
          rw [ite_eq_left j6, ite_eq_left h14] at h
          have jn : (t0 t i).toNat = i.toNat + 4 := by rw [j6, i4]
          obtain ⟨e1, m, em, im⟩ := name_tok L hi h14 h0
          rw [BufL.bget_eq_getD, i2, ← g 2 (by omega), em] at h
          rw [em] at sl ⊢
          simp only [List.length_cons, jn] at sl
          rcases ident_cases im with ⟨rfl, _⟩ | ⟨b, l', m', _, rfl, h3⟩
          · simp at sl
          rcases ident_cases h3 with ⟨rfl, _⟩ | ⟨b2, l2, m2, _, rfl, h4⟩
          · simp at h; rw [h]; rfl
          · have := List.length_pos_iff.2 (ident_ne h4); simp at sl
        · intro h
          rw [h] at sl g hd
          have jn : (t0 t i).toNat = i.toNat + 4 := by simp [UID, AscSpec.IDN] at sl; omega
          have j6 : t0 t i = i + 4 := UInt64.toNat_inj.1 (by omega)
          have h14 : bget t i = 14 := by simp [UID, AscSpec.IDN] at hd; exact hd.symm
          have h36 : bget t (i + 2) = 64 := by rw [BufL.bget_eq_getD, i2, ← g 2 (by omega)]; rfl
          rw [ite_eq_left j6, ite_eq_left h14, h36]
      rw [ite01] at K
      by_cases k : slice t i.toNat (t0 t i).toNat = UID
      · simp only [K.2 k, ite_true, k]; simp
      · simp only [mt K.1 k, ite_false, IH]
        simp [k]

theorem copy_all (L : t.length < 16777216) (o : W) : t6 16777216 t 0 (bsize t) o = o ++ t := by
  exact t6_any 16777216 0 (bsize t) o t ⟨[], [], by simp, rfl⟩ (by rw [size_nat (by omega)]; simp) L (by omega)
theorem world0 (t : Buf) : World t [] [] t259 := by
  have e : t259 = [0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4] := by decide
  rw [e]
  exact ⟨⟨[], [], by simp, rfl⟩, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- copying stops when the fuel is gone -/
theorem t6_full : ∀ (n : Nat) (a b : UInt64) (o : W), a.toNat + n ≤ b.toNat → (t6 n t a b o).length = o.length + n
  | 0, _, _, _, _ => rfl
  | n + 1, a, b, o, h => by
    have lt : a < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    have e : (a + 1).toNat = a.toNat + 1 := by have := b.toNat_lt; rw [toU (by simp; omega)]; rfl
    simp only [t6, lt, ite_true]
    rw [t6_full n (a + 1) b _ (by omega)]; simp [bpush]; omega

/-- **the types stage**: it does what its rules say, or gives nothing.  `t` has only bytes: names have byte characters -/
theorem t255_ok (L : t.length < 16777216) (hb : ∀ w ∈ t, w.toNat < 256) : t255 t = [] ∨ tyDs t = some (t255 t) := by
  have N := t254_ok L 16777216 (t.length + 1) 0 (by simp; omega) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at N
  have st : (bsize t).toNat = t.length := size_nat (by omega)
  have u0 : t136 bnew = AscSpec.IDDEF := by decide
  have E : t255 t = if t254 16777216 t 0 == 1 then t else
      let o := t253 16777216 (t6 16777216 t 0 (bsize t) (bpush bnew 0)) 0 1 t259 bnew
      let r := if (if t256 16777216 t 0 == 1 then 0 else t256 16777216 o 0) == 1 then t6 16777216 o 0 (bsize o) (AscSpec.IDDEF) else o
      if (if bsize t < 16777215 then bsize r else 16777216) < 16777216 then r else bnew := by rw [← u0]; rfl
  rw [E]
  by_cases h : t254 16777216 t 0 = 1
  · rw [ite_eq_left (by simp [h])]
    exact .inr (by simp only [tyDs, N.1 h, ite_true])
  rw [ite_eq_right (by simp [h])]
  have N0 : noTy (t.length + 1) t = false := by rw [← Bool.not_eq_true]; exact fun h' => h (N.2 h')
  rw [copy_all L (bpush bnew 0)]
  generalize ho : t253 16777216 (bpush bnew 0 ++ t) 0 1 t259 bnew = o
  show (if (if bsize t < 16777215 then bsize (if (if t256 16777216 t 0 == 1 then 0 else t256 16777216 o 0) == 1 then t6 16777216 o 0 (bsize o) (AscSpec.IDDEF) else o) else 16777216) < 16777216 then (if (if t256 16777216 t 0 == 1 then 0 else t256 16777216 o 0) == 1 then t6 16777216 o 0 (bsize o) (AscSpec.IDDEF) else o) else bnew) = [] ∨ _ = some (if _ then _ else _)
  by_cases big : bsize t < 16777215
  rotate_left
  · rw [ite_eq_right (by simp [big])]; exact .inl rfl
  simp only [big, ite_true]
  have small : t.length + 1 < 16777216 := by rw [UInt64.lt_iff_toNat_lt, st] at big; simp at big; omega
  have ht : Txt (bpush bnew 0 ++ t) := ⟨by simp [bpush, bnew]; omega, fun w hw => by
    simp only [bpush, bnew, List.nil_append, List.singleton_append, List.mem_cons] at hw
    rcases hw with rfl | hw
    · decide
    · exact hb w hw, rfl⟩
  have lt : (bpush bnew 0 ++ t).length = t.length + 1 := by simp [bpush, bnew]
  have l9 : t259.length = 20 := by decide
  have T := t253_ok ht 16777216 (t.length + 1) [] [] [] 0 1 t259 bnew (fun _ => ⟨world0 _, ⟨[], [], .nil, .nil, fun n => ⟨by simp, by simp [codeOf]⟩⟩, by decide⟩) (by omega) (by omega) (by rw [lt]; simp) (by rw [lt]; simp)
  rw [ho] at T
  rw [show (bpush bnew 0 ++ t).drop (1 : UInt64).toNat = t from rfl] at T
  rcases T with rfl | ⟨w, w1, w2, w3⟩
  · left
    have K := t256_ok (t := []) (by simp) 16777216 1 0 (by simp) (by simp)
    have : ¬ t256 16777216 ([] : Buf) 0 = 1 := fun h => by have := K.1 h; simp [occurs, splitTok] at this
    have : ¬ (if t256 16777216 t 0 == 1 then 0 else t256 16777216 ([] : Buf) 0) = 1 := by split <;> simp [this]
    simp only [this, beq_iff_eq, ite_false]
    split <;> rfl
  simp only [bnew, List.nil_append] at w2
  subst w2
  rw [lt] at w3
  have T0 : tyDs t = if ((if (occurs UID (o.length + 1) o && !occurs UID (t.length + 1) t) then AscSpec.IDDEF ++ o else o).length < 2 ^ 24) then some (if (occurs UID (o.length + 1) o && !occurs UID (t.length + 1) t) then AscSpec.IDDEF ++ o else o) else none := by
    simp only [tyDs, N0, Bool.false_eq_true, ite_false, w1, Option.bind_some]
  rw [T0]
  have u16 : AscSpec.IDDEF.length = 20 := by decide
  -- a long output is refused
  have long : ∀ r : Buf, 16777216 ≤ r.length → r.length < 2 ^ 62 → ¬ bsize r < 16777216 := fun r h1 h2 h => by
    rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)] at h; simp at h; omega
  by_cases lo : o.length < 16777216
  · have K := t256_ok lo 16777216 (o.length + 1) 0 (by simp; omega) (by simp)
    rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at K
    rw [copy_all lo AscSpec.IDDEF]
    have R : (if ((if t256 16777216 t 0 == 1 then 0 else t256 16777216 o 0) == 1) = true then AscSpec.IDDEF ++ o else o) = if (occurs UID (o.length + 1) o && !occurs UID (t.length + 1) t) = true then AscSpec.IDDEF ++ o else o := by
      have K2 := t256_ok L 16777216 (t.length + 1) 0 (by simp; omega) (by simp)
      rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at K2
      by_cases k2 : t256 16777216 t 0 = 1
      · simp [k2, K2.1 k2]
      · have := mt K2.2 k2
        by_cases k : t256 16777216 o 0 = 1
        · simp [k2, k, K.1 k, this]
        · simp [k2, k, mt K.2 k]
    rw [R]
    generalize hr : (if (occurs UID (o.length + 1) o && !occurs UID (t.length + 1) t) = true then AscSpec.IDDEF ++ o else o) = r
    have lr : r.length ≤ o.length + 20 := by rw [← hr]; split <;> simp [u16]; omega
    by_cases g : r.length < 2 ^ 24
    · have : bsize r < 16777216 := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]; simp; omega
      simp only [this, g, ite_true]; exact .inr trivial
    · simp only [long r (by omega) (by omega), ite_false]; exact .inl rfl
  · left
    have so : (bsize o).toNat = o.length := size_nat (by omega)
    have f := t6_full (t := o) 16777216 0 (bsize o) AscSpec.IDDEF (by rw [so]; simp; omega)
    generalize (if t256 16777216 t 0 == 1 then 0 else t256 16777216 o 0) = z
    rw [ite_eq_right]; · rfl
    split
    · exact long _ (by omega) (by omega)
    · exact long _ (by omega) (by omega)
end TypSound
