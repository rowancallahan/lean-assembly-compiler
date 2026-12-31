/- Nano/Lexer/BldTop: **the building stage meets its specification** (`t430_sound`). -/
import Nano.Lexer.BldSound8
import Nano.Lexer.ElmSound
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec

theorem t430_sound (t : Buf) (L : t.length < 16777216) (h : t430 t ≠ []) : bld t = some (t430 t) ∧ (t430 t).length < 16777216 := by
  unfold t430 at h ⊢
  unfold bld
  have lb : ∀ {u : Buf}, u.length < 16777216 → u.length - (bsize u).toNat = 0 := fun h => by rw [bsize_toNat h, Nat.sub_self]
  have HS := t402_eq L (e := bsize t) (by rw [bsize_toNat L]; omega) 16777216 (t.length + 1) 0 (by simp; omega) (by simp) (by simp)
  rw [lb L, show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at HS
  have AB := t423_eq L 16777216 (t.length + 1) 0 (by simp; omega) (by simp) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at AB
  rw [← HS, ← AB]
  by_cases c : ((if (t402 16777216 t 0 (bsize t) == 1) = true then 1 else t423 16777216 t 0 0 0 0) == 1) = true
  case neg =>
    rw [ite_eq_right c, ite_eq_left (show (t402 16777216 t 0 (bsize t) == 1) = false ∧ (t423 16777216 t 0 0 0 0 == 1) = false by
      by_cases q : t402 16777216 t 0 (bsize t) = 1
      · exact absurd (by rw [ite_eq_left (bT q)]; rfl) c
      · rw [ite_eq_right (bN q)] at c; exact ⟨bF q, Bool.eq_false_iff.2 c⟩)]
    exact ⟨rfl, L⟩
  rw [ite_eq_left c] at h ⊢
  rw [ite_eq_right (show ¬ ((t402 16777216 t 0 (bsize t) == 1) = false ∧ (t423 16777216 t 0 0 0 0 == 1) = false) by
    rintro ⟨x, y⟩; rw [x, ite_eq_right (by decide), y] at c; exact absurd c (by decide))]
  dsimp only at h ⊢
  have T : Tab (t26 (t26 (t26 bnew 0) 0) 0) [] := ⟨by simp [bpush, bnew], by simp [bpush, bnew], fun d hd => absurd hd (by simp)⟩
  have R := t424_eq L 16777216 (t.length + 1) 0 (t26 (t26 (t26 bnew 0) 0) 0) [] bnew (by simp) (by simp) T (.inr rfl)
  generalize t424 16777216 t 0 (t26 (t26 (t26 bnew 0) 0) 0) bnew = o at *
  have o0 : o ≠ [] := by rintro rfl; exact h rfl
  obtain ⟨w, R1, R2⟩ := R o0
  rw [show (bnew : Buf) ++ w = w from rfl] at R2; subst R2
  rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at R1
  rw [R1, Option.bind_some]
  -- the length cannot wrap round
  have G := go_len (N := 2 ^ 24) (S := 3 * 2 ^ 24 + 60) (B := 9 * 2 ^ 24 + 260) (by omega) (by omega) _ _ _ _ (Nat.le_of_lt L) R1
  have G' : (9 * 2 ^ 24 + 260) * t.length ≤ (9 * 2 ^ 24 + 260) * 2 ^ 24 := Nat.mul_le_mul_left _ (Nat.le_of_lt L)
  have sz : (bsize o).toNat = o.length := by
    rw [show bsize o = UInt64.ofNat o.length from rfl, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  by_cases b : bsize o < 16776000
  case neg => rw [ite_eq_right b] at h; exact absurd rfl h
  have b' := UInt64.lt_iff_toNat_lt.1 b
  rw [sz, show (16776000 : UInt64).toNat = 16776000 from rfl] at b'
  rw [ite_eq_left b] at h ⊢
  have b0 : bsize o ≠ 0 := by intro x; rw [x] at sz; exact o0 (List.length_eq_zero_iff.1 sz.symm)
  rw [ite_eq_right (bN b0)] at h ⊢
  have Lo : o.length < 16777216 := by omega
  have HO := t402_eq Lo (e := bsize o) (by rw [sz]; omega) 16777216 (o.length + 1) 0 (by simp; omega) (by simp) (by simp)
  rw [lb Lo, show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at HO
  by_cases k : t402 16777216 o 0 (bsize o) = 1
  · rw [ite_eq_left (bT k)] at h; exact absurd rfl h
  rw [ite_eq_right (bN k)] at h ⊢
  rw [ite_eq_left ⟨b', by rw [← HO]; exact bF k⟩]
  have U := t140_sound 1 (by decide) (by decide) 16777216 (o.length + 1) o 0 0 Lo (by simp) (by simp) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at U
  -- where the first def stands
  have PP : ∀ p, (if (bget o 0 == 1) = true then 0 else t140 16777216 o 0 1 0) = p → (if (p == 0) = true then bget o 0 else 1) = 1 → p.toNat ≤ o.length ∧ upto 1 (o.length + 1) o 0 = some (slice o 0 p.toNat, o.drop p.toNat) := by
    intro p hp hc
    by_cases k1 : bget o 0 = 1
    · rw [ite_eq_left (bT k1)] at hp; subst hp
      refine ⟨by simp, ?_⟩
      cases o with
      | nil => exact absurd rfl o0
      | cons x l =>
        have x1 : x = 1 := k1
        subst x1; simp [upto, splitTok, slice]
    · rw [ite_eq_right (bN k1)] at hp; subst hp
      by_cases p0 : t140 16777216 o 0 1 0 = 0
      · rw [ite_eq_left (bT p0)] at hc; exact absurd hc k1
      · obtain ⟨-, u2, u3⟩ := U p0; exact ⟨u2, u3⟩
  generalize (if (bget o 0 == 1) = true then 0 else t140 16777216 o 0 1 0) = p at *
  by_cases q : (if (p == 0) = true then bget o 0 else 1) = 1
  case neg => rw [ite_eq_right (bN q)] at h; exact absurd rfl h
  rw [ite_eq_left (bT q)] at h ⊢
  obtain ⟨p1, p2⟩ := PP p rfl q
  have P : t6 16777216 o p (bsize o) (t433 o (t6 16777216 o 0 p bnew)) = slice o 0 p.toNat ++ pre o ++ o.drop p.toNat := by
    rw [t6_eq _ o _ _ _ Lo (by rw [sz]; omega) (by rw [sz]; exact p1) (by rw [sz]; omega), t433_eq Lo, t6_eq _ o _ _ _ Lo p1 (by simp) (by simp; omega), sz]
    simp only [show (0 : UInt64).toNat = 0 from rfl, bnew, List.nil_append]
    congr 1; unfold slice; rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
  rw [P, p2]
  have := pre_len o
  have l1 : (slice o 0 p.toNat).length = p.toNat := by rw [slice_len (by omega) p1]; omega
  exact ⟨rfl, by rw [List.length_append, List.length_append, l1, List.length_drop]; omega⟩

/-- **the two list stages that build, together** -/
theorem t449_sound (t : Buf) (L : t.length < 16777216) (h : t449 t ≠ []) : (elms t).bind bld = some (t449 t) ∧ (t449 t).length < 16777216 := by
  unfold t449 at h ⊢
  have bs : (bsize t).toNat = t.length := bsize_toNat L
  have HS := t402_eq L (e := bsize t) (by omega) 16777216 (t.length + 1) 0 (by simp; omega) (by simp) (by simp)
  rw [bs, Nat.sub_self, show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at HS
  have AB := t423_eq L 16777216 (t.length + 1) 0 (by simp; omega) (by simp) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at AB
  by_cases c : t402 16777216 t 0 (bsize t) = 1
  · rw [ite_eq_left (bT c)] at h ⊢
    have e := t446_sound t L (by intro e; rw [e] at h; exact h (by decide))
    rw [e.1, Option.bind_some]; exact t430_sound _ e.2 h
  rw [ite_eq_right (bN c)] at h ⊢
  rw [bF c] at HS
  rw [show elms t = some t by unfold elms; rw [ite_eq_left HS.symm], Option.bind_some]
  by_cases d : t423 16777216 t 0 0 0 0 = 1
  · rw [ite_eq_left (bT d)] at h ⊢; exact t430_sound _ L h
  · rw [ite_eq_right (bN d)] at h ⊢
    rw [bF d] at AB
    exact ⟨by unfold bld; rw [ite_eq_left ⟨HS.symm, AB.symm⟩], L⟩

end BldSpec

