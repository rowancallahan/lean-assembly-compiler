/- Nano/Lexer/BldTop: **the building stage meets its specification** (`t430_sound`). -/
import Nano.Lexer.BldSound8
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
  by_cases c : ((if (t402 16777216 t 0 (bsize t) == 1) = true then 1 else t423 16777216 t 0) == 1) = true
  case neg =>
    rw [ite_eq_right c, ite_eq_left (show (t402 16777216 t 0 (bsize t) == 1) = false ∧ (t423 16777216 t 0 == 1) = false by
      by_cases q : t402 16777216 t 0 (bsize t) = 1
      · exact absurd (by rw [ite_eq_left (bT q)]; rfl) c
      · rw [ite_eq_right (bN q)] at c; exact ⟨bF q, Bool.eq_false_iff.2 c⟩)]
    exact ⟨rfl, L⟩
  rw [ite_eq_left c] at h ⊢
  rw [ite_eq_right (show ¬ ((t402 16777216 t 0 (bsize t) == 1) = false ∧ (t423 16777216 t 0 == 1) = false) by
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
  have P : t6 16777216 o 0 (bsize o) (t433 o bnew) = pre o ++ o := by
    rw [t6_eq _ o _ _ _ Lo (by rw [sz]; omega) (by simp) (by rw [sz]; simp; omega), t433_eq Lo, sz]; simp [slice, bnew]
  rw [P]
  have := pre_len o
  exact ⟨rfl, by rw [List.length_append]; omega⟩

end BldSpec
#print axioms BldSpec.t430_sound
