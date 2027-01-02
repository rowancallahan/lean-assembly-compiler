/- Nano/Lexer/ChrSound: names packed into a number: `t284` (such a name stands at a place), `t280`, `t281` (a name `%k`, a number).  Used by the projections and the list stages. -/
import Nano.Lexer.CtrSound
namespace LstSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

theorem t280_eq (k : UInt64) (o : Buf) : t280 k o = o ++ [14, 1, 37, 1, k, 0] := by simp [t280, bpush]
theorem t281_eq (k : UInt64) (o : Buf) : t281 k o = o ++ [5, k, 0, 0, 0, 0, 0, 0, 0] := by simp [t281, bpush]

theorem pfx_ne {a b : UInt64} (h : a ≠ b) (P L : W) : (a :: P).isPrefixOf (b :: L) = false := by
  have : (a == b) = false := by simpa using h
  simp only [List.isPrefixOf, this, Bool.false_and]

/-- the words of `n` characters packed in `a`, and the 0 that ends a name -/
def chars : Nat → UInt64 → W | 0, _ => [0] | n + 1, a => 1 :: (a &&& 255) :: chars n (a >>> 8)

theorem t284_eq (L : t.length < 16777216) : ∀ (n : Nat) (i a : UInt64), i.toNat ≤ t.length → (t284 n t i a == 1) = (chars n a).isPrefixOf (t.drop i.toNat)
  | 0, i, a, hi => by
    simp only [t284, chars]
    by_cases hl : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize L).2 hl), head_bget t i hl]
      by_cases h : bget t i = 0
      · simp [h]
      · rw [ite_eq_right (bN h), pfx_ne (Ne.symm h)]; rfl
    · rw [ite_eq_right (fun c => hl ((lt_bsize L).1 c)), List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, i, a, hi => by
    simp only [t284, chars]
    by_cases h1 : bget t i = 1
    case neg =>
      rw [ite_eq_right (bN h1)]
      by_cases hl : i.toNat < t.length
      · rw [head_bget t i hl, pfx_ne (Ne.symm h1)]; rfl
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hl : i.toNat < t.length := lt_of_hd (by decide) h1
    have e1 := add1 (p := i) (by omega)
    have e2 := add2 (p := i) (by omega)
    rw [ite_eq_left (bT h1), head_bget t i hl, h1, ← e1]
    by_cases hl' : (i + 1).toNat < t.length
    case neg =>
      rw [List.drop_eq_nil_of_le (as := t) (i := (i + 1).toNat) (by omega)]
      simp only [List.isPrefixOf, beq_self_eq_true, Bool.true_and]
      split
      · have := t284_eq L n (i + 2) (a >>> 8)
        cases n with
        | zero => simp only [t284]; rw [ite_eq_right (fun c => by have := (lt_bsize L).1 c; omega)]; rfl
        | succ n => simp only [t284]; rw [bget_end (by omega), ite_eq_right (by decide)]; rfl
      · rfl
    rw [head_bget t (i + 1) hl', show (i + 1).toNat + 1 = (i + 2).toNat by omega]
    simp only [List.isPrefixOf, beq_self_eq_true, Bool.true_and]
    by_cases h2 : bget t (i + 1) = a &&& 255
    · rw [ite_eq_left (bT h2), t284_eq L n (i + 2) _ (by omega), h2]; simp
    · rw [ite_eq_right (bN h2)]
      have : (a &&& 255 == bget t (i + 1)) = false := by simpa using Ne.symm h2
      rw [this]; rfl

end LstSpec
