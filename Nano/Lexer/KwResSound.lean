/- Nano/Lexer/KwResSound: C's keyword test `s84` (Nano/Lexer/Lex2.lean) against `KwRes.reserved` (the lexer spec):
`s84_res`: if `s84 x p e = 0`, the word from `p` to `e` is not reserved.  So C's lexer, which rejects a word when `s84`
is not 0 (`s9`, identifier case), emits an identifier only where `LexSpec.step` does (Lex2Sound `s9_sound`).
The table `s83` is checked against `resWords` by the kernel (`s83_all`); `s82_eq`: C packs the word's bytes as `pk`. -/
import Nano.Lexer.Lex2
import Nano.Lexer.KwRes
namespace KwRes
open C

/-- the byte `j` of `w` (0 past its end) -/
def g8 (w : List UInt8) (j : Nat) : UInt64 := (w.getD j 0).toUInt64

/-- bytes `i` to `i + 7` of `w`, little-endian, as C's `s82` -/
def pk (w : List UInt8) (i : Nat) : UInt64 :=
  g8 w i ||| (g8 w (i + 1) <<< 8) ||| (g8 w (i + 2) <<< 16) ||| (g8 w (i + 3) <<< 24) |||
    (g8 w (i + 4) <<< 32) ||| (g8 w (i + 5) <<< 40) ||| (g8 w (i + 6) <<< 48) ||| (g8 w (i + 7) <<< 56)

set_option maxRecDepth 100000 in
/-- C's table holds every keyword (kernel evaluation over the 176 words) -/
theorem s83_all : resWords.all (fun w => s83 w.length.toUInt64 (pk w 0) (pk w 8) (pk w 16) (pk w 24) == 1) = true := by
  decide +kernel

/-- the byte at `q` of the word `w` from `p` to `e` -/
theorem s81_eq (x : List UInt8) (p e q : UInt64) (j : Nat) (hp : p.toNat ≤ e.toNat) (hq : q.toNat = p.toNat + j) :
    s81 x q e = g8 ((x.drop p.toNat).take (e.toNat - p.toNat)) j := by
  unfold s81 g8
  by_cases hlt : q < e
  · rw [ite_eq_left hlt, rd, hq]
    have : j < e.toNat - p.toNat := by have := UInt64.lt_iff_toNat_lt.1 hlt; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop, this, Nat.add_comm]
  · rw [ite_eq_right hlt]
    have : ¬ j < e.toNat - p.toNat := by have := UInt64.not_lt.1 hlt; have := UInt64.le_iff_toNat_le.1 this; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_take, this]

/-- the 8 bytes from `q` of the word `w` from `p` to `e` -/
theorem s82_eq (x : List UInt8) (p e q : UInt64) (i : Nat) (hx : x.length < 2 ^ 32) (he : e.toNat ≤ x.length)
    (hp : p.toNat ≤ e.toNat) (hq : q.toNat = p.toNat + i) (hi : i < 32) :
    s82 x q e = pk ((x.drop p.toNat).take (e.toNat - p.toNat)) i := by
  have hqn : q.toNat < 2 ^ 33 := by omega
  have a : ∀ k : Nat, k < 8 → (q + k.toUInt64).toNat = p.toNat + (i + k) := fun k hk => by
    rw [UInt64.toNat_add]; simp; omega
  unfold s82 pk
  rw [s81_eq x p e q i hp hq,
    s81_eq x p e (q + 1) (i + 1) hp (a 1 (by omega)), s81_eq x p e (q + 2) (i + 2) hp (a 2 (by omega)),
    s81_eq x p e (q + 3) (i + 3) hp (a 3 (by omega)), s81_eq x p e (q + 4) (i + 4) hp (a 4 (by omega)),
    s81_eq x p e (q + 5) (i + 5) hp (a 5 (by omega)), s81_eq x p e (q + 6) (i + 6) hp (a 6 (by omega)),
    s81_eq x p e (q + 7) (i + 7) hp (a 7 (by omega))]

/-- **C's keyword test**: `s84 x p e = 0` ⇒ the word from `p` to `e` is no keyword and does not start with `'` -/
theorem s84_res (x : List UInt8) (p e : UInt64) (hx : x.length < 2 ^ 32) (he : e.toNat ≤ x.length)
    (hpe : p.toNat ≤ e.toNat) (h : s84 x p e = 0) :
    reserved ((x.drop p.toNat).take (e.toNat - p.toNat)) = false := by
  generalize hw : (x.drop p.toNat).take (e.toNat - p.toNat) = w
  have hwl : w.length = e.toNat - p.toNat := by rw [← hw]; simp; omega
  unfold reserved
  cases w with
  | nil => decide
  | cons c r =>
    have hp : p.toNat < e.toNat := by simp at hwl; omega
    unfold s84 at h
    have h0 : rd x p = g8 (c :: r) 0 := by
      rw [← hw, ← s81_eq x p e p 0 (by omega) (by omega)]; unfold s81; rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 hp)]
    rw [h0] at h
    by_cases h39 : c = 39
    · subst h39; simp [g8] at h
    have n39 : ¬ (g8 (c :: r) 0 == 39) = true := by
      simp only [g8, List.getD_cons_zero, beq_iff_eq]; intro e'
      exact h39 (by have := congrArg UInt64.toNat e'; simp at this; exact UInt8.toNat.inj (by simpa using this))
    rw [ite_eq_right n39] at h
    rw [s82_eq x p e p 0 hx he (by omega) (by omega) (by omega), s82_eq x p e (p + 8) 8 hx he (by omega)
      (by rw [UInt64.toNat_add]; simp; omega) (by omega), s82_eq x p e (p + 16) 16 hx he (by omega)
      (by rw [UInt64.toNat_add]; simp; omega) (by omega), s82_eq x p e (p + 24) 24 hx he (by omega)
      (by rw [UInt64.toNat_add]; simp; omega) (by omega), hw] at h
    have hd : e - p = (c :: r).length.toUInt64 := by
      apply UInt64.toNat.inj; rw [hwl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
      simp; omega
    rw [hd] at h
    cases hm : resWords.contains (c :: r)
    · simp [h39]
    · have hm' : c :: r ∈ resWords := by simpa using hm
      have := List.all_eq_true.1 s83_all _ hm'
      rw [h] at this; simp at this

end KwRes
