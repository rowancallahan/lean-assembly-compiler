/- The byte/word ends of the J → AArch64 translator `C.e45` (Nano/Codegen/JArm):
`e68` reads Gen's little-endian bytes back into its words (`e68_le4`, the inverse of `C.g40`), and
`e49` writes the words as `JT.wordBytes` (`e49_wordBytes`). -/
import Nano.Codegen.JArm
import Nano.Run.ArmEncOK
import Nano.Run.NatImg
namespace NanoMain
open JT

/-! ## `e68`: bytes → words -/
theorem le4_get (ws : List UInt64) (n q : Nat) (hn : n < ws.length) (hq : q < 4) : (ws.flatMap JBits.le4)[4 * n + q]? = (JBits.le4 ws[n])[q]? := by
  induction ws generalizing n with
  | nil => simp at hn
  | cons w ws ih =>
    have hl : (JBits.le4 w).length = 4 := rfl
    rw [List.flatMap_cons]
    cases n with
    | zero => rw [List.getElem?_append_left (by omega)]; simp
    | succ n =>
      rw [List.getElem?_append_right (by omega), hl, show 4 * (n + 1) + q - 4 = 4 * n + q by omega]
      simpa using ih n (by simpa using hn)
theorem le4_len (ws : List UInt64) : (ws.flatMap JBits.le4).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih, show (JBits.le4 w).length = 4 from rfl]; simp; omega
theorem four (u : UInt64) (h : u.toNat < 2 ^ 32) :
    (u.toUInt8.toUInt64 ||| ((u >>> 8).toUInt8.toUInt64 <<< 8) ||| ((u >>> 16).toUInt8.toUInt64 <<< 16) ||| ((u >>> 24).toUInt8.toUInt64 <<< 24)) = u := by
  apply UInt64.toNat_inj.1
  apply Nat.eq_of_testBit_eq; intro i
  have hb : 32 ≤ i → u.toNat.testBit i = false := fun hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))
  have m8 : ∀ a j : Nat, (a % 256).testBit j = (decide (j < 8) && a.testBit j) := fun a j => by rw [show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  have m64 : ∀ a j : Nat, (a % 18446744073709551616).testBit j = (decide (j < 64) && a.testBit j) := fun a j => by rw [show 18446744073709551616 = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.testBit_or, m8, m64, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  by_cases h1 : i < 8
  · simp [h1, show ¬ 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega]
  by_cases h2 : i < 16
  · simp [h1, show 8 ≤ i by omega, show ¬ 16 ≤ i by omega, show ¬ 24 ≤ i by omega, show i - 8 < 8 by omega, show i < 64 by omega, show 8 + (i - 8) = i by omega]
  by_cases h3 : i < 24
  · simp [h1, show 8 ≤ i by omega, show 16 ≤ i by omega, show ¬ 24 ≤ i by omega, show ¬ i - 8 < 8 by omega, show i - 16 < 8 by omega, show i < 64 by omega, show 16 + (i - 16) = i by omega]
  by_cases h4 : i < 32
  · simp [h1, show 8 ≤ i by omega, show 16 ≤ i by omega, show 24 ≤ i by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show i - 24 < 8 by omega, show i < 64 by omega,
      show 24 + (i - 24) = i by omega]
  · rw [hb (by omega)]; simp [h1, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega, show ¬ i - 24 < 8 by omega]
/-- **bytes back to words**: `e68` reads what `g40` wrote -/
theorem e68_le4 (ws : List UInt64) (hl : ws.length < 2 ^ 60) (hw : ∀ u ∈ ws, u.toNat < 2 ^ 32) : ∀ (k n : Nat) (o : Buf), ws.length ≤ n + k → n ≤ ws.length →
    C.e68 k (ws.flatMap JBits.le4) (4 * n).toUInt64 o = o ++ ws.drop n
  | 0, n, o, h1, h2 => by have : n = ws.length := by omega
                          subst this; simp [C.e68]
  | k + 1, n, o, h1, h2 => by
    have hL := le4_len ws
    simp only [C.e68]
    have a : ∀ q, q < 4 → (4 * n).toUInt64 + q.toUInt64 = (4 * n + q).toUInt64 := fun q _ => by
      apply UInt64.toNat_inj.1; simp [Nat.toUInt64]
    by_cases hi : n < ws.length
    · have b : ∀ q, q < 4 → rd (ws.flatMap JBits.le4) (4 * n + q).toUInt64 = ((JBits.le4 ws[n]).getD q 0).toUInt64 := fun q hq => by
        unfold rd; rw [U64.toU_toNat _ (by omega), List.getD_eq_getElem?_getD, le4_get ws n q hi hq, List.getD_eq_getElem?_getD]
      have c : (4 * n).toUInt64 + 3 < len (ws.flatMap JBits.le4) := by
        rw [show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, a 3 (by omega)]; unfold len
        exact (U64.toU_lt _ _ (by omega) (by omega)).2 (by omega)
      rw [ite_eq_left c, show (4 * n).toUInt64 + 4 = (4 * (n + 1)).toUInt64 by apply UInt64.toNat_inj.1; simp [Nat.toUInt64]; omega,
        e68_le4 ws hl hw k (n + 1) _ (by omega) (by omega)]
      have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega); have b3 := b 3 (by omega)
      rw [← a 1 (by omega)] at b1; rw [← a 2 (by omega)] at b2; rw [← a 3 (by omega)] at b3
      rw [Nat.add_zero] at b0
      rw [b0, show (1 : UInt64) = (1 : Nat).toUInt64 from rfl, show (2 : UInt64) = (2 : Nat).toUInt64 from rfl, show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, b1, b2, b3]
      have f := four ws[n] (hw _ (List.getElem_mem hi))
      rw [show (((JBits.le4 ws[n]).getD 0 0).toUInt64 ||| (((JBits.le4 ws[n]).getD 1 0).toUInt64 <<< 8) ||| (((JBits.le4 ws[n]).getD 2 0).toUInt64 <<< 16) |||
        (((JBits.le4 ws[n]).getD 3 0).toUInt64 <<< 24)) = ws[n] from f]
      simp [bpush]
    · have c : ¬ (4 * n).toUInt64 + 3 < len (ws.flatMap JBits.le4) := by
        rw [show (3 : UInt64) = (3 : Nat).toUInt64 from rfl, a 3 (by omega)]; unfold len
        exact fun q => by have := (U64.toU_lt _ _ (by omega) (by omega)).1 q; omega
      rw [ite_eq_right c, List.drop_of_length_le (by omega), List.append_nil]


/-! ## `e49`: words → bytes -/

theorem e49_g40 : ∀ (k : Nat) (c : List UInt8) (w : Buf) (i : UInt64) (o : List UInt8),
    C.e49 k c w i o = C.g40 k c w i o
  | 0, c, w, i, o => rfl
  | k + 1, c, w, i, o => by
    simp only [C.e49, C.g40]; split
    · exact e49_g40 k c w _ _
    · rfl

theorem le4_wordBytes (ws : List UInt64) : ws.flatMap JBits.le4 = wordBytes (ws.map UInt64.toNat) := by
  unfold wordBytes; rw [List.flatMap_map]; congr 1; funext v
  rw [← le4_wb v.toNat]; congr 1; apply UInt64.toNat_inj.1; simp

/-- `e49` from word `i` on, after `o` (fuel `k` ≥ the words left) -/
theorem e49_gen (c : List UInt8) (w : Buf) (hl : w.length < 2 ^ 64) (k i : Nat) (o : List UInt8)
    (h1 : w.length ≤ i + k) (h2 : i ≤ w.length) :
    C.e49 k c w (UInt64.ofNat i) o = o ++ wordBytes ((w.drop i).map UInt64.toNat) := by
  rw [e49_g40, g40_le4 c w hl k i o h1 h2, le4_wordBytes]

/-- **L6**: `e49` writes the words as `wordBytes` -/
theorem e49_wordBytes (c : List UInt8) (w : Buf) (k : Nat) (hl : w.length < 2 ^ 64) (hk : w.length ≤ k) :
    C.e49 k c w 0 [] = wordBytes (w.map UInt64.toNat) := by
  have := e49_gen c w hl k 0 [] (by omega) (by omega)
  simpa using this

end NanoMain
