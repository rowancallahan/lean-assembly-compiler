/- The byte/word ends of the J → AArch64 translator `C.e45` (Nano/Codegen/JArm):
`e68` reads Gen's little-endian bytes back into its words (`e68_g40`, the inverse of `C.g40`), and
`e49` writes the words as `JT.wordBytes` (`e49_wordBytes`). -/
import Nano.Codegen.JArm
import Nano.Run.ArmEncOK
import Nano.Run.NatImg
namespace NanoMain
open JT

/-! ## `e68`: bytes → words -/

theorem flat_len (ws : List UInt64) : (ws.flatMap ArmRA.le4).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons v ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp [ArmRA.le4]; omega


/-! ## `e49`: words → bytes -/

theorem e49_g40 : ∀ (k : Nat) (c : List UInt8) (w : Buf) (i : UInt64) (o : List UInt8),
    C.e49 k c w i o = C.g40 k c w i o
  | 0, c, w, i, o => rfl
  | k + 1, c, w, i, o => by
    simp only [C.e49, C.g40]; split
    · exact e49_g40 k c w _ _
    · rfl

theorem le4_wordBytes (ws : List UInt64) : ws.flatMap ArmRA.le4 = wordBytes (ws.map UInt64.toNat) := by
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
