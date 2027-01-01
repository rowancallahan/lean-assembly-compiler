/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- GAP A closed: the bytes of `decide` in the linked image are what nano's code generator makes of
the tree `BoxCert.PC.all`, and the tree is the one that `Link.sem_m` is about. -/
import Link.Bytes
import Nano.Run.RvStep

namespace Link
open C Restricted.Kernel

set_option maxRecDepth 1000000

/-- the words between `decide` and `decide_end` -/
def decideWords : List (BitVec 32) := (kernelText.drop 132).take 1244

theorem decide_at : at_decide = 0x80000000 + 4 * 132 ∧ at_decideEnd = at_decide + 4 * 1244 ∧
    decideWords.length = 1244 := by decide +kernel

theorem words_eq : words.map (fun v => BitVec.ofNat 32 v.toNat) = decideWords := by decide +kernel
theorem words_short : words.length < 100000 := by decide +kernel

theorem byte_of (v : UInt64) (k : Nat) (hk : k < 4) : (v >>> (8 * k).toUInt64).toUInt8.toBitVec =
    (BitVec.ofNat 32 v.toNat).extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_toNat_eq
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, UInt64.toNat_shiftRight] <;> omega

theorem le4_bytes4 : ∀ ws : List UInt64, (ws.flatMap SimW.le4).map UInt8.toBitVec =
    Restricted.bytes4 (ws.map fun v => BitVec.ofNat 32 v.toNat)
  | [] => rfl
  | v :: ws => by
    have z : v >>> (8 * 0).toUInt64 = v := by apply UInt64.toNat_inj.1; simp
    have e0 : v.toUInt8.toBitVec = (BitVec.ofNat 32 v.toNat).extractLsb' 0 8 :=
      (congrArg (fun w => w.toUInt8.toBitVec) z).symm.trans (byte_of v 0 (by omega))
    have e1 : (v >>> 8).toUInt8.toBitVec = _ := byte_of v 1 (by omega)
    have e2 : (v >>> 16).toUInt8.toBitVec = _ := byte_of v 2 (by omega)
    have e3 : (v >>> 24).toUInt8.toBitVec = _ := byte_of v 3 (by omega)
    simp only [List.flatMap_cons, SimW.le4, List.map_append, List.map_cons, List.map_nil,
      Restricted.bytes4, List.cons_append, List.nil_append, le4_bytes4 ws, e0, e1, e2, e3]

theorem words_bytes : (g40 16777216 [] words 0 []).map UInt8.toBitVec = Restricted.bytes4 decideWords := by
  have s := words_short
  have z : (0 : UInt64) = UInt64.ofNat 0 := rfl
  rw [z, SimW.g40_bytes [] words (by omega) 16777216 0 [] (by omega) (by omega)]
  rw [List.nil_append, List.drop_zero, le4_bytes4, words_eq]

theorem small : ¬ 2147483647 < bsize ast ∧ (bget ast 0 == 2) = true ∧ ¬ 16777215 < bsize words ∧
    ¬ 262143 < bsize words := by decide +kernel

/-- `g42` with its fuel as a variable, so that the kernel never counts it down -/
theorem g42_eq (c : List UInt8) (x : Buf) (u : UInt64) (f : Nat) (hf : f = 16777216) : g42 c x u =
    (if 2147483647 < bsize x then [] else
    if bget x 0 == 2 then
      let (x2, w) := g53 x;
      if w == 0 then [] else
      let r := g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) u;
      let (r1, o) := g39 f x2 r (g34 bnew u) bnew bnew bnew;
      if bget r1 4 == 1 then [] else if 16777215 < bsize o then [] else if 262143 < bsize o then [] else
      g40 f c o 0 []
    else []) := by
  subst hf; rfl
/-- `g42` from the results of its two stages, with everything a variable -/
theorem g42_of (c : List UInt8) (x : Buf) (u w : UInt64) (f : Nat) (hf : f = 16777216) (R : GS) (r1 o : Buf)
    (a : ¬ 2147483647 < bsize x) (b : (bget x 0 == 2) = true) (hw : g53 x = (x, w)) (w0 : ¬ (w == 0) = true)
    (hR : R = ⟨g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) u,
      g34 bnew u, bnew, bnew, bnew⟩)
    (hr : g39 f x R.r R.o R.k R.t R.f = (r1, o)) (r4 : ¬ (bget r1 4 == 1) = true)
    (o1 : ¬ 16777215 < bsize o) (o2 : ¬ 262143 < bsize o) : g42 c x u = g40 f c o 0 [] := by
  subst hR
  rw [g42_eq c x u f hf, ite_eq_right a, ite_eq_left b, hw]
  simp only [ite_eq_right w0, hr, ite_eq_right r4, ite_eq_right o1, ite_eq_right o2]

theorem gen_bytes : (g41 [] ast).map UInt8.toBitVec = Restricted.bytes4 decideWords := by
  have h : g41 [] ast = g40 16777216 [] words 0 [] :=
    g42_of [] ast g_999 _ 16777216 rfl s0 _ words small.1 small.2.1 width (by decide) start run no_error
      small.2.2.1 small.2.2.2
  rw [h]; exact words_bytes

end Link
