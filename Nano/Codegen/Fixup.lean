/- Nano/Codegen/Fixup: one arithmetic lemma, `off_eq`: the jump offset `(b − a) <<< 2` that Gen computes when it
emits or patches a jump (`g19` / `g20`, Nano/Codegen/Gen.lean) is the two's-complement `4·(b − a)`.
Used by Nano/Run/NdCG.lean and Nano/Run/StartCode.lean.  This file states nothing about the patched word itself;
the facts about Gen's emitted jump words are in Nano/Run (NdCG*, the `*_exact` lemmas). -/
import Nano.Run.RvEnc
import Nano.Base.BufLemmas
import Nano.Base.U64

namespace Fixup

/-- C's jump offset `(b − a) <<< 2` is the two's-complement `4·(b − a)` -/
theorem off_eq (a b : UInt64) : (b - a) <<< 2 = UInt64.ofInt (4 * ((b.toNat : Int) - a.toNat)) := by
  apply UInt64.toBitVec_inj.mp
  rw [U64.ofInt_bv]
  apply BitVec.eq_of_toNat_eq
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp [UInt64.toBitVec_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq]
  omega

end Fixup
