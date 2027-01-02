/- Nano/Base/BufLemmas: `Buf` (= `List UInt64`) read/write lemmas shared by the stage proofs (lexer, parser, ownership,
code generator). `bget b i = b.getD i.toNat 0`, `bset b i v = b.set i.toNat v`, `bpush b v = b ++ [v]`.
Imports only the prelude (Lean core): every stage folder may import this file. One statement lives here once; the
per-proof copies (`ParInv.bget_bset'`, `OwnP.bget_bset`, `len_bset`, `getD_set`, ...) were removed
(Testing/notes/DUP_NANO.md). Was Nano/Codegen/BufL.lean; the namespace is still `BufL`. -/
import Nano.Main.Prelude

namespace BufL

@[simp] theorem bsize_bset (b : Buf) (i v : UInt64) : bsize (bset b i v) = bsize b := by simp [bsize, bset]

theorem bget_bset_same (b : Buf) (i v : UInt64) (h : i.toNat < b.length) : bget (bset b i v) i = v := by
  simp [bget, bset, List.getD, h]

theorem bget_bset_other (b : Buf) (i j v : UInt64) (h : i.toNat ≠ j.toNat) : bget (bset b i v) j = bget b j := by
  simp [bget, bset, List.getD, h]

/-- the one checked-write lemma: reading after a write -/
theorem bget_bset (b : Buf) (i j v : UInt64) :
    bget (bset b i v) j = if i.toNat = j.toNat ∧ i.toNat < b.length then v else bget b j := by
  by_cases h1 : i.toNat = j.toNat
  · by_cases h2 : i.toNat < b.length
    · have : i = j := UInt64.toNat_inj.mp h1
      subst this; simp [bget_bset_same _ _ _ h2, h2]
    · have h3 : ¬ j.toNat < b.length := by omega
      simp [bget, bset, List.getD, h1, h3]
  · simp [bget_bset_other _ _ _ _ h1, h1]

theorem length_bset (b : Buf) (i v : UInt64) : (bset b i v).length = b.length := by simp [bset]

theorem bget_eq_getD (b : Buf) (i : UInt64) : bget b i = b.getD i.toNat 0 := rfl

theorem bget_bset_zero (b : Buf) : bget (bset b 0 0) 0 = 0 := by
  rw [bget_bset]; by_cases hl : 0 < b.length <;> simp [hl, bget, List.getD]

/-! ## the same at Nat positions (`List.getD`, `List.set`, `++`) -/
theorem getD_set (b : Buf) (i j : Nat) (x : UInt64) :
    (b.set i x).getD j 0 = if (i = j) ∧ (i < b.length) then x else b.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; by_cases h2 : i < b.length <;> simp [h2]
  · simp [h]

theorem getD_app_left (l m : Buf) (k : Nat) (h : k < l.length) : (l ++ m).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right (l m : Buf) (k : Nat) : (l ++ m).getD (l.length + k) 0 = m.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

end BufL
