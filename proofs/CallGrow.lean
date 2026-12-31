-- SPDX-License-Identifier: GPL-2.0-only
import CallCat
/-! # nano/next/call.lean: the output of a tool grows, one run after the other -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
/-- more bytes behind the records, but no record -/
theorem Made.grow {k M s N} (h : Made k M s N) {s' : C} (x : Text) (ho : s'.o = s.o) (hb : s'.b = s.b ++ x) (hs : (s.b ++ x).length ≤ 0x100000) : Made k M s' N := by
  obtain ⟨h1, l, a, b, c, d⟩ := h
  exact ⟨by rw [hb]; exact hs, l, ho.trans a, b, c, fun r hr i hi => by rw [hb, List.append_assoc]; exact d (x ++ r) (by rw [← List.append_assoc, ← hb]; exact hr) i hi⟩
/-- the output so far is `A`; above 900000 bytes it is only counted -/
def Acc (s : C) (N : Mem) (A : Text) : Prop := (A.length ≤ 900000 ∧ s.ne.toNat = A.length ∧ slice N rES.toNat A.length = A) ∨ (900000 < A.length ∧ 900000 < s.ne.toNat)
/-- only the place of the output is written -/
def Out (N N' : Mem) : Prop := ∀ i, i < 0x600000 ∨ 0x800000 ≤ i → N' i = N i
theorem Out.trans {N N' N''} (h : Out N N') (h' : Out N' N'') : Out N N'' := fun i hi => (h' i hi).trans (h i hi)
theorem Acc.same {s s' : C} {N N' : Mem} {A : Text} (h : Acc s N A) (e : s'.ne = s.ne) (m : ∀ i, 0x600000 ≤ i → i < 0x6DBBA0 → N' i = N i) : Acc s' N' A := by
  rcases h with ⟨a, b, c⟩ | ⟨a, b⟩
  · exact .inl ⟨a, by rw [e]; exact b, by rw [Base.slice_congr (a := rES.toNat) (n := A.length) (w := N) (w' := N') (fun i i1 i2 => m i i1 (by have : rES.toNat = 0x600000 := rfl; omega))]; exact c⟩
  · exact .inr ⟨a, by rw [e]; exact b⟩
/-- the new bytes `d` come behind it: the memory is written at `t`, if the output was not too long before -/
theorem acc_next {s s' : C} {N : Mem} {A d : Text} (h : Acc s N A) (ne : s'.ne.toNat = s.ne.toNat + d.length) (hd : d.length ≤ 960100) :
    let N' := if 900000 < s.ne then N else write N (rES + s.ne).toNat d
    Acc s' N' (A ++ d) ∧ Out N N' ∧ (¬ 900000 < s.ne → (rES + s.ne).toNat = 0x600000 + A.length ∧ A.length ≤ 900000) := by
  dsimp only
  have r6 : rES.toNat = 0x600000 := rfl
  have c : (900000 < s.ne) ↔ 900000 < s.ne.toNat := UInt64.lt_iff_toNat_lt
  rcases h with ⟨a, b, e⟩ | ⟨a, b⟩
  · have at_ : (rES + s.ne).toNat = 0x600000 + A.length := by rw [UInt64.toNat_add, r6, b]; omega
    rw [if_neg (by rw [c]; omega), at_]
    refine ⟨?_, fun i hi => Base.write_off _ _ _ _ (by omega), fun _ => ⟨rfl, a⟩⟩
    by_cases q : (A ++ d).length ≤ 900000
    · refine .inl ⟨q, by rw [ne, b, List.length_append], ?_⟩
      rw [List.length_append, r6, Base.slice_append, Base.slice_other _ _ _ _ _ (.inl (by omega)), Base.slice_write]; rw [show slice N 0x600000 A.length = A from e]
    · exact .inr ⟨by omega, by rw [ne, b, ← List.length_append]; omega⟩
  · rw [if_pos (c.2 b)]
    exact ⟨.inr ⟨by simp; omega, by omega⟩, fun _ _ => rfl, fun q => absurd (c.2 b) q⟩
theorem puts_o (r n : UInt64) (s : C) : (puts' r n s).o = if 900000 < s.ne then s.o else cp r (rES + s.ne) n s.o := rfl
/-- `puts'` of bytes that lie in the memory -/
theorem puts_mem {j M s N} (h : Made j M s N) {A d : Text} (a : Acc s N A) (r n : UInt64) (hn : n.toNat = d.length) (hd : d.length ≤ 900001) (hr : r.toNat + d.length ≤ 0x600000) (sl : slice N r.toNat d.length = d) (small : s.ne.toNat + d.length < 2 ^ 32) :
    ∃ N', Made (j + 1) M (puts' r n s) N' ∧ Acc (puts' r n s) N' (A ++ d) ∧ Out N N' ∧ (puts' r n s).ne.toNat = s.ne.toNat + d.length := by
  have ne : (puts' r n s).ne.toNat = s.ne.toNat + d.length := by show (s.ne + n).toNat = _; rw [UInt64.toNat_add, hn]; omega
  obtain ⟨a1, a2, a3⟩ := acc_next (s' := puts' r n s) a ne (by omega)
  refine ⟨_, ?_, a1, a2, ne⟩
  by_cases q : 900000 < s.ne
  · rw [if_pos q]; exact (h.same (s' := puts' r n s) (by rw [puts_o, if_pos q]) rfl).more (Nat.le_succ _)
  · rw [if_neg q]; obtain ⟨b1, b2⟩ := a3 q
    have := h.copy r (rES + s.ne) n (s' := puts' r n s) (by rw [puts_o, if_neg q]) rfl (by omega) (.inl (by omega)) (.inr (.inl (by omega)))
    rw [hn, sl] at this; exact this
/-- `puts'` of bytes that the answer has itself; `s1`: with them -/
theorem puts_body {j M s N} (h : Made j M s N) {A d : Text} (a : Acc s N A) {s1 : C} (hb : s1.b = s.b ++ d) (ho : s1.o = s.o) (he : s1.ne = s.ne) (hs : s.b.length + d.length ≤ 0x40000) (small : s.ne.toNat + d.length < 2 ^ 32) :
    ∃ N', Made (j + 1) M (puts' (bODY + len s.b) (len s1.b - len s.b) s1) N' ∧ Acc (puts' (bODY + len s.b) (len s1.b - len s.b) s1) N' (A ++ d) ∧ Out N N' ∧ (puts' (bODY + len s.b) (len s1.b - len s.b) s1).ne.toNat = s.ne.toNat + d.length := by
  have hn : (len s1.b - len s.b).toNat = d.length := by
    have a := Parse.len_eq (x := s1.b) (by rw [hb]; simp; omega); have b := Parse.len_eq (x := s.b) (by omega); rw [hb] at a
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hb, a, b]; simp)), hb, a, b]; simp
  generalize hs' : puts' (bODY + len s.b) (len s1.b - len s.b) s1 = s'
  have o' : s'.o = if 900000 < s.ne then s.o else cp (bODY + len s.b) (rES + s.ne) (len s1.b - len s.b) s.o := by rw [← hs', ← he, ← ho]; rfl
  have b' : s'.b = s1.b := by rw [← hs']; rfl
  have ne : s'.ne.toNat = s.ne.toNat + d.length := by rw [← hs']; show (s1.ne + _).toNat = _; rw [UInt64.toNat_add, hn, he]; omega
  have sz : (s.b ++ d).length ≤ 0x100000 := by simp; omega
  obtain ⟨a1, a2, a3⟩ := acc_next (s' := s') a ne (by omega)
  refine ⟨_, ?_, a1, a2, ne⟩
  by_cases q : 900000 < s.ne
  · rw [if_pos q]; exact (h.grow d (by rw [o', if_pos q]) (b'.trans hb) sz).more (Nat.le_succ _)
  · rw [if_neg q]; obtain ⟨b1, b2⟩ := a3 q
    exact h.put' (rES + s.ne) d sz (by rw [o', if_neg q, b']) (b'.trans hb) (.inr (.inl (by omega)))
end Call
