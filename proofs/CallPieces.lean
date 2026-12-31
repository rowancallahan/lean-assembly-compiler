-- SPDX-License-Identifier: GPL-2.0-only
import CallGrow
/-! # nano/next/call.lean: what one run adds to the output: asa cut fold hex iconv strings; head tail, with titles; cksum sha256sum, with the name behind -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW puts_eq)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
abbrev Each (c : UInt64) : Prop := c = 101 ∨ c = 116 ∨ c = 110 ∨ c = 115
def gapOf (c : UInt64) : Text := if c = 115 then txt "  " else txt " "
/-- what the file `n` adds, if the tool gives `o` for it; `sev`: there are several, `fst`: it is the first one -/
def piece (c : UInt64) (sev fst : Bool) (n o : Text) : Text :=
  if c = 116 ∧ sev = true then ((if fst then [] else [10]) ++ txt "==> " ++ n ++ txt " <==\n") ++ o else if c = 110 ∨ c = 115 then o.dropLast ++ (gapOf c ++ n ++ [10]) else o
def pieces (c : UInt64) (sev : Bool) : List (Text × Text) → Bool → Text
  | [], _ => []
  | (n, o) :: l, fst => piece c sev fst n o ++ pieces c sev l false
theorem pieces_snoc (c : UInt64) (sev : Bool) (l : List (Text × Text)) (n o : Text) : ∀ fst, pieces c sev (l ++ [(n, o)]) fst = pieces c sev l fst ++ piece c sev (fst && l.isEmpty) n o := by
  induction l with
  | nil => intro fst; simp [pieces]
  | cons p l ih => intro fst; obtain ⟨m, u⟩ := p; simp only [List.cons_append, pieces, ih, Bool.false_and, List.isEmpty_cons, Bool.and_false, List.append_assoc]
theorem piece_len (c sev fst n o) : (piece c sev fst n o).length ≤ o.length + n.length + 12 := by
  have a : (txt "==> ").length = 4 := by decide
  have b : (txt " <==\n").length = 5 := by decide
  have d : (gapOf c).length ≤ 2 := by unfold gapOf; split <;> decide
  unfold piece; split
  · simp only [List.length_append, a, b]; split <;> simp <;> omega
  · split
    · simp only [List.length_append, List.length_dropLast, List.length_cons, List.length_nil]; omega
    · omega
theorem piece_ge (c sev fst n o) : o.length ≤ (piece c sev fst n o).length := by
  have d : 1 ≤ (gapOf c).length := by unfold gapOf; split <;> decide
  unfold piece; split
  · simp only [List.length_append]; omega
  · split
    · simp only [List.length_append, List.length_dropLast, List.length_cons, List.length_nil]; omega
    · omega
theorem part_eq {x : List UInt8} {n q c : UInt64} {g : Buf} {s : C} (hc : Each c) (kg : kIND g = c) : part x n q g s =
    if c = 116 ∧ 1 < mANY g then
      (let b := puts (cut (len' x) x s.cu (past x s.cu - 1) (puts (if s.th = 0 then s.b else put s.b 10) "==> ")) " <==\n"
       puts' (rAW + 1) (n - 1) (puts' (bODY + len s.b) (len b - len s.b) { s with th := s.th + 1, b := b }))
    else if c = 110 ∨ c = 115 then
      (let b := put (cut (len' x) x s.cu (past x s.cu - 1) (if c = 115 then puts s.b "  " else puts s.b " ")) 10
       puts' (bODY + len s.b) (len b - len s.b) (puts' (rAW + 1) (n - 2) { s with th := s.th + 1, b := b }))
    else puts' (rAW + 1) (n - 1) { s with th := s.th + 1 } := by
  unfold part; dsimp only; rw [kg]
  rcases hc with rfl | rfl | rfl | rfl <;> simp only [show ((101 : UInt64) == 119) = false from rfl, show ((116 : UInt64) == 119) = false from rfl, show ((110 : UInt64) == 119) = false from rfl, show ((115 : UInt64) == 119) = false from rfl, show ((101 : UInt64) == 116) = false from rfl, show ((116 : UInt64) == 116) = true from rfl, show ((110 : UInt64) == 116) = false from rfl, show ((115 : UInt64) == 116) = false from rfl,
    show ((101 : UInt64) == 110) = false from rfl, show ((116 : UInt64) == 110) = false from rfl, show ((110 : UInt64) == 110) = true from rfl, show ((115 : UInt64) == 110) = false from rfl, show ((101 : UInt64) == 115) = false from rfl, show ((116 : UInt64) == 115) = false from rfl, show ((110 : UInt64) == 115) = false from rfl, show ((115 : UInt64) == 115) = true from rfl,
    show ((101 : UInt64) = 116) = False from eq_false (by decide), show ((110 : UInt64) = 116) = False from eq_false (by decide), show ((115 : UInt64) = 116) = False from eq_false (by decide), show ((101 : UInt64) = 110) = False from eq_false (by decide), show ((116 : UInt64) = 110) = False from eq_false (by decide), show ((101 : UInt64) = 115) = False from eq_false (by decide), show ((116 : UInt64) = 115) = False from eq_false (by decide), show ((110 : UInt64) = 115) = False from eq_false (by decide), show ((115 : UInt64) = 110) = False from eq_false (by decide),
    Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true, if_false, if_true, false_and, true_and, or_false, false_or, true_or, or_true, beq_iff_eq, decide_eq_true_eq]
/-- **a run is over: its output comes behind the others**, with its title or its name -/
theorem part_ok {x : List UInt8} {e n q c : UInt64} {g : Buf} {s : C} (hc : Each c) (kg : kIND g = c) (hl : x.length < 2 ^ 32) {nm : Text} (nmd : Named x e s.cu nm) (cu0 : s.cu ≠ 0) (ln : nm.length ≤ 60000) {M N : Mem} (hM : Made 0 M s N) (hb : s.b = []) {A : Text} (a : Acc s N A) {st : UInt8} {o : Text} (ho : slice N rAW.toNat (st :: o).length = st :: o) (lo : o.length ≤ 900000) (hn : n.toNat = o.length + 1) (ne : c = 110 ∨ c = 115 → o ≠ []) (small : s.ne.toNat + 960100 < 2 ^ 32) :
    ∃ ne' o' b' N', part x n q g s = { s with th := s.th + 1, ne := ne', o := o', b := b' } ∧ Made 2 M (part x n q g s) N' ∧ Acc (part x n q g s) N' (A ++ piece c (decide (1 < mANY g)) (decide (s.th = 0)) nm o) ∧ Out N N' ∧ ne'.toNat ≤ s.ne.toNat + 960100 ∧ b'.length ≤ 60012 := by
  have r2 : rAW.toNat = 0x200000 := rfl
  have r21 : (rAW + 1).toNat = 0x200001 := rfl
  have sg := nmd.seg hl
  unfold endOf at sg; rw [if_neg (by simpa using cu0)] at sg
  have sl : slice N 0x200001 o.length = o := by
    have := ho; rw [r2, show (st :: o).length = 1 + o.length by simp; omega, Base.slice_append] at this
    exact (List.cons.inj (this : [N 0x200000] ++ _ = st :: o)).2
  have n1 : (n - 1).toNat = o.length := by rw [sub_nat (by rw [hn]; show 1 ≤ _; omega), hn]; rfl
  rw [part_eq hc kg]
  by_cases c1 : c = 116 ∧ 1 < mANY g
  · rw [if_pos c1]; dsimp only
    rw [cut_at sg, puts_eq _ " <==\n" (txt " <==\n") rfl, puts_eq _ "==> " (txt "==> ") rfl]
    generalize hB : (((if s.th = 0 then s.b else put s.b 10) ++ txt "==> ") ++ nm) ++ txt " <==\n" = B
    have hB' : B = s.b ++ ((if decide (s.th = 0) then [] else [10]) ++ txt "==> " ++ nm ++ txt " <==\n") := by
      rw [← hB, hb]; by_cases q : s.th = 0 <;> simp [q, put_eq]
    have dl : ((if decide (s.th = 0) then [] else [10]) ++ txt "==> " ++ nm ++ txt " <==\n").length ≤ nm.length + 10 := by
      have a : (txt "==> ").length = 4 := by decide
      have b : (txt " <==\n").length = 5 := by decide
      simp only [List.length_append, a, b]; split <;> simp <;> omega
    obtain ⟨N1, p1, p2, p3, p4⟩ := puts_body hM a (s1 := { s with th := s.th + 1, b := B }) hB' rfl rfl (by rw [hb]; show 0 + _ ≤ _; omega) (by omega)
    obtain ⟨N2, q1, q2, q3, q4⟩ := puts_mem p1 p2 (rAW + 1) (n - 1) n1 (by omega) (by omega) (by rw [r21, Base.slice_congr (w := N) (w' := N1) (fun i i1 i2 => p3 i (.inl (by omega)))]; exact sl) (by rw [p4]; omega)
    refine ⟨_, _, B, N2, rfl, q1, ?_, p3.trans q3, Nat.le_trans (Nat.le_of_eq q4) (by rw [p4]; omega), ?_⟩
    · unfold piece; rw [if_pos ⟨c1.1, by simpa using c1.2⟩, ← List.append_assoc]; exact q2
    · rw [hB', hb]; show ([] ++ _ : Text).length ≤ _; rw [List.nil_append]; omega
  · rw [if_neg c1]
    have np : ¬ (c = 116 ∧ decide (1 < mANY g) = true) := fun q => c1 ⟨q.1, by simpa using q.2⟩
    by_cases c2 : c = 110 ∨ c = 115
    · rw [if_pos c2]; dsimp only
      have oe := List.dropLast_concat_getLast (ne c2)
      have n2 : (n - 2).toNat = o.dropLast.length := by
        have := List.length_pos_iff.2 (ne c2); rw [sub_nat (by rw [hn]; show 2 ≤ _; omega), hn, List.length_dropLast]; show _ + 1 - 2 = _; omega
      have g1 : (if c = 115 then puts s.b "  " else puts s.b " ") = s.b ++ gapOf c := by unfold gapOf; split; exact puts_eq _ _ _ rfl; exact puts_eq _ _ _ rfl
      rw [g1, cut_at sg, put_eq, show (10 : UInt64).toUInt8 = 10 from rfl]
      generalize hB : (s.b ++ gapOf c ++ nm) ++ [10] = B
      have hB' : B = s.b ++ (gapOf c ++ nm ++ [10]) := by rw [← hB]; simp
      have dl : (gapOf c ++ nm ++ [10]).length ≤ nm.length + 3 := by
        have d : (gapOf c).length ≤ 2 := by unfold gapOf; split <;> decide
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have dd : o.dropLast.length ≤ 900000 := by rw [List.length_dropLast]; omega
      have sd : slice N (rAW + 1).toNat o.dropLast.length = o.dropLast := by
        rw [r21]; have := sl; rw [show o.length = o.dropLast.length + 1 by have := List.length_pos_iff.2 (ne c2); rw [List.length_dropLast]; omega, Base.slice_append] at this
        have k := congrArg (List.take o.dropLast.length) this
        rw [List.take_left' (Base.slice_len _ _ _)] at k; rw [k, List.length_dropLast, ← List.dropLast_eq_take]
      obtain ⟨N1, p1, p2, p3, p4⟩ := puts_mem (s := { s with th := s.th + 1 }) (hM.same rfl rfl) (a.same rfl (fun _ _ _ => rfl)) (rAW + 1) (n - 2) n2 (by omega) (by omega) sd (by show s.ne.toNat + _ < _; omega)
      have p4 : (puts' (rAW + 1) (n - 2) { s with th := s.th + 1 }).ne.toNat = s.ne.toNat + o.dropLast.length := p4
      obtain ⟨N2, q1, q2, q3, q4⟩ := puts_body p1 p2 (s1 := puts' (rAW + 1) (n - 2) { s with th := s.th + 1, b := B }) (d := gapOf c ++ nm ++ [10]) hB' rfl rfl (by show s.b.length + _ ≤ _; rw [hb]; show 0 + _ ≤ _; omega) (by omega)
      refine ⟨_, _, B, N2, rfl, q1, ?_, p3.trans q3, Nat.le_trans (Nat.le_of_eq q4) (by rw [p4]; omega), ?_⟩
      · unfold piece; rw [if_neg np, if_pos c2, ← List.append_assoc]; exact q2
      · rw [hB', hb, List.nil_append]; omega
    · rw [if_neg c2]
      obtain ⟨N2, q1, q2, q3, q4⟩ := puts_mem (s := { s with th := s.th + 1 }) (hM.same rfl rfl) (a.same rfl (fun _ _ _ => rfl)) (rAW + 1) (n - 1) n1 (by omega) (by omega) sl (by show s.ne.toNat + _ < _; omega)
      refine ⟨_, _, s.b, N2, rfl, q1.more (by decide), ?_, q3, Nat.le_trans (Nat.le_of_eq q4) (by show s.ne.toNat + _ ≤ _; omega), by rw [hb]; exact Nat.zero_le _⟩
      unfold piece; rw [if_neg np, if_neg c2]; exact q2
end Call
