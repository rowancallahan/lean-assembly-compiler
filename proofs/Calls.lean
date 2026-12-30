-- SPDX-License-Identifier: GPL-2.0-only
import Moves
/-! # The record that runs a program -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
/-- a change of the memory outside of what `At` speaks of -/
theorem At.other {F P s r p c c'} (h : At F P s r p c) (e : ∀ i, Steady i ∨ (Code.W ≤ i ∧ i < Code.W + Base.size) ∨ (V ≤ i ∧ i < V + 8) ∨ (V + 216 ≤ i ∧ i < V + 224) ∨ (p ≤ i ∧ i < p + r.length) → c'.mem i = c.mem i) : At F P s r p c' := by
  obtain ⟨H, M, p1, p2, lo, hi, R⟩ := h
  exact ⟨H.move fun i hi => e i (.inl hi), fun i hi => by rw [e _ (.inr (.inl (by omega)))]; exact M i hi, by rw [← p1]; exact ld_congr fun i i1 i2 => e i (.inr (.inr (.inl ⟨i1, i2⟩))),
    by rw [← p2]; exact ld_congr fun i i1 i2 => e i (.inr (.inr (.inr (.inl ⟨i1, by omega⟩)))), lo, hi, by rw [slice_congr fun i i1 i2 => e i (.inr (.inr (.inr (.inr ⟨i1, i2⟩))))]; exact R⟩
def runCode : List Ins := [.cmpi 8 MANY, .jcc atLeast stop, .cmpi 1 1048577, .jcc atLeast stop, .st 11 8 8, .num 9 TABLE, .mov 0 8, .shl 0 3, .add 9 0]
def startCode : List Ins := [.ld 9 9 0, .num 7 Code.W, .mov 6 1, .num 2 WORK, .num 4 TOP, .mov 0 8, .num 8 (Code.W + 0x200000), .cmpi 0 15, .jcc unequal 203]
theorem at_run : behind Code.run = runCode ++ (startCode ++ ([.num 8 REC, .lab 203] ++ behind 203)) := by decide +kernel
theorem at_203 : behind 203 = [.adr 15 Code.back, .jr 9] ++ (behind 203).drop 2 := by decide +kernel
def backCode : List Ins := List.flatten [vars, [.ld 8 11 8, .num 3 (Code.W + 0x1200000), .cmpi 8 15, .jcc equal 204, .cmpi 7 0, .jcc equal 205, .cmpi 7 (4294967296 - 1), .jcc equal 206, .cmpi 7 (4294967296 - 2), .jcc equal 206, .cmpi 7 1, .jcc unequal stop, .cmpi 6 0, .jcc unequal stop, .lab 205]]
def code205 : List Ins := [.num 0 0, .st 3 0 0, .st 3 8 6, .jmp loop]
def code206 : List Ins := [.num 0 1, .st 3 0 0, .num 0 0, .st 3 8 0, .jmp loop]
def code204 : List Ins := [.cmpi 7 0, .jcc unequal stop, .cmpi 6 0, .jcc equal stop, .num 3 REC, .st 11 0 3, .add 3 6, .st 11 216 3, .jmp loop]
theorem at_back : behind Code.back = backCode ++ behind 205 := by decide +kernel
theorem at_205 : behind 205 = code205 ++ (behind 205).drop code205.length := by decide +kernel
theorem at_206 : behind 206 = code206 ++ (behind 206).drop code206.length := by decide +kernel
theorem at_204 : behind 204 = code204 ++ (behind 204).drop code204.length := by decide +kernel
/-- the two cells: did it give up, and how many bytes did it give -/
theorem cells_ok {s r p c sc t} (T : At F P s r p c) (x : UInt64) (n : Nat) (hn : n < 2 ^ 63) (g : Nat) (hg : x = UInt64.ofNat g) (g' : g < 2 ^ 63) (y : UInt64) (hy : y = UInt64.ofNat n) (q : Nat → UInt64) (z)
    (k : ∀ c', At F P { s with mem := cell (cell s.mem 0 g) 1 n } r p c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩) :
    Leads F P Good Q ⟨behind loop, ⟨q, z, write (write c.mem 2183135232 (word x)) 2183135240 (word y)⟩, sc, t⟩ := by
  refine k _ ?_
  have T1 := T.move (c' := ⟨q, z, write c.mem 2183135232 (word x)⟩) (CELLS + 8 * 0) (word x) (by rw [word_len]; decide) rfl
  have T2 := T1.move (c' := ⟨q, z, write (write c.mem 2183135232 (word x)) 2183135240 (word y)⟩) (CELLS + 8 * 1) (word y) (by rw [word_len]; decide) rfl
  subst hg hy; unfold cell; rw [eight_eq _ (by omega), eight_eq _ (by omega)]; exact T2
theorem back_ok {s r p c c' sc t A o} {x : List UInt8} (T : At F P s r p c) (hs : (A = 15 ∧ ∀ y l, P.sem 15 x ≠ some (y :: l)) → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩) {a : UInt64} (ha : a.toNat = A) (ho : A ≠ 15 ∧ o = 2166358016 ∨ A = 15 ∧ o = 2197815296)
    (h8 : ld8 c.mem 2200961032 = a)
    (k1 : A ≠ 15 → ∀ c', At F P (match P.sem A x with | none => { s with mem := cell (cell s.mem 0 1) 1 0 } | some l => { s with mem := cell (cell (write s.mem OUT l) 0 0) 1 l.length }) r p c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩)
    (k2 : A = 15 → ∀ l c', P.sem 15 x = some l → l ≠ [] → At F P s l REC c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩)
    (R : Gave (P.sem A x) o c.mem c') : Leads F P Good Q ⟨behind Code.back, c', sc, t⟩ := by
  have q15 : (a = 15) = (A = 15) := propext ⟨fun e => by rw [← ha, e]; rfl, fun e => UInt64.toNat_inj.1 (by rw [ha, e]; rfl)⟩
  have ho' : o = 2166358016 ∨ o = 2197815296 := by omega
  rw [at_back]; apply does; unfold backCode
  cases e : P.sem A x with
  | none =>
    rw [e] at R k1; obtain ⟨m, st⟩ := R
    have T' : At F P s r p c' := ⟨by rw [m]; exact T.home, by rw [m]; exact T.mem, by rw [m]; exact T.ptr, by rw [m]; exact T.stop, T.lo, T.hi, by rw [m]; exact T.recs⟩
    rw [← m] at h8; have V' := T'.home.voice
    have n0 : c'.reg 7 ≠ 0 := by rcases st with e | e <;> rw [e] <;> decide
    have l6 : ∀ (g : Nat → UInt64) z, g 3 = 2183135232 → A ≠ 15 → Leads F P Good Q ⟨behind 206, ⟨g, z, c'.mem⟩, sc, t⟩ := fun g z g3 ne => by
      rw [at_206]; apply does; unfold code206; walk [g3]
      exact ⟨by decide +kernel, cells_ok T' 1 0 (by decide) 1 rfl (by decide) 0 rfl _ _ (k1 ne)⟩
    walk [h8, q15, n0]
    refine ⟨fun e15 => ⟨by decide +kernel, ?_⟩, fun ne => ⟨fun _ => ⟨by decide +kernel, l6 _ _ rfl ne⟩, fun n1 => ⟨fun _ => ⟨by decide +kernel, l6 _ _ rfl ne⟩, fun n2 => (st.elim n1 n2).elim⟩⟩⟩
    rw [at_204]; apply does; unfold code204; walk [n0]
    exact ⟨by decide +kernel, hs ⟨e15, fun y l h => by rw [← e15, e] at h; cases h⟩ _ V'⟩
  | some l =>
    rw [e] at R k1; obtain ⟨len, m, st, n⟩ := R
    have h8' : ld8 c'.mem 2200961032 = a := by rw [m, ld_other _ _ _ _ (by omega)]; exact h8
    have out : ∀ i, i < 2166358016 ∨ 2199912448 ≤ i ∨ (A = 15 ∧ i < 2197815296) → c'.mem i = c.mem i := fun i hi => by rw [m]; exact write_off _ _ _ _ (by omega)
    have H' : Home F P c'.mem := T.home.move fun i hi => out i (by unfold Steady at hi; nums at hi; omega)
    have V' := H'.voice
    have s0 : l ≠ [] → c'.reg 7 = 0 := fun h => by rw [st, if_neg h]
    have s1 : l = [] → c'.reg 7 = 1 := fun h => by rw [st, if_pos h]
    have n6 : l = [] → c'.reg 6 = 0 := fun h => by rw [n, h]; rfl
    have l5 : ∀ (g : Nat → UInt64) z, g 3 = 2183135232 → g 6 = c'.reg 6 → A ≠ 15 → Leads F P Good Q ⟨behind 205, ⟨g, z, c'.mem⟩, sc, t⟩ := fun g z g3 g6 ne => by
      have T' : At F P { s with mem := write s.mem OUT l } r p c' := T.move OUT l (by simp only [Base.size, OUT]; omega) (by rw [m]; congr 1; simp only [OUT]; nums; omega)
      rw [at_205]; apply does; unfold code205; walk [g3, g6]
      exact ⟨by decide +kernel, cells_ok T' 0 l.length (by omega) 0 rfl (by decide) _ n _ _ (k1 ne)⟩
    walk [h8', q15]
    refine ⟨fun e15 => ⟨by decide +kernel, ?_⟩, fun ne => ?_⟩
    · have o2 : o = 2197815296 := by omega
      rw [at_204]; apply does; unfold code204
      have n6' : c'.reg 6 = 0 → l = [] := fun h => by rw [n] at h; have := congrArg UInt64.toNat h; simp at this; exact List.length_eq_zero_iff.1 (by omega)
      walk []
      have none' : l = [] → A = 15 ∧ ∀ y l, P.sem 15 x ≠ some (y :: l) := fun z => ⟨e15, fun y l' h => by rw [← e15, e, z] at h; cases h⟩
      refine ⟨fun z => ⟨fun z6 => ⟨by decide +kernel, hs (none' (n6' z6)) _ V'⟩, fun z6 => ⟨by decide +kernel, ?_⟩⟩, fun z => ⟨by decide +kernel, hs (none' (Classical.byContradiction fun h => z (s0 h))) _ V'⟩⟩
      refine k2 e15 l _ (e15 ▸ e) (fun h => z6 (n6 h)) ⟨H'.move fun i hi => ?_, fun i hi => ?_, ?_, ?_, Nat.le_refl _, by nums; omega, ?_⟩
      all_goals simp only
      · unfold Steady at hi; nums at hi; rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      · simp only [Base.size] at hi; rw [write_off _ _ _ _ (by rw [word_len]; nums; omega), write_off _ _ _ _ (by rw [word_len]; nums; omega), out _ (.inr (.inr ⟨e15, by nums; omega⟩))]; exact T.mem i hi
      · nums; rw [ld_other' _ _ _ _ (by omega), ld_same]; rfl
      · nums; rw [ld_same, n]; simp
      · nums; rw [slice_other _ _ _ _ _ (by omega), slice_other _ _ _ _ _ (by omega), m, o2]; exact slice_write ..
    · by_cases le : l = []
      · have z1 := s1 le; have z6 := n6 le; simp [ne, z1, z6]; exact l5 _ _ rfl rfl ne
      · have z0 := s0 le; simp [ne, z0]; exact ⟨by decide +kernel, l5 _ _ rfl rfl ne⟩
theorem run_ok {s r p c sc t} (G : Got F P s r p c) (hs : ¬(nat4 (r.take 16) 4 ≤ 1048576 ∧ nat4 (r.take 16) 0 < MANY) ∨ (nat4 (r.take 16) 0 = 15 ∧ ∀ y l, P.sem 15 (slice s.mem 0 (nat4 (r.take 16) 4)) ≠ some (y :: l)) → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩)
    (k1 : nat4 (r.take 16) 0 ≠ 15 → nat4 (r.take 16) 4 ≤ 1048576 ∧ nat4 (r.take 16) 0 < MANY → ∀ c', At F P (match P.sem (nat4 (r.take 16) 0) (slice s.mem 0 (nat4 (r.take 16) 4)) with
      | none => { s with mem := cell (cell s.mem 0 1) 1 0 } | some l => { s with mem := cell (cell (write s.mem OUT l) 0 0) 1 l.length }) (r.drop 16) (p + 16) c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩)
    (k2 : nat4 (r.take 16) 0 = 15 → nat4 (r.take 16) 4 ≤ 1048576 ∧ nat4 (r.take 16) 0 < MANY → ∀ l c', P.sem 15 (slice s.mem 0 (nat4 (r.take 16) 4)) = some l → l ≠ [] → At F P s l REC c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩) :
    Leads F P Good Q ⟨behind Code.run, c, sc, t⟩ := by
  obtain ⟨T, -, a, b, -, -, -, o⟩ := G; have V' := T.home.voice
  generalize nat4 (r.take 16) 0 = A at *; generalize nat4 (r.take 16) 4 = B at *
  rw [at_run]; apply does; unfold runCode
  have e8 : A < MANY → ((2147491840 : UInt64) + c.reg 8 <<< 3).toNat = 2147491840 + 8 * A := fun h => by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  replace o : c.reg 11 = 2200961024 := by rw [o]; decide
  walk [o]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, a, b, UInt64.reduceToNat]
  refine ⟨fun q => ⟨by decide +kernel, hs (.inl (by omega)) _ V'⟩, fun h => ⟨fun q => ⟨by decide +kernel, hs (.inl (by omega)) _ V'⟩, fun h2 => ?_⟩⟩
  have T1 := T.other (c' := ⟨c.reg, none, write c.mem 2200961032 (word (c.reg 8))⟩) (fun i hi => write_off _ _ _ _ (by
    rw [word_len]; unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; omega))
  have tb := T1.home.table A h; simp only at tb
  have e9 := e8 h
  generalize hz : (2147491840 : UInt64) + c.reg 8 <<< 3 = z at *
  nums at tb
  have go : ∀ (c' : Cpu) o, (A ≠ 15 ∧ o = 2166358016 ∨ A = 15 ∧ o = 2197815296) → c'.mem = write c.mem 2200961032 (word (c.reg 8)) → c'.reg 9 = P.at' A → c'.reg 7 = 2164260864 → c'.reg 6 = c.reg 1 → c'.reg 2 = 2281701376 → c'.reg 4 = 2684354560 → c'.reg 8 = UInt64.ofNat o → Leads F P Good Q ⟨behind 203, c', sc, t⟩ := by
    intro c' o ho m r9 r7 r6 r2 r4 r8
    rw [at_203]; apply does; walk []
    refine .run (k := A) (n := B) (o := o) h (by exact r9) (by omega) (by rw [show UInt64.ofNat Code.W = 2164260864 by decide]; exact r7) (by show c'.reg 6 = _; rw [r6]; exact ofNat_nat _ _ b) (by rw [show UInt64.ofNat WORK = 2281701376 by decide]; exact r2) (by rw [show UInt64.ofNat TOP = 2684354560 by decide]; exact r4) (by exact r8) (by nums; omega) rfl ?_
    intro c'' R; unfold Ran at R; rw [m] at R
    have in' : slice (write c.mem 2200961032 (word (c.reg 8))) Code.W B = slice s.mem 0 B := slice_W T1 0 B (by simp only [Base.size]; omega)
    rw [in'] at R
    exact back_ok T1 (fun q => hs (.inr q)) a ho (ld_same ..) (fun i => k1 i (by omega)) (fun i => k2 i (by omega)) R
  apply does; unfold startCode; walk [e9, tb]
  have q15 : ∀ c' : Cpu, (c.reg 8 = 15) = (A = 15) := fun _ => propext ⟨fun e => by rw [← a, e]; rfl, fun e => UInt64.toNat_inj.1 (by rw [a, e]; rfl)⟩
  rw [q15 c]
  refine ⟨fun _ => ⟨fun e => ?_, fun e => ⟨by decide +kernel, go _ 2166358016 (.inl ⟨e, rfl⟩) rfl rfl rfl rfl rfl rfl rfl⟩⟩, by omega⟩
  refine .through (l := [.num 8 2197815296, .lab 203]) rfl ?_
  exact go _ 2197815296 (.inr ⟨e, rfl⟩) rfl rfl rfl rfl rfl rfl rfl
end Asm
