-- SPDX-License-Identifier: GPL-2.0-only
import CarryAll
/-! # rounds.lean: a round, and all of them -/
namespace Carry
open Code Base Asm Files
open Fat (le)
variable {E : Env} {data : List UInt8} {op : Nat} {T : List Order → Prop}
/-- from the input `x` on, the rounds write only orders that are right (`T`), and then it is over; or they write nothing, and give the content of a file, a right one (`R`) -/
def Sure (E : Env) (data : List UInt8) (T : List Order → Prop) (R : List UInt8 → Prop) (x : List UInt8) : Prop := ∀ j os e, strikes' E.prog E.disk data j x = some (os, e) → (e = .over 0 ∧ T os) ∨ (os = [] ∧ ∃ z, e = .got z ∧ R z)
theorem Sure.round {R : List UInt8 → Prop} {x o : List UInt8} (S : Sure E data T R x) (h : E.prog x = some o) {l os e} (ha : act E.disk data o.length (o.drop (4 + le o 0 4)) = (l, os, e)) :
    (os ≠ [] → e = .over 0 ∧ T os) ∧ (os = [] → e = .over 0 → T []) ∧ (os = [] → e = .more → Sure E data T R ((o.drop 4).take (le o 0 4) ++ l.flatMap E.disk)) ∧ (∀ x, e = .got x → R x) ∧ e ≠ .lost := by
  have many : os ≠ [] → e = .over 0 ∧ T os := fun n => by
    refine (S 1 os e ?_).resolve_right fun q => n q.1
    unfold strikes'; rw [h]; dsimp only; rw [ha]
    split
    · rename_i q; cases q; exact absurd rfl n
    · rename_i q; cases q; exact absurd rfl n
    · rename_i q; cases q; exact absurd rfl n
    · rename_i q; cases q; exact absurd rfl n
    · rename_i q; cases q; exact absurd rfl n
    · rename_i q; cases q; rfl
  refine ⟨many, fun n m => ?_, fun n m j os' e' g => ?_, fun z m => ?_, fun m => ?_⟩
  · subst n m; refine ((S 1 [] (.over 0) ?_).resolve_right fun ⟨_, _, q, _⟩ => by cases q).2; unfold strikes'; rw [h]; dsimp only; rw [ha]; rfl
  · subst n m; refine S (j + 1) os' e' ?_; unfold strikes'; rw [h]; dsimp only; rw [ha]; exact g
  · have n : os = [] := Classical.byContradiction fun n => by have := (many n).1; rw [m] at this; cases this
    subst n m; obtain ⟨q, _⟩ | ⟨_, _, q, r⟩ := S 1 [] (.got z) (by unfold strikes'; rw [h]; dsimp only; rw [ha])
    · cases q
    · cases q; exact r
  · have n : os = [] := Classical.byContradiction fun n => by have := (many n).1; rw [m] at this; cases this
    subst n m; obtain ⟨q, _⟩ | ⟨_, _, q, _⟩ := S 1 [] .lost (by unfold strikes'; rw [h]; dsimp only; rw [ha])
    · cases q
    · cases q
def startCode : List Ins := [.num 3 Rounds.V, .num 7 Rounds.INPUT, .mov 6 12, .sub 6 7, .num 2 Rounds.WORK, .num 4 Rounds.TOP, .num 8 Rounds.OUTPUT, .adr 15 Rounds.back, .ld 1 3 88, .jr 1]
def gotCode : List Ins := List.flatten [[.num 3 Rounds.V, .cmpi 7 2, .jcc atLeast Rounds.long, .num 5 Rounds.OUTPUT, .mov 14 5, .add 14 6, .ld 1 5 0], Code.low 1, [.cmpi 1 (Rounds.FULL + 1), .jcc atLeast Rounds.broken, .lea 6 5 4, .mov 5 6, .add 5 1, .cmp 14 5, .jcc below Rounds.broken, .num 7 Rounds.INPUT, .adr 15 23, .jmp Rounds.copy]]
theorem at_round : behind Rounds.round = startCode ++ (behind Rounds.round).drop startCode.length := by decide +kernel
theorem at_back : behind Rounds.back = gotCode ++ (behind Rounds.back).drop gotCode.length := by decide +kernel
theorem at_23 : behind 23 = [.mov 12 7, .lab Rounds.record] ++ behind Rounds.record := by decide +kernel
/-- **all rounds**, from the input `x` on -/
theorem rounds_ok {Good : List Order → Prop} {Q : World → Prop} {R : List UInt8 → Prop} (tg : ∀ L, Fine T L → Good L) (tq : ∀ w, Last E T w → Q w) (cont : ∀ k x c', R x → Again E x op c' → Leads E Good Q ⟨behind 48, c', [], false, k⟩) (k : Nat) : ∀ {c x q}, Sure E data T R x → Home E data op c.mem → (c.reg 12).toNat = q → 2185232384 ≤ q → q ≤ 2186280960 → slice c.mem 2185232384 (q - 2185232384) = x → Leads E Good Q ⟨behind Rounds.round, c, [], false, k⟩ := by
  induction k with
  | zero =>
    intro c x q S H h12 q1 q2 sl
    have a := H.nano
    rw [at_round]; apply does; unfold startCode; steps [a]
    exact .last (by simp)
  | succ k ih =>
    intro c x q S H h12 q1 q2 sl
    have a := H.nano
    have now : Fine T [] := .inl rfl
    rw [at_round]; apply does; unfold startCode; steps [a]
    have n6 : (c.reg 12 - 2185232384).toNat = q - 2185232384 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h12]; exact q1), h12]; rfl
    refine .run (n := q - 2185232384) (.inl rfl) (by simp) (by omega) (by simp; rfl) (by simp only [Nat.reduceEqDiff, reduceIte]; exact ofNat_nat _ _ n6) (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp) fun c' R => ?_
    simp only [Rounds.INPUT, Rounds.OUTPUT] at R; rw [sl] at R
    rw [at_back]; apply does; unfold gotCode
    cases hp : E.prog x with
    | none =>
      rw [hp] at R; obtain ⟨m, r7⟩ := R
      have big : (2 : UInt64) ≤ c'.reg 7 := by rcases r7 with r | r <;> rw [r] <;> decide
      steps [big]
      exact ⟨by decide +kernel, long_ok (data := data) (op := op) (by simp only; rw [m]; exact H) (by simp) fun w e r l _ => tq w (.big e (.inr (.inl r)) l now)⟩
    | some o =>
      rw [hp] at R; obtain ⟨ol, m, r7, r6⟩ := R
      have small : ¬ (2 : UInt64) ≤ c'.reg 7 := by rw [r7]; split <;> decide
      have H1 : Home E data op c'.mem := by rw [m]; exact H.write (.inl ⟨by omega, by omega⟩)
      have w8 := ld_half c'.mem 2181038080 _ rfl
      have e14 : (2181038080 + c'.reg 6).toNat = 2181038080 + o.length := by rw [r6, UInt64.toNat_add]; simp; omega
      generalize hs : (ld8 c'.mem 2181038080 <<< 32 >>> 32) = s at w8
      have sl32 := nat4_lt (slice c'.mem 2181038080 8) 0; rw [← w8.1] at sl32
      have e5 : (2181038084 + s).toNat = 2181038084 + s.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      steps [small, hs, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, e14, e5]
      refine ⟨fun _ => ⟨by decide +kernel, broken_ok (by exact H1) (by simp) fun w e r l _ => tq w (.big e (.inl r) l now)⟩, fun s1 => ⟨fun _ => ⟨by decide +kernel, broken_ok (by exact H1) (by simp) fun w e r l _ => tq w (.big e (.inl r) l now)⟩, fun s2 => ⟨by decide +kernel, ?_⟩⟩⟩
      have s4 : s.toNat = le o 0 4 := by
        have : slice c'.mem 2181038080 4 = o.take 4 := by
          rw [m]; have := slice_part c.mem 2181038080 0 4 o (by omega); simpa using this
        rw [w8.1, le_nat4]; unfold nat4
        have g : ∀ i, i < 4 → (slice c'.mem 2181038080 8).getD i 0 = o.getD i 0 := fun i h => by
          have t := slice_get c'.mem 2181038080 4 i h; rw [this, get_take, if_pos h] at t
          rw [slice_get _ _ _ _ (by omega), ← t]
        rw [g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide)]
      rw [s4] at s1 s2 e5
      generalize ha : act E.disk data o.length (o.drop (4 + le o 0 4)) = r; obtain ⟨l1, os1, e1⟩ := r
      obtain ⟨F1, F2, F3, F4, F5⟩ := S.round hp ha
      refine copy_ok (n := le o 0 4) (x := 2181038084) (y := 2185232384) (L := 23) (by simp) (by decide +kernel) (by simp) (by simp) (by simpa using s4) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega) fun c2 like m2 r7' => ?_
      simp only at m2
      have r : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 6 → j ≠ 7 → j ≠ 3 → j ≠ 5 → j ≠ 14 → j ≠ 15 → c2.reg j = c'.reg j := fun j a b d e f g h i => by rw [like j a b d e]; simp [a, b, d, e, f, g, h, i]
      have H2 : Home E data op c2.mem := by rw [m2]; exact H1.write (.inl ⟨by omega, by rw [slice_len]; omega⟩)
      have part : ∀ i n, i + n ≤ o.length → slice c'.mem (2181038080 + i) n = (o.drop i).take n := fun i n h => by rw [m]; exact slice_part _ _ _ _ _ h
      have st : slice c2.mem 2185232384 (le o 0 4) = (o.drop 4).take (le o 0 4) := by
        have := slice_write c'.mem 2185232384 (slice c'.mem 2181038084 (le o 0 4)); rw [slice_len] at this
        rw [m2, this]; exact part 4 _ (by omega)
      rw [at_23]; apply does; steps []
      refine records tg tq (cont k) (inp := (o.drop 4).take (le o 0 4)) (l1 := l1) (os1 := os1) (e1 := e1) o.length (p := 2181038084 + le o 0 4) (b := o.drop (4 + le o 0 4)) (q := 2185232384 + le o 0 4)
        ⟨by exact H2, by simp only [Nat.reduceEqDiff, reduceIte]; rw [like 3 (by decide) (by decide) (by decide) (by decide)]; simp, by simp only [Nat.reduceEqDiff, reduceIte]; rw [like 5 (by decide) (by decide) (by decide) (by decide)]; simpa using e5,
          by simp only [Nat.reduceEqDiff, reduceIte]; rw [like 14 (by decide) (by decide) (by decide) (by decide)]; simp only [Nat.reduceEqDiff, reduceIte, List.length_drop]; rw [e14]; omega, by simpa using r7', by omega, by rw [List.length_drop]; omega, ?_, by omega, by omega⟩
        (by rw [List.length_drop]; omega) (by simpa [done] using ha) (by simpa using F1) (by simpa using F2) F4 F5 (fun _ => by simp only; rw [show 2185232384 + le o 0 4 - 2185232384 = le o 0 4 by omega]; exact st) fun z e c3 q3 g1 g2 g3 g4 g5 g6 => ih (F3 (by simpa using z) e) g1 g3 g4 g5 g6
      simp only; rw [m2, slice_other _ _ _ _ _ (by rw [List.length_drop]; omega), List.length_drop, show 2181038084 + le o 0 4 = 2181038080 + (4 + le o 0 4) by omega, part _ _ (by omega)]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]
end Carry
