-- SPDX-License-Identifier: GPL-2.0-only
import Gates
import Paint
/-! # The record that draws: each line of points goes to the screen with one call of the firmware -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
/-- the screen shows what the model has drawn -/
def Shows (F : Firm) (d : List (Nat × Nat × List UInt8)) (sc : Screen) : Prop := ∀ Y X b, Y < F.high → X < 4 * F.step → lit d Y X = some b → sc (Y * (4 * F.step) + X) = b
/-- `j` lines of `z` bytes, from line `y` on, are drawn: they are those at `M`. All else is as before. `w`: bytes from line to line -/
def Drew (w z y : Nat) (M : Nat → UInt8) (sc0 sc : Screen) (j : Nat) : Prop := ∀ Y X, X < w → sc (Y * w + X) = if y ≤ Y ∧ Y < y + j ∧ X < z then M ((Y - y) * z + X) else sc0 (Y * w + X)
theorem drew_next {w z y M sc0 sc j} (h : Drew w z y M sc0 sc j) (hz : z ≤ w) (l : List UInt8) (hl : l.length = z) (e : ∀ X, X < z → l.getD X 0 = M (j * z + X)) : Drew w z y M sc0 (write sc ((y + j) * w) l) (j + 1) := by
  intro Y X hX; simp only [write, hl]
  by_cases q : Y = y + j
  · subst q; by_cases q2 : X < z
    · rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; exact e X q2
    · rw [if_neg (by omega), h _ _ hX, if_neg (by omega), if_neg (by omega)]
  · have no : ¬((y + j) * w ≤ Y * w + X ∧ Y * w + X < (y + j) * w + z) := by
      rcases Nat.lt_or_gt_of_ne q with q | q
      · have := Nat.mul_le_mul_right w (show Y + 1 ≤ y + j from q); rw [Nat.add_mul Y] at this; omega
      · have := Nat.mul_le_mul_right w (show y + j + 1 ≤ Y from q); rw [Nat.add_mul (y + j)] at this; omega
    rw [if_neg no, h _ _ hX]; by_cases c : y ≤ Y ∧ Y < y + j ∧ X < z
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]
theorem drew_all {d : List (Nat × Nat × List UInt8)} {z y n sc0 sc} {m : Mem} {a : Nat} (h : Drew (4 * F.step) z y (fun i => m (a + i)) sc0 sc n) (s : Shows F d sc0) : Shows F ((z, y, slice m a (n * z)) :: d) sc := by
  intro Y X b hY hX e; rw [h Y X hX]; simp only [Base.lit, slice_len] at e
  have q : X < z → ((Y - y) * z + X < n * z ↔ Y - y < n) := fun hx => ⟨fun h => by
    apply Decidable.byContradiction; intro c; have := Nat.mul_le_mul_right z (show n ≤ Y - y by omega); omega,
    fun h => by have := Nat.mul_le_mul_right z (show Y - y + 1 ≤ n from h); rw [Nat.add_mul] at this; omega⟩
  by_cases c : y ≤ Y ∧ X < z ∧ (Y - y) * z + X < n * z
  · rw [if_pos c] at e; have := (q c.2.1).1 c.2.2; rw [if_pos (by omega)]; rw [slice_get _ _ _ _ c.2.2] at e; exact Option.some.inj e
  · rw [if_neg c] at e; rw [if_neg (fun h => c ⟨h.1, h.2.2, (q h.2.2).2 (by omega)⟩)]; exact s Y X b hY hX e
def draw1 : List Ins := List.flatten [[.mov 0 9, .shl 0 56, .shr 0 56, .cmpi 0 6, .jcc unequal stop, .shr 9 8, .mov 10 9, .mul 10 2, .cmpi 10 (Code.SIZE + 1), .jcc atLeast stop], Code.inside 8 10,
  [.ld 0 11 120, .cmp 0 9, .jcc below stop, .mov 0 1, .add 0 2, .ld 10 11 128, .cmp 10 0, .jcc below stop]]
def draw2 : List Ins := [.ld 0 11 120, .mul 1 0, .ld 0 11 112, .add 1 0, .st 11 192 1, .num 0 Code.W, .add 8 0, .ld 0 11 16, .add 8 0, .st 11 184 8, .st 11 200 9, .st 11 208 2, .lab 200]
def code200 : List Ins := [.ld 0 11 208, .cmpi 0 0, .jcc equal loop, .ld 1 11 192, .ld 2 11 184, .ld 8 11 200, .ld 0 11 48, .adr 15 201, .ld 14 11 32, .jr 14]
def code201 : List Ins := List.flatten [vars, [.ld 0 11 192, .ld 1 11 120, .add 0 1, .st 11 192 0, .ld 0 11 184, .ld 1 11 200, .add 0 1, .st 11 184 0, .ld 0 11 208, .num 1 1, .sub 0 1, .st 11 208 0, .jmp 200]]
theorem at_draw : drawCode = draw1 ++ (draw2 ++ behind 200) := by decide +kernel
theorem at_200 : behind 200 = code200 ++ (behind 200).drop code200.length := by decide +kernel
theorem at_201 : behind 201 = code201 ++ (behind 201).drop code201.length := by decide +kernel
/-- before line `j` of `n`: where it goes, where it lies, its length, how many are left -/
structure Line (F : Firm) (m : Mem) (a z y n j : Nat) : Prop where
  to : ld8 m (V + 192) = F.screen + UInt64.ofNat ((y + j) * (4 * F.step))
  src : ld8 m (V + 184) = F.real (a + j * z)
  len : ld8 m (V + 200) = UInt64.ofNat z
  left : ld8 m (V + 208) = UInt64.ofNat (n - j)
theorem lines_ok (A' : F.Apart) {s r p a z y n t} (hz : z ≤ 4 * F.step) (hy : y + n ≤ F.high) (hn : n < 2 ^ 32) (ha : Code.W ≤ a ∧ a + n * z ≤ Code.W + Base.size) {sc0 : Screen} {M : Nat → UInt8}
    (k : ∀ c' sc', At F P s r p c' → Drew (4 * F.step) z y M sc0 sc' n → Leads F P Good Q ⟨behind loop, c', sc', t⟩) (g : Nat) :
    ∀ j c sc, n - j = g → j ≤ n → At F P s r p c → (∀ i < n * z, c.mem (a + i) = M i) → c.reg 11 = UInt64.ofNat V → Line F c.mem a z y n j → Drew (4 * F.step) z y M sc0 sc j → Leads F P Good Q ⟨behind 200, c, sc, t⟩ := by
  induction g with
  | zero =>
    intro j c sc e jn T hM o L D; replace o : c.reg 11 = 2200961024 := by rw [o]; decide
    have h := L.left; rw [e] at h; nums at h
    rw [at_200]; apply does; unfold code200; walk [o, h]
    obtain rfl : j = n := by omega
    refine ⟨by decide +kernel, k _ _ ⟨T.home, T.mem, T.ptr, T.stop, T.lo, T.hi, T.recs⟩ D⟩
  | succ g ih =>
    intro j c sc e jn T hM o L D; replace o : c.reg 11 = 2200961024 := by rw [o]; decide
    obtain ⟨h1, h2, h3, h4⟩ := L; have v1 := T.home.voice; have h16 := v1.add; have h32 := v1.gate; have hc := T.home.copy; have hw := T.home.wide
    have few := T.home.few
    nums at h1 h2 h3 h4 h16 h32 hc hw
    have n0 : UInt64.ofNat (n - j) ≠ 0 := fun h => by have := congrArg UInt64.toNat h; simp at this; omega
    generalize hw1 : F.screen + UInt64.ofNat ((y + j) * (4 * F.step)) = w1 at *; generalize hw2 : F.real (a + j * z) = w2 at *; generalize hw4 : UInt64.ofNat (n - j) = w4 at *
    rw [at_200]; apply does; unfold code200; walk [o, h1, h2, h3, h4, h32, hc, n0]
    have no : F.copy ≠ F.fn 96 := fun e => A'.1 (by rw [← e]; simp)
    have jz : j * z + z ≤ n * z := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have jw : (y + j) * (4 * F.step) + (4 * F.step) ≤ F.high * (4 * F.step) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have few1 : 4 * F.step ≤ 65536 := by omega
    have sm : F.high * (4 * F.step) ≤ 65536 * 65536 := Nat.mul_le_mul few.2.2 few1
    simp only [Base.size] at ha; have ha' := ha; nums at ha'
    refine call 201 rfl rfl (by decide +kernel) no (.draw ((y + j) * (4 * F.step)) (a + j * z) z rfl hw1.symm hw2.symm rfl (by unfold canWrite; nums; omega) (by omega)) fun c' s' R0 => ?_
    obtain ⟨m, e2⟩ := R0.draw ((y + j) * (4 * F.step)) (a + j * z) z rfl hw1.symm hw2.symm rfl (by unfold canWrite; nums; omega) (by omega)
    simp only at m e2
    have T' : At F P s r p c' := ⟨by rw [m]; exact T.home, by rw [m]; exact T.mem, by rw [m]; exact T.ptr, by rw [m]; exact T.stop, T.lo, T.hi, by rw [m]; exact T.recs⟩
    rw [← m] at h1 h2 h3 h4 hw
    generalize hp : UInt64.ofNat (4 * F.step) = P4 at *
    rw [at_201]; apply does; unfold code201; walk [h1, h2, h3, h4, hw]
    refine ⟨by decide +kernel, ih (j + 1) _ _ (by omega) (by omega) (T'.other fun i hi => ?_) (fun i hi => ?_) rfl ⟨?_, ?_, ?_, ?_⟩ ?_⟩
    · unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; simp only
      rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    · simp only; rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), m]; exact hM i hi
    · nums; rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same, ← hw1, ← hp, UInt64.add_assoc, ← UInt64.ofNat_add, ← Nat.succ_mul]; rfl
    · nums; rw [ld_other' _ _ _ _ (by omega), ld_same, ← hw2]; unfold Firm.real; rw [UInt64.add_assoc, UInt64.add_comm F.add, ← UInt64.add_assoc, ← UInt64.ofNat_add, Nat.add_assoc, ← Nat.succ_mul]
    · nums; rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), h3]
    · nums; rw [ld_same, ← hw4]; apply UInt64.toNat_inj.1; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
    · rw [e2]; refine drew_next D hz _ (slice_len ..) fun X hX => ?_
      rw [slice_get _ _ _ _ hX, Nat.add_assoc]; exact hM _ (by omega)
theorem draw_ok (A' : F.Apart) {s r p c sc t} (G : Got F P s r p c) (hs : ¬(nat4 (r.take 16) 12 % 256 = 6 ∧ nat4 (r.take 16) 0 + nat4 (r.take 16) 8 * (nat4 (r.take 16) 12 / 256) ≤ Base.size ∧ nat4 (r.take 16) 12 / 256 ≤ 4 * F.step ∧ nat4 (r.take 16) 4 + nat4 (r.take 16) 8 ≤ F.high) → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩) (D : Shows F s.drawn sc)
    (k : nat4 (r.take 16) 12 % 256 = 6 ∧ nat4 (r.take 16) 0 + nat4 (r.take 16) 8 * (nat4 (r.take 16) 12 / 256) ≤ Base.size ∧ nat4 (r.take 16) 12 / 256 ≤ 4 * F.step ∧ nat4 (r.take 16) 4 + nat4 (r.take 16) 8 ≤ F.high → ∀ c' sc',
      let s' := { s with drawn := (nat4 (r.take 16) 12 / 256, nat4 (r.take 16) 4, slice s.mem (nat4 (r.take 16) 0) (nat4 (r.take 16) 8 * (nat4 (r.take 16) 12 / 256))) :: s.drawn }
      At F P s' (r.drop 16) (p + 16) c' → Shows F s'.drawn sc' → Leads F P Good Q ⟨behind loop, c', sc', t⟩) :
    Leads F P Good Q ⟨drawCode, c, sc, t⟩ := by
  obtain ⟨T, -, a, b, n, kk, -, o⟩ := G; have V' := T.home.voice
  replace o : c.reg 11 = 2200961024 := by rw [o]; decide
  have la := nat4_lt (r.take 16) 0; have lb := nat4_lt (r.take 16) 4; have ln := nat4_lt (r.take 16) 8; have lk := nat4_lt (r.take 16) 12
  generalize nat4 (r.take 16) 0 = A at *; generalize nat4 (r.take 16) 4 = B at *; generalize nat4 (r.take 16) 8 = N at *; generalize nat4 (r.take 16) 12 = K at *
  have few := T.home.few
  have h120 := T.home.wide; have h128 := T.home.high; nums at h120 h128
  have k6 : (c.reg 9 <<< 56 >>> 56).toNat = K % 256 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, kk]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega
  have kz : (c.reg 9 >>> 8).toNat = K / 256 := by
    rw [UInt64.toNat_shiftRight, kk]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have k6' : (c.reg 9 <<< 56 >>> 56 = 6) = (K % 256 = 6) := propext ⟨fun e => by rw [← k6, e]; rfl, fun e => UInt64.toNat_inj.1 (by rw [k6, e]; rfl)⟩
  have nz : K / 256 * N ≤ 16777216 * 4294967296 := Nat.mul_le_mul (by omega) (by omega)
  have mz : (c.reg 9 >>> 8 * c.reg 2).toNat = K / 256 * N := by rw [UInt64.toNat_mul, kz, n]; exact Nat.mod_eq_of_lt (by omega)
  have hq : N * (K / 256) = K / 256 * N := Nat.mul_comm ..
  generalize K / 256 * N = q at *
  have az : (c.reg 8 + c.reg 9 >>> 8 * c.reg 2).toNat = A + q := by rw [UInt64.toNat_add, a, mz]; omega
  have bn : (c.reg 1 + c.reg 2).toNat = B + N := by rw [UInt64.toNat_add]; omega
  generalize hW : (UInt64.ofNat (4 * F.step)) = wide at *
  have hw : wide.toNat = 4 * F.step := by rw [← hW]; simp; omega
  have hh : (UInt64.ofNat F.high).toNat = F.high := by simp; omega
  generalize UInt64.ofNat F.high = high at *
  rw [at_draw]; apply does; unfold draw1; walk [o, h120, h128, k6']
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, az, mz, bn, kz, hw, hh, UInt64.reduceToNat]
  refine ⟨fun c6 => ⟨fun z => ⟨by decide +kernel, hs (by rw [hq]; simp only [Base.size]; omega) _ V'⟩, fun q1 => ⟨fun z => ⟨by decide +kernel, hs (by rw [hq]; simp only [Base.size]; omega) _ V'⟩, fun q2 => ⟨fun z => ⟨by decide +kernel, hs (by omega) _ V'⟩, fun q3 => ⟨fun z => ⟨by decide +kernel, hs (by omega) _ V'⟩, fun q4 => ?_⟩⟩⟩⟩, fun z => ⟨by decide +kernel, hs (fun y => z y.1) _ V'⟩⟩
  have hc := T.home.screen; have hd := V'.add; nums at hc hd
  replace k := k ⟨c6, by rw [hq]; simp only [Base.size]; omega, by omega, by omega⟩
  apply does; unfold draw2; walk [o, h120, hc, hd]
  refine lines_ok A' (s := s) (z := K / 256) (y := B) (n := N) (a := Code.W + A) (by omega) q4 (by omega) (by rw [hq]; simp only [Base.size]; omega) (sc0 := sc) (M := fun i => s.mem (A + i)) (fun c' sc' T2 D2 => k c' sc' ⟨T2.home, T2.mem, T2.ptr, T2.stop, T2.lo, T2.hi, T2.recs⟩ (drew_all D2 D)) N
    0 _ _ (by omega) (by omega) (T.other fun i hi => ?_) (fun i hi => ?_) (by exact o) ⟨?_, ?_, ?_, ?_⟩ (fun Y X _ => by rw [if_neg (by omega)])
  · unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; simp only
    rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  · rw [hq] at hi; simp only; rw [write_off _ _ _ _ (by rw [word_len]; nums; omega), write_off _ _ _ _ (by rw [word_len]; nums; omega), write_off _ _ _ _ (by rw [word_len]; nums; omega), write_off _ _ _ _ (by rw [word_len]; nums; omega), Nat.add_assoc]
    exact T.mem _ (by simp only [Base.size]; omega)
  · nums; rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same, Nat.add_zero, UInt64.ofNat_mul, hW, ← ofNat_nat _ _ b, UInt64.add_comm]
  · nums; rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same, Nat.zero_mul, Nat.add_zero]; unfold Firm.real; rw [UInt64.ofNat_add, ← ofNat_nat _ _ a, UInt64.add_comm (c.reg 8)]; rfl
  · nums; rw [ld_other' _ _ _ _ (by omega), ld_same]; exact ofNat_nat _ _ kz
  · nums; rw [ld_same]; exact ofNat_nat _ _ n
end Asm
