-- SPDX-License-Identifier: GPL-2.0-only
import Gates
/-! # The wait of this base: for a key or for the timer -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
def keyCode : List Ins := List.flatten [Code.real 2 (V + 256), Code.real 8 (V + 272), [.num 1 2, .ld 0 11 (0x1000 + 96)], [.adr 15 209, .ld 14 11 32, .jr 14]]
def code209 : List Ins := List.flatten [vars, Code.good, [.ld 0 11 272, .cmpi 0 0, .jcc unequal 216], Code.real 2 (V + 104), [.ld 1 11 72, .ld 0 11 56], [.adr 15 210, .ld 14 11 32, .jr 14]]
def code210 : List Ins := List.flatten [vars, [.ld 1 11 104, .shl 1 32, .shr 1 48, .cmpi 0 0, .jcc equal 211, .num 1 0, .lab 211]]
def code211 : List Ins := [.num 3 (Code.W + 0x1200018), .st 3 0 1, .num 0 0, .st 3 8 0, .jmp loop]
def code216 : List Ins := List.flatten [Code.real 1 (V + 288), [.num 2 0, .ld 0 11 280], [.adr 15 217, .ld 14 11 32, .jr 14]]
def code217 : List Ins := List.flatten [vars, [.ld 1 11 288, .ld 2 11 296, .cmpi 0 0, .jcc equal 218, .num 1 0, .num 2 0, .lab 218]]
def code218 : List Ins := [.num 3 (Code.W + 0x1200018), .st 3 16 1, .st 3 24 2, .num 0 1, .st 3 8 0, .jmp loop]
theorem at_key : behind key = keyCode ++ (behind key).drop keyCode.length := by decide +kernel
theorem at_209 : behind 209 = code209 ++ (behind 209).drop code209.length := by decide +kernel
theorem at_210 : behind 210 = code210 ++ behind 211 := by decide +kernel
theorem at_211 : behind 211 = code211 ++ (behind 211).drop code211.length := by decide +kernel
theorem at_216 : behind 216 = code216 ++ (behind 216).drop code216.length := by decide +kernel
theorem at_217 : behind 217 = code217 ++ behind 218 := by decide +kernel
theorem at_218 : behind 218 = code218 ++ (behind 218).drop code218.length := by decide +kernel
/-- the letter of a key that was pressed: the upper two of its 4 bytes; 0 if the firmware had none after all -/
def letter : Option UInt64 → UInt64 | none => 0 | some x => (x <<< 32) >>> 48
/-- what the base writes down of a wait: the key, and that it is one; or the time, and that it is one; 16 times 0 if the clock failed -/
def heard (s : State) : Happen → State
  | .key x => { s with mem := write (write s.mem (CELLS + 24) (word (letter x))) (CELLS + 32) (word 0) }
  | .tick t => { s with mem := write (write s.mem (CELLS + 40) (t.getD (List.replicate 16 0))) (CELLS + 32) (word 1) }
theorem letter_ld (m : Mem) (a : Nat) (x : UInt64) (h : slice m a 4 = four x) : ld8 m a <<< 32 >>> 48 = letter (some x) := by
  unfold letter; dsimp only
  have e : ∀ y : UInt64, (y <<< 32 >>> 48).toNat = y.toNat % 4294967296 / 65536 := fun y => by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega
  apply UInt64.toNat_inj.1; rw [e, e, ← low_nat, (ld_half _ _ _ rfl).1]
  have := four_nat x [] [] 0 rfl; rw [List.nil_append, List.append_nil, ← h] at this
  rw [← this]; unfold nat4; simp only [Nat.zero_add]; rw [slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega)]
/-- **a wait**: `Good` is wanted of the screen as it is; then what happened lies in its cells. It stops only if the firmware is not `able` -/
theorem wait_ok (A' : F.Apart) {s r p c sc t} (T : At F P s r p c) (o : c.reg 11 = UInt64.ofNat V) (g : Good (sc :: t)) (hs : ¬F.able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, sc :: t⟩)
    (k : ∀ c', At F P (heard s (F.happens t.length)) r p c' → Leads F P Good Q ⟨behind loop, c', sc, sc :: t⟩) : Leads F P Good Q ⟨behind key, c, sc, t⟩ := by
  replace o : c.reg 11 = 2200961024 := by rw [o]; decide
  have v1 := T.home.voice; have h16 := v1.add; have h32 := v1.gate; have hw := T.home.waits; have h1 := T.home.first; have h2 := T.home.second
  have lo := T.lo; have hi := T.hi
  nums at h16 h32 hw h1 h2 lo hi
  rw [at_key]; apply does; unfold keyCode; walk [o, h16, h32, hw]
  have ra : ∀ a : Nat, UInt64.ofNat a + F.add = F.real a := fun _ => rfl
  generalize hc : (Cpu.mk _ _ _) = c0
  have r0 : c0.reg 0 = F.fn 96 := by rw [← hc]; rfl
  have r1 : c0.reg 1 = 2 := by rw [← hc]; rfl
  have r2 : c0.reg 2 = F.real (V + 256) := by rw [← hc]; show (2200961280 : UInt64) + F.add = _; unfold Firm.real; nums; rfl
  have r8 : c0.reg 8 = F.real (V + 272) := by rw [← hc]; show (2200961296 : UInt64) + F.add = _; unfold Firm.real; nums; rfl
  have rm : c0.mem = c.mem := by rw [← hc]
  have r14 : c0.reg 14 = F.gate := by rw [← hc]; rfl
  have r15 : c0.reg 15 = place 209 := by rw [← hc]; rfl
  have e1 : ld8 c0.mem (V + 256) = F.w8 (F.input + 16) := by rw [rm]; nums; exact h1
  have e2 : ld8 c0.mem (V + 256 + 8) = F.timer := by rw [rm]; nums; exact h2
  have q : Asks F c0 := .wait (V + 256) (V + 272) r0 r1 r2 (by decide) e1 e2 r8 (by decide)
  refine call_wait 209 r14 r15 (by decide +kernel) r0 g q fun c' s' R0 => ?_
  obtain ⟨m, e, w⟩ := R0.wait (V + 256) (V + 272) r0 r1 r2 (by decide) e1 e2 r8 (by decide)
  have able : F.able → c'.reg 0 = 0 := fun a => R0.ticks a q (.inr (.inr r0))
  subst e; rw [rm] at m; unfold But at m; nums at m w
  have T1 : At F P s r p c' := T.other fun i hi => m i (by
    unfold Steady at hi; simp only [Base.size] at hi; nums at hi; omega)
  have v1 := T1.home.voice; have h16 := v1.add; have h32 := v1.gate; have hk := T1.home.keys; have hb := T1.home.board; have ht := T1.home.time
  nums at h16 h32 hk hb ht
  rw [at_209]; apply does; unfold code209; walk [h16, h32, hk, hb]
  rw [Nat.add_sub_cancel] at w
  refine ⟨fun z => ⟨fun kz => ?_, fun tick => ⟨by decide +kernel, ?_⟩⟩, fun ne => ⟨by decide +kernel, hs (fun a => ne (able a)) _ v1⟩⟩
  rotate_left
  · -- the timer
    rw [at_216]; apply does; unfold code216; walk [h16, h32, ht]
    have no : F.time ≠ F.fn 96 := fun e => A'.1 (by rw [← e]; simp)
    refine call 217 rfl rfl (by decide +kernel) no (.now (V + 288) rfl (by show (2200961312 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) rfl (by decide)) fun c2 s2 R0 => ?_
    obtain ⟨m, e, R⟩ := R0.now (V + 288) rfl (by show (2200961312 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) rfl (by decide)
    subst e; unfold But at m; nums at m R
    have T2 : At F P s r p c2 := T1.other fun i hi => m i (by
      unfold Steady at hi; simp only [Base.size] at hi; nums at hi; omega)
    rw [List.length_cons, Nat.add_sub_cancel] at R
    have w := w z
    cases hh : F.happens t.length with
    | key x => rw [hh] at w; exact absurd w tick
    | tick b =>
      rw [hh] at R k
      have fin : ∀ (q : Nat → UInt64) z, word (q 1) ++ word (q 2) = b.getD (List.replicate 16 0) → Leads F P Good Q ⟨behind 218, ⟨q, z, c2.mem⟩, s2, s2 :: t⟩ := fun q z h => by
        rw [at_218]; apply does; unfold code218; walk []
        have l16 : (b.getD (List.replicate 16 0)).length = 16 := by rw [← h]; rfl
        have T3 := T2.move (c' := ⟨q, z, write c2.mem (Code.W + (CELLS + 40)) (b.getD (List.replicate 16 0))⟩) (CELLS + 40) _ (by rw [l16]; decide) rfl
        refine ⟨by decide +kernel, k _ (T3.move (CELLS + 32) (word 1) (by rw [word_len]; decide) ?_)⟩
        show write (write (write c2.mem 2183135272 (word (q 1))) 2183135280 (word (q 2))) 2183135264 (word 1) = _
        rw [← h, ← write_append, word_len]; rfl
      rw [at_217]; apply does; unfold code217
      cases b with
      | none =>
        simp only at R; walk [R]
        exact fin _ _ (show word 0 ++ word 0 = List.replicate 16 0 by decide)
      | some b =>
        obtain ⟨r0, l⟩ := R; walk [r0]
        refine ⟨by decide +kernel, fin _ _ ?_⟩
        show word (ld8 c2.mem 2200961312) ++ word (ld8 c2.mem 2200961320) = b
        rw [word_ld, word_ld, ← l]; exact (slice_append c2.mem 2200961312 8 8).symm
  · -- a key
    have no : F.w8 (F.input + 8) ≠ F.fn 96 := fun e => A'.1 (by rw [← e]; simp)
    refine call 210 rfl rfl (by decide +kernel) no (.key (V + 104) rfl rfl (by show (2200961128 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)) fun c2 s2 R0 => ?_
    obtain ⟨m, e, R⟩ := R0.key (V + 104) rfl rfl (by show (2200961128 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)
    subst e; unfold But at m; nums at m R
    have T2 : At F P s r p c2 := T1.other fun i hi => m i (by
      unfold Steady at hi; simp only [Base.size] at hi; nums at hi; omega)
    rw [List.length_cons, Nat.add_sub_cancel] at R
    have w := w z
    cases hh : F.happens t.length with
    | tick b => rw [hh] at w; exact absurd kz w
    | key x =>
      rw [hh] at R k
      have fin : ∀ (q : Nat → UInt64) z, q 1 = letter x → Leads F P Good Q ⟨behind 211, ⟨q, z, c2.mem⟩, s2, s2 :: t⟩ := fun q z h => by
        rw [at_211]; apply does; unfold code211; walk [h]
        have T3 := T2.move (c' := ⟨q, z, write c2.mem (Code.W + (CELLS + 24)) (word (letter x))⟩) (CELLS + 24) _ (by rw [word_len]; decide) rfl
        exact ⟨by decide +kernel, k _ (T3.move (CELLS + 32) (word 0) (by rw [word_len]; decide) rfl)⟩
      rw [at_210]; apply does; unfold code210
      cases x with
      | none =>
        simp only at R; walk [R]
        exact fin _ _ rfl
      | some x =>
        obtain ⟨r0, l⟩ := R; walk [r0]
        exact ⟨by decide +kernel, fin _ _ (letter_ld _ _ _ l)⟩
end Asm
