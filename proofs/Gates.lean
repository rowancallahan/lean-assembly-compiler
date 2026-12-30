-- SPDX-License-Identifier: GPL-2.0-only
import Calls
/-! # The records that need the firmware: read from a device, wait for a key -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop}
def loadCode : List Ins := [.cmpi 2 65537, .jcc atLeast stop, .ld 0 11 136, .cmp 8 0, .jcc atLeast stop, .st 11 176 2, .mov 9 2, .mov 0 8, .shl 0 5, .num 3 DEV, .add 3 0, .mov 8 1]
def load2 : List Ins := List.flatten [[.ld 1 3 0, .ld 2 3 8], Code.real 10 BUF, [.ld 0 3 16], [.adr 15 207, .ld 14 11 32, .jr 14]]
def code207 : List Ins := List.flatten [vars, [.cmpi 0 0, .jcc equal 208, .num 3 (Code.W + 0x1200010), .ld 0 3 0, .lea 0 0 1, .st 3 0 0, .jmp loop]]
def code208 : List Ins := [.num 12 BUF, .num 13 (Code.W + 0x1320000), .ld 14 11 176, .adr 10 loop, .jmp move]
theorem at_load : behind load = loadCode ++ (load2 ++ ((behind load).drop loadCode.length).drop load2.length) := by decide +kernel
theorem at_207 : behind 207 = code207 ++ (behind 207).drop code207.length := by decide +kernel
theorem at_208 : behind 208 = code208 ++ (behind 208).drop code208.length := by decide +kernel
theorem load_ok (A' : F.Apart) {s r p c sc t} (G : Got F P s r p c) (hs : ¬(nat4 (r.take 16) 8 ≤ 65536 ∧ nat4 (r.take 16) 0 < F.devs) → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, sc, t⟩)
    (k : nat4 (r.take 16) 8 ≤ 65536 ∧ nat4 (r.take 16) 0 < F.devs → ∀ c', At F P (match F.read (nat4 (r.take 16) 0) (nat4 (r.take 16) 4) (nat4 (r.take 16) 8) with
      | none => { s with mem := cell s.mem 2 ((nat8 (slice s.mem (CELLS + 16) 8) + 1) % 2 ^ 64) } | some l => { s with mem := write s.mem SEC l }) (r.drop 16) (p + 16) c' → Leads F P Good Q ⟨behind loop, c', sc, t⟩) :
    Leads F P Good Q ⟨behind load, c, sc, t⟩ := by
  obtain ⟨T, -, a, b, n, -, -, o⟩ := G; have V' := T.home.voice
  replace o : c.reg 11 = 2200961024 := by rw [o]; decide
  have la := nat4_lt (r.take 16) 0; have lb := nat4_lt (r.take 16) 4; have ln := nat4_lt (r.take 16) 8
  generalize nat4 (r.take 16) 0 = A at *; generalize nat4 (r.take 16) 4 = B at *; generalize nat4 (r.take 16) 8 = N at *
  have few := T.home.few
  have h136 := T.home.devs; nums at h136
  have dn : (UInt64.ofNat F.devs).toNat = F.devs := by simp; omega
  rw [at_load]; apply does; unfold loadCode; walk [o, h136]
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, a, n, UInt64.reduceToNat, dn]
  refine ⟨fun q => ⟨by decide +kernel, hs (by omega) _ V'⟩, fun h1 => ⟨fun q => ⟨by decide +kernel, hs (by omega) _ V'⟩, fun h2 => ?_⟩⟩
  have T1 := T.other (c' := ⟨c.reg, none, write c.mem 2200961200 (word (c.reg 2))⟩) (fun i hi => write_off _ _ _ _ (by
    rw [word_len]; unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; omega))
  obtain ⟨d1, d2, d3⟩ := T1.home.dev A h2; have v1 := T1.home.voice; have h16 := v1.add; have h32 := v1.gate
  have e5 : ((2201092096 : UInt64) + c.reg 8 <<< 5).toNat = 2201092096 + 32 * A := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
  have h176 : ld8 (write c.mem 2200961200 (word (c.reg 2))) 2200961200 = c.reg 2 := ld_same ..
  nums at d1 d2 d3 h16 h32
  generalize hm : write c.mem 2200961200 (word (c.reg 2)) = m1 at *
  generalize hz : (2201092096 : UInt64) + c.reg 8 <<< 5 = z at *
  have z8 := add_nat e5 8 (by simp; omega); have z16 := add_nat e5 16 (by simp; omega); simp only [UInt64.reduceToNat] at z8 z16
  apply does; unfold load2; walk [o, e5, z8, z16, h16, h32, d1, d3]
  refine ⟨fun _ => ⟨fun _ => ⟨fun _ => ?_, by omega⟩, by omega⟩, by omega⟩
  have no : F.reads A ≠ F.fn 96 := fun e => A'.2 A h2 e.symm
  refine call 207 rfl rfl (by decide +kernel) no (.read A N BUF h2 rfl rfl d2 (ofNat_nat _ _ n) (by omega) (by show (2199912448 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by unfold canWrite; nums; omega)) fun c' s' R0 => ?_
  obtain ⟨m, e, R⟩ := R0.read A N BUF h2 rfl rfl d2 (ofNat_nat _ _ n) (by omega) (by show (2199912448 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by unfold canWrite; nums; omega)
  subst e
  change (match F.read A (c.reg 1).toNat N with | none => _ | some l => _) at R; rw [b] at R
  unfold But at m; nums at m
  have T2 : At F P s (r.drop 16) (p + 16) c' := T1.other fun i hi => m i (by
    unfold Steady at hi; simp only [Base.size] at hi; have h1 := T.lo; have h2 := T.hi; nums at hi h1 h2; omega)
  have h176' : ld8 c'.mem 2200961200 = c.reg 2 := by rw [← h176]; exact ld_congr fun i i1 i2 => m i (by omega)
  replace k := k (by omega)
  rw [at_207]; apply does; unfold code207
  cases e : F.read A B N with
  | none =>
    rw [e] at R k; simp only at R
    walk [R]
    have q := slice_W T2 (CELLS + 16) 8 (by decide); simp only [CELLS] at q; nums at q
    refine ⟨by decide +kernel, k _ (T2.move (CELLS + 8 * 2) _ (by simp [eight, CELLS, Base.size]) ?_)⟩
    have e : ld8 c'.mem 2183135248 = UInt64.ofNat (nat8 (slice s.mem 18874384 8)) := by unfold ld8; rw [← q]
    show write c'.mem 2183135248 _ = _; rw [e, eight_eq _ (Nat.mod_lt _ (by decide))]
    refine congrArg (fun z => write c'.mem 2183135248 (word z)) (UInt64.toNat_inj.1 ?_)
    simp [UInt64.toNat_add, CELLS]
  | some l =>
    rw [e] at R k; obtain ⟨r0, ll, sl⟩ := R
    walk [r0]
    refine ⟨by decide +kernel, ?_⟩
    rw [at_208]; apply does; unfold code208; walk [h176']
    refine ⟨by decide +kernel, move_ok (L := loop) N BUF (Code.W + SEC) rfl (by decide +kernel) (by nums; rfl) (by simp only [SEC]; nums; rfl) n (.inr (by nums; omega)) (by unfold canWrite; simp only [SEC]; nums; omega) (by simp only [SEC]; nums; omega) fun c'' _ m' => k c'' (T2.move SEC l (by simp only [SEC, Base.size]; omega) ?_)⟩
    rw [m']; show write c'.mem _ (slice c'.mem _ _) = _; rw [sl]
def keyCode : List Ins := List.flatten [Code.real 2 (V + 64), Code.real 8 (V + 96), [.num 1 1, .ld 0 11 (0x1000 + 96)], [.adr 15 209, .ld 14 11 32, .jr 14]]
def code209 : List Ins := List.flatten [vars, Code.real 2 (V + 104), [.ld 1 11 72, .ld 0 11 56], [.adr 15 210, .ld 14 11 32, .jr 14]]
def code210 : List Ins := List.flatten [vars, [.ld 1 11 104, .shl 1 32, .shr 1 48, .cmpi 0 0, .jcc equal 211, .num 1 0, .lab 211]]
def code211 : List Ins := [.num 3 (Code.W + 0x1200018), .st 3 0 1, .jmp loop]
theorem at_key : behind key = keyCode ++ (behind key).drop keyCode.length := by decide +kernel
theorem at_209 : behind 209 = code209 ++ (behind 209).drop code209.length := by decide +kernel
theorem at_210 : behind 210 = code210 ++ behind 211 := by decide +kernel
theorem at_211 : behind 211 = code211 ++ (behind 211).drop code211.length := by decide +kernel
/-- the letter of a key that was pressed: the upper two of its 4 bytes; 0 if the firmware had none after all -/
def Firm.letter (F : Firm) (k : Nat) : UInt64 := match F.key k with | none => 0 | some x => (x <<< 32) >>> 48
/-- a wait for a key: `Good` is wanted of the screen as it is; then the next key lies in its cell -/
theorem key_ok (A' : F.Apart) {s r p c sc t} (T : At F P s r p c) (o : c.reg 11 = UInt64.ofNat V) (g : Good (sc :: t)) (k : ∀ c', At F P (pressedKey s (F.letter t.length)) r p c' → Leads F P Good Q ⟨behind loop, c', sc, sc :: t⟩) :
    Leads F P Good Q ⟨behind key, c, sc, t⟩ := by
  replace o : c.reg 11 = 2200961024 := by rw [o]; decide
  have v1 := T.home.voice; have h16 := v1.add; have h32 := v1.gate; have hw := T.home.waits; have hv := T.home.event
  have lo := T.lo; have hi := T.hi
  nums at h16 h32 hw hv lo hi
  rw [at_key]; apply does; unfold keyCode; walk [o, h16, h32, hw]
  refine call_wait 209 rfl rfl (by decide +kernel) rfl g (.wait (V + 64) (V + 96) rfl rfl (by show (2200961088 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide) (by nums; exact hv) (by show (2200961120 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)) fun c' s' R0 => ?_
  obtain ⟨m, e⟩ := R0.wait (V + 64) (V + 96) rfl rfl (by show (2200961088 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide) (by nums; exact hv) (by show (2200961120 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)
  subst e; unfold But at m; nums at m
  have T1 : At F P s r p c' := T.other fun i hi => m i (by
    unfold Steady at hi; simp only [Base.size] at hi; nums at hi; omega)
  have v1 := T1.home.voice; have h16 := v1.add; have h32 := v1.gate; have hk := T1.home.keys; have hb := T1.home.board
  nums at h16 h32 hk hb
  rw [at_209]; apply does; unfold code209; walk [h16, h32, hk, hb]
  have no : F.w8 (F.input + 8) ≠ F.fn 96 := fun e => A'.1 (by rw [← e]; simp)
  refine call 210 rfl rfl (by decide +kernel) no (.key (V + 104) rfl rfl (by show (2200961128 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)) fun c2 s2 R0 => ?_
  obtain ⟨m, e, R⟩ := R0.key (V + 104) rfl rfl (by show (2200961128 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)
  subst e; unfold But at m; nums at m R
  have T2 : At F P s r p c2 := T1.other fun i hi => m i (by
    unfold Steady at hi; simp only [Base.size] at hi; nums at hi; omega)
  rw [List.length_cons, Nat.add_sub_cancel] at R
  have fin : ∀ (q : Nat → UInt64) z, q 1 = F.letter t.length → Leads F P Good Q ⟨behind 211, ⟨q, z, c2.mem⟩, s2, s2 :: t⟩ := fun q z h => by
    rw [at_211]; apply does; unfold code211; walk [h]
    exact ⟨by decide +kernel, k _ (T2.move (CELLS + 24) _ (by rw [word_len]; decide) rfl)⟩
  rw [at_210]; apply does; unfold code210
  unfold Firm.letter at fin
  cases e : F.key t.length with
  | none =>
    rw [e] at R fin; simp only at R
    walk [R]
    exact fin _ _ rfl
  | some x =>
    rw [e] at R fin; obtain ⟨r0, l⟩ := R
    walk [r0]
    refine ⟨by decide +kernel, fin _ _ ?_⟩
    show ld8 c2.mem 2200961128 <<< 32 >>> 48 = x <<< 32 >>> 48
    have e : ∀ y : UInt64, (y <<< 32 >>> 48).toNat = y.toNat % 4294967296 / 65536 := fun y => by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]; omega
    apply UInt64.toNat_inj.1; rw [e, e, ← low_nat, (ld_half _ _ _ rfl).1]
    have := four_nat x [] [] 0 rfl; rw [List.nil_append, List.append_nil, ← l] at this
    rw [← this]; unfold nat4; simp only [Nat.zero_add]; rw [slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega), slice_get _ _ _ _ (by omega)]
end Asm
