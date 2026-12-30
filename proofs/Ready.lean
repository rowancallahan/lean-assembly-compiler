-- SPDX-License-Identifier: GPL-2.0-only
import Scanning
/-! # The start of the base: the screen, the font, the first record. Then the loop begins as the model does -/
namespace Asm
open Code Base
variable {F : Firm} {P : Progs} {Good : List Screen → Prop} {Q : World → Prop} {Z Z' : Nat → Prop}
def s110 : List Ins := List.flatten [Code.real 1 GRAPHICS, Code.real 8 (V + 168), [.num 2 0, .ld 0 11 (0x1000 + 320), .adr 15 113, .ld 14 11 32, .jr 14]]
def s113 : List Ins := List.flatten [vars, Code.good, [.ld 2 11 168]]
def s114 : List Ins := List.flatten [vars, [.ld 2 11 0x2218]]
def s115 : List Ins := List.flatten [vars, [.ld 2 11 0x2308]]
theorem at_110 : behind 110 = s110 ++ ([.lab 113] ++ behind 113) := by decide +kernel
theorem at_113 : behind 113 = s113 ++ (peekC 114 (V + 0x2200) 32 ++ ([.lab 114] ++ behind 114)) := by decide +kernel
theorem at_114 : behind 114 = s114 ++ (peekC 115 (V + 0x2300) 40 ++ ([.lab 115] ++ behind 115)) := by decide +kernel
theorem at_115 : behind 115 = s115 ++ (peekC 116 (V + 0x2400) 40 ++ ([.lab 116] ++ behind 116)) := by decide +kernel
theorem ask_screen (A : F.Apart) {font c s t} (h11 : c.reg 11 = UInt64.ofNat V) (K : Rows F P font F.devs c.mem) (hs : ¬F.Able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, s, t⟩)
    (k : ∀ c', Rows F P font F.devs c'.mem → slice c'.mem (V + 8960) 40 = F.rd F.mode 40 → slice c'.mem (V + 9216) 40 = F.rd F.info 40 → Leads F P Good Q ⟨behind 116, c', s, t⟩) : Leads F P Good Q ⟨behind 110, c, s, t⟩ := by
  replace h11 : c.reg 11 = 2200961024 := by rw [h11]; decide
  have fx : ∀ x, x ∈ [(F.boot, 384), (F.system, 104), (F.input, 24), (F.output, 16), (F.list, 8 * F.devs), (F.gop, 32), (F.mode, 40), (F.info, 40)] → F.Fixed x.1 x.2 := fun x h => .inl h
  have g := K.know.load.gate; have a := K.know.load.add; have d := ld_look K.know.boot 320 (by decide); nums at g a; replace d : ld8 c.mem 2200965440 = F.fn 320 := d
  rw [at_110]; apply does; unfold s110; walk [h11, a, g, d]
  have no : F.fn 320 ≠ F.fn 96 := fun e => A.1 (by rw [← e]; simp)
  refine call 113 rfl rfl (by decide +kernel) no (.shows (V + 168) rfl (by show (2147492112 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K.know.load.shows rfl (by show (2200961192 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)) fun c1 s1 R => ?_
  obtain ⟨m1, e, R1⟩ := R.shows (V + 168) rfl (by show (2147492112 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K.know.load.shows rfl (by show (2200961192 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)
  have ok : F.able → c1.reg 0 = 0 := fun y => R.able y (.shows (V + 168) rfl (by show (2147492112 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) K.know.load.shows rfl (by show (2200961192 : UInt64) + F.add = _; unfold Firm.real; nums; rfl) (by decide)) (.inr (.inr rfl))
  subst e; unfold But at m1; nums at m1 R1
  have K1 : Rows F P font F.devs c1.mem := K.but (fun x h => m1 x (by nums at h; omega)) (by omega)
  rw [at_113]; apply does; unfold s113
  by_cases r0 : c1.reg 0 = 0
  case neg => walk [r0]; exact ⟨by decide +kernel, hs (fun y => r0 (ok y.1)) _ K1.voice⟩
  have b1 := R1 r0; walk [r0, b1]
  refine peek_ok A rfl rfl (by decide +kernel) K1.know.load.add K1.know.load.copy K1.know.load.gate (fx (F.gop, 32) (by simp)) (by decide) fun c2 m2 => ?_
  replace m2 : c2.mem = write c1.mem (V + 8704) (F.rd F.gop 32) := m2
  have l2 := rd_len F F.gop 32
  have y2 : slice c2.mem (V + 8704) 32 = F.rd F.gop 32 := by rw [m2]; have := slice_write c1.mem (V + 8704) (F.rd F.gop 32); rwa [l2] at this
  have K2 : Rows F P font F.devs c2.mem := K1.but (fun x h => by rw [m2]; exact write_off _ _ _ _ (by rw [l2]; nums at *; omega)) (by omega)
  have e2 : ld8 c2.mem 2200969752 = F.mode := ld_look y2 24 (by decide)
  rw [at_114]; apply does; unfold s114; walk [e2]
  refine peek_ok A rfl rfl (by decide +kernel) K2.know.load.add K2.know.load.copy K2.know.load.gate (fx (F.mode, 40) (by simp)) (by decide) fun c3 m3 => ?_
  replace m3 : c3.mem = write c2.mem (V + 8960) (F.rd F.mode 40) := m3
  have l3 := rd_len F F.mode 40
  have y3 : slice c3.mem (V + 8960) 40 = F.rd F.mode 40 := by rw [m3]; have := slice_write c2.mem (V + 8960) (F.rd F.mode 40); rwa [l3] at this
  have K3 : Rows F P font F.devs c3.mem := K2.but (fun x h => by rw [m3]; exact write_off _ _ _ _ (by rw [l3]; nums at *; omega)) (by omega)
  have e3 : ld8 c3.mem 2200969992 = F.info := ld_look y3 8 (by decide)
  rw [at_115]; apply does; unfold s115; walk [e3]
  refine peek_ok A rfl rfl (by decide +kernel) K3.know.load.add K3.know.load.copy K3.know.load.gate (fx (F.info, 40) (by simp)) (by decide) fun c4 m4 => ?_
  replace m4 : c4.mem = write c3.mem (V + 9216) (F.rd F.info 40) := m4
  have l4 := rd_len F F.info 40
  refine k c4 (K3.but (fun x h => by rw [m4]; exact write_off _ _ _ _ (by rw [l4]; nums at *; omega)) (by omega)) (by rw [m4, slice_other _ _ _ _ _ (by nums; omega)]; exact y3) (by rw [m4]; have := slice_write c3.mem (V + 9216) (F.rd F.info 40); rwa [l4] at this)
/-- the pieces of the last part: the size of the screen; its lines; its memory; how many devices -/
def s116 : List Ins := List.flatten [vars, [.num 3 (Code.W + 0x1300000), .ld 0 11 0x2404, .st 3 0 0, .shr 0 32, .cmpi 0 65537, .jcc atLeast stop, .st 11 128 0, .ld 1 11 0x2420], Code.low 1]
def s116b : List Ins := [.ld 0 11 0x2408, .shr 0 32, .shl 0 32, .or 0 1, .st 3 8 0, .cmpi 1 16385, .jcc atLeast stop, .shl 1 2, .st 11 120 1, .ld 0 11 0x2318, .st 11 112 0, .ld 0 11 0x2320, .num 1 0xFFFFFFFF, .cmp 0 1, .jcc below 117, .mov 0 1, .lab 117]
def s117 : List Ins := [.ld 1 11 136, .shl 1 32, .or 0 1, .st 3 16 0, .num 12 FONTS, .num 13 (Code.W + 0x1340000), .num 3 TABLE, .ld 14 3 184, .adr 10 118, .jmp move]
def s118 : List Ins := List.flatten [vars, [.num 3 REC, .st 11 0 3, .num 0 (15 + 384 * 4294967296), .st 3 0 0, .num 0 (3 * 4294967296), .st 3 8 0, .lea 3 3 16, .st 11 216 3, .jmp loop]]
theorem at_116 : behind 116 = s116 ++ (s116b ++ behind 117) := by decide +kernel
theorem at_117 : behind 117 = s117 ++ (behind 117).drop s117.length := by decide +kernel
theorem at_118 : behind 118 = s118 ++ (behind 118).drop s118.length := by decide +kernel
/-- what the first record needs -/
structure Full (F : Firm) (P : Progs) (font : List UInt8) (m : Mem) : Prop where
  home : Home F P m
  zero : ∀ x < Base.size, x < INFO ∨ INFO + 32 + 16 * F.devs ≤ x → x < FONT ∨ FONT + font.length ≤ x → m (Code.W + x) = 0
  rows : ∀ j < F.devs, slice m (Code.W + INFO + 32 + 16 * j) 16 = row F j
  screen : slice m (Code.W + INFO) 24 = Base.le4 (F.w4 (F.info + 4)) ++ Base.le4 F.high ++ Base.le4 F.step ++ Base.le4 (F.w4 (F.info + 12)) ++ Base.le4 (min (F.w8 (F.mode + 32)).toNat 4294967295) ++ Base.le4 F.devs
  font : slice m (Code.W + FONT) font.length = font
theorem Voice.but {m m'} (h : Voice F m) (e : ∀ i, V + 16 ≤ i → i < V + 96 → m' i = m i) : Voice F m' := by
  have g : ∀ b x, ld8 m b = x → V + 16 ≤ b ∧ b + 8 ≤ V + 96 → ld8 m' b = x := fun b x h q => by rw [← h]; exact ld_congr fun i i1 i2 => e i (by omega) (by omega)
  exact ⟨g _ _ h.add (by decide), g _ _ h.gate (by decide), g _ _ h.say (by decide), g _ _ h.me (by decide)⟩
theorem rd_two (F : Firm) (p : UInt64) : F.rd p 8 = Base.le4 (F.w4 p) ++ Base.le4 (F.w4 (p + 4)) := by
  have h : ∀ b0 b1 b2 b3 : UInt8, Base.le4 (nat4 [b0, b1, b2, b3] 0) = [b0, b1, b2, b3] := by
    intro b0 b1 b2 b3; have c0 := b0.toNat_lt; have c1 := b1.toNat_lt; have c2 := b2.toNat_lt; have c3 := b3.toNat_lt
    simp only [Base.le4, Path.four, nat4, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp <;> omega
  have e : ∀ q, F.rd q 4 = [F.byte q, F.byte (q + 1), F.byte (q + 2), F.byte (q + 3)] := fun q => by simp [Firm.rd, List.range_succ]
  unfold Firm.w4; rw [e, e, h, h]; simp [Firm.rd, List.range_succ, UInt64.add_assoc]
theorem last_ok {font c s t} (K : Rows F P font F.devs c.mem) (hs : ¬F.Able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, s, t⟩) (y1 : slice c.mem (V + 8960) 40 = F.rd F.mode 40) (y2 : slice c.mem (V + 9216) 40 = F.rd F.info 40)
    (k : ∀ c', Full F P font c'.mem → ld8 c'.mem V = UInt64.ofNat REC → ld8 c'.mem (V + 216) = UInt64.ofNat (REC + 16) → slice c'.mem REC 16 = begin1 → Leads F P Good Q ⟨behind loop, c', s, t⟩) : Leads F P Good Q ⟨behind 116, c, s, t⟩ := by
  have few := K.few; have V' := K.voice
  have x1 := slice_look y2 4 8 (by decide); have x2 := slice_look y2 8 8 (by decide); have x3 := slice_look y2 32 8 (by decide)
  have h1 := ld_half _ _ _ x1; have h2 := ld_half _ _ _ x2; have h3 := ld_half _ _ _ x3
  rw [w4_rd _ _ _ (.inl rfl), w4_rd _ _ _ (.inr rfl)] at h1 h2 h3
  have z1 : ld8 c.mem 2200970008 = F.screen := ld_look y1 24 (by decide); have z2 : ld8 c.mem 2200970016 = F.w8 (F.mode + 32) := ld_look y1 32 (by decide)
  have w1 : word (ld8 c.mem 2200970244) = Base.le4 (F.w4 (F.info + 4)) ++ Base.le4 F.high := by
    have := word_ld c.mem 2200970244; rw [this]; have e : slice c.mem 2200970244 8 = _ := x1; rw [e, rd_two]; unfold Firm.high; rw [UInt64.add_assoc]; rfl
  replace h1 : (ld8 c.mem 2200970244 >>> 32).toNat = F.high := by have := h1.2; nums at this; rw [this]; unfold Firm.high; rw [UInt64.add_assoc]; rfl
  replace h2 : (ld8 c.mem 2200970248 >>> 32).toNat = F.w4 (F.info + 12) := by have := h2.2; nums at this; rw [this, UInt64.add_assoc]; rfl
  replace h3 : (ld8 c.mem 2200970272 <<< 32 >>> 32).toNat = F.step := by have := h3.1; nums at this; rw [this]; simp [Firm.step]
  generalize hg1 : ld8 c.mem 2200970244 >>> 32 = g1 at *; generalize hg2 : ld8 c.mem 2200970248 >>> 32 = g2 at *; generalize hg3 : ld8 c.mem 2200970272 <<< 32 >>> 32 = g3 at *
  rw [at_116]; apply does; unfold s116; walk [hg1, hg3]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h1, UInt64.reduceToNat]
  refine ⟨fun q => ⟨by decide +kernel, hs (fun y => by have := y.2.2.1; omega) _ (V'.but fun i i1 i2 => by simp only; rw [write_off _ _ _ _ (by rw [word_len]; nums at i1; omega)])⟩, fun few2 => ?_⟩
  generalize hma : write (write c.mem 2184183808 (word (ld8 c.mem 2200970244))) 2200961152 (word g1) = ma
  have oa : ∀ i, (i < 2184183808 ∨ 2184183816 ≤ i) → (i < 2200961152 ∨ 2200961160 ≤ i) → ma i = c.mem i := fun i i1 i2 => by
    rw [← hma, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
  have la : ∀ b, 2200961160 ≤ b → ld8 ma b = ld8 c.mem b := fun b h => ld_congr fun i _ _ => oa i (by omega) (by omega)
  have a1 : ld8 ma 2200970248 = ld8 c.mem 2200970248 := la _ (by decide)
  have a2 : ld8 ma 2200970008 = F.screen := (la _ (by decide)).trans z1
  have a3 : ld8 ma 2200970016 = F.w8 (F.mode + 32) := (la _ (by decide)).trans z2
  generalize hw2 : g2 <<< 32 ||| g3 = w2
  have w2e : word w2 = Base.le4 F.step ++ Base.le4 (F.w4 (F.info + 12)) := by rw [← hw2, UInt64.or_comm, word_two _ _ (by rw [h3]; exact nat4_lt _ _) (by rw [h2]; exact nat4_lt _ _), h3, h2]
  apply does; unfold s116b; walk [a1, a2, a3, hg2, hw2]
  generalize hmb : write (write (write ma 2184183816 (word w2)) 2200961144 (word (g3 <<< 2))) 2200961136 (word F.screen) = mb
  have ob : ∀ i, (i < 2184183808 ∨ 2184183824 ≤ i) → (i < 2200961136 ∨ 2200961160 ≤ i) → mb i = c.mem i := fun i i1 i2 => by
    rw [← hmb, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), oa i (by omega) (by omega)]
  have lb : ∀ b, (b + 8 ≤ 2184183808 ∨ 2184183824 ≤ b) → (b + 8 ≤ 2200961136 ∨ 2200961160 ≤ b) → ld8 mb b = ld8 c.mem b := fun b h h' => ld_congr fun i _ _ => ob i (by omega) (by omega)
  have b1 : ld8 mb 2200961160 = UInt64.ofNat F.devs := (lb _ (by decide) (by decide)).trans K.count
  have b2 : ld8 mb 2147492024 = UInt64.ofNat font.length := (lb _ (by decide) (by decide)).trans K.know.load.size
  have hv : ld8 mb 2200961136 = F.screen := by rw [← hmb]; exact ld_same ..
  have hw : ld8 mb 2200961144 = g3 <<< 2 := by rw [← hmb, ld_other' _ _ _ _ (by omega), ld_same]
  have hh : ld8 mb 2200961152 = g1 := by rw [← hmb, ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ← hma, ld_same]
  have r1 : slice mb 2184183808 8 = Base.le4 (F.w4 (F.info + 4)) ++ Base.le4 F.high := by
    rw [← hmb, slice_other _ _ _ _ _ (by rw [word_len]; omega), slice_other _ _ _ _ _ (by rw [word_len]; omega), slice_other _ _ _ _ _ (by rw [word_len]; omega), ← hma, slice_other _ _ _ _ _ (by rw [word_len]; omega), ← w1]; exact slice_write ..
  have r2 : slice mb 2184183816 8 = Base.le4 F.step ++ Base.le4 (F.w4 (F.info + 12)) := by
    rw [← hmb, slice_other _ _ _ _ _ (by rw [word_len]; omega), slice_other _ _ _ _ _ (by rw [word_len]; omega), ← w2e]; exact slice_write ..
  have dn : (UInt64.ofNat F.devs).toNat = F.devs := by simp; omega
  have sm := K.know.load.small
  have fn : (UInt64.ofNat font.length).toNat = font.length := by simp; omega
  have go : ∀ c' : Cpu, F.step ≤ 16384 → c'.mem = mb → (c'.reg 0).toNat = min (F.w8 (F.mode + 32)).toNat 4294967295 → c'.reg 3 = 2184183808 → c'.reg 11 = 2200961024 → Leads F P Good Q ⟨behind 117, c', s, t⟩ := by
    intro c' few3 m r0 r3 r11
    have q1 : ∀ v, ld8 (write mb 2184183824 (word v)) 2147492024 = ld8 mb 2147492024 := fun v => ld_other' _ _ _ _ (by omega)
    rw [at_117]; apply does; unfold s117; walk [m, r3, r11, b1, b2, q1]
    generalize hw3 : c'.reg 0 ||| UInt64.ofNat F.devs <<< 32 = w3
    have w3e : word w3 = Base.le4 (min (F.w8 (F.mode + 32)).toNat 4294967295) ++ Base.le4 F.devs := by rw [← hw3, word_two _ _ (by rw [r0]; omega) (by rw [dn]; omega), r0, dn]
    have of : slice (write mb 2184183824 (word w3)) FONTS font.length = font := by
      rw [slice_other _ _ _ _ _ (by nums; omega), slice_congr fun i i1 i2 => ob i (by nums at i2; omega) (by nums at i2; omega)]; exact K.know.load.font
    refine ⟨by decide +kernel, move_ok (L := 118) font.length FONTS (Code.W + FONT) rfl (by decide +kernel) (by show UInt64.toNat 2147495936 = _; decide) (by show UInt64.toNat 2184445952 = _; decide) fn (.inl (by nums; omega)) (by unfold canWrite; simp only [FONT]; nums; omega) (by simp only [FONT]; nums; omega) fun c2 _ m2 => ?_⟩
    replace m2 : c2.mem = write (write mb 2184183824 (word w3)) (Code.W + FONT) font := by rw [m2]; exact congrArg _ of
    rw [at_118]; apply does; unfold s118; walk []
    have o2 : ∀ i, (i < 2184183824 ∨ 2184183832 ≤ i) → (i < 2184445952 ∨ 2184445952 + font.length ≤ i) → c2.mem i = mb i := fun i i1 i2 => by
      rw [m2, write_off _ _ _ _ (by simp only [FONT]; nums; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    generalize hm9 : write (write (write (write c2.mem 2200961024 (word 2197815296)) 2197815296 (word 1649267441679)) 2197815304 (word 12884901888)) 2200961240 (word 2197815312) = m9
    have o9 : ∀ i, (i < 2200961024 ∨ 2200961032 ≤ i) → (i < 2197815296 ∨ 2197815312 ≤ i) → (i < 2200961240 ∨ 2200961248 ≤ i) → m9 i = c2.mem i := fun i i1 i2 i3 => by
      rw [← hm9, write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    -- all that was there and has not been written since
    have all : ∀ i, (i < 2184183808 ∨ 2184183832 ≤ i) → (i < 2184445952 ∨ 2184445952 + font.length ≤ i) → (i < 2200961136 ∨ 2200961160 ≤ i) → (i < 2200961024 ∨ 2200961032 ≤ i) → (i < 2197815296 ∨ 2197815312 ≤ i) → (i < 2200961240 ∨ 2200961248 ≤ i) → m9 i = c.mem i := fun i i1 i2 i3 i4 i5 i6 => by
      rw [o9 i i4 i5 i6, o2 i (by omega) i2, ob i (by omega) i3]
    have L : ∀ b x, ld8 c.mem b = x → (b + 8 ≤ 2164260864 ∨ (2200961032 ≤ b ∧ b + 8 ≤ 2200961136) ∨ (2200961160 ≤ b ∧ b + 8 ≤ 2200961240) ∨ 2200961248 ≤ b) → ld8 m9 b = x := fun b x h q => by
      rw [← h]; exact ld_congr fun i i1 i2 => all i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have L2 : ∀ b x, ld8 mb b = x → (2200961136 ≤ b ∧ b + 8 ≤ 2200961160) → ld8 m9 b = x := fun b x h q => by
      rw [← h]; exact ld_congr fun i i1 i2 => by rw [o9 i (by omega) (by omega) (by omega), o2 i (by omega) (by omega)]
    have KL := K.know.load
    refine ⟨by decide +kernel, k _ ⟨⟨⟨L _ _ KL.add (by decide), L _ _ KL.gate (by decide), L _ _ K.say (by decide), L _ _ K.know.me (by decide)⟩, L _ _ KL.copy (by decide), L _ _ K.know.keys (by decide), L _ _ K.know.event (by decide), L _ _ K.know.board (by decide),
      L2 _ _ hv (by decide), (L2 _ _ hw (by decide)).trans ?_, (L2 _ _ hh (by decide)).trans (ofNat_nat _ _ h1), L _ _ K.count (by decide), L _ _ (ld_look K.know.boot 96 (by decide)) (by decide), fun j hj => ⟨?_, ?_, ?_⟩, fun j hj => L _ _ (KL.table j hj) (by nums; omega), few, few3, by omega⟩, fun x h i1 i2 => ?_, fun j hj => ?_, ?_, ?_⟩ ?_ ?_ ?_⟩
    · apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftLeft, h3]; simp [Nat.shiftLeft_eq]; omega
    · exact L _ _ (K.dev j hj).1 (by nums; omega)
    · rw [L _ _ rfl (by nums; omega)]; exact (K.dev j hj).2.1
    · exact L _ _ (K.dev j hj).2.2 (by nums; omega)
    · simp only [INFO, FONT, Base.size] at *; rw [all _ (by nums; omega) (by nums; omega) (by nums; omega) (by nums; omega) (by nums; omega) (by nums; omega)]; exact KL.zero x (by simp only [Base.size]; omega) (by omega)
    · rw [slice_congr fun i i1 i2 => all i (by simp only [INFO] at *; nums at *; omega) (by simp only [INFO] at *; nums at *; omega) (by simp only [INFO] at *; nums at *; omega) (by simp only [INFO] at *; nums at *; omega) (by simp only [INFO] at *; nums at *; omega) (by simp only [INFO] at *; nums at *; omega)]; exact K.rows j hj
    · have e : ∀ b, 2184183808 ≤ b → b + 8 ≤ 2184183832 → slice m9 b 8 = slice (write mb 2184183824 (word w3)) b 8 := fun b b1 b2 => slice_congr fun i i1 i2 => by
        rw [o9 i (by omega) (by omega) (by omega), m2, write_off _ _ _ _ (by simp only [FONT]; nums; omega)]
      show slice m9 2184183808 (8 + (8 + 8)) = _
      rw [slice_append, slice_append, e _ (by omega) (by omega), e _ (by omega) (by omega), e _ (by omega) (by omega), slice_other _ _ _ _ _ (by omega), slice_other _ _ _ _ _ (by omega), r1, r2]
      have := slice_write mb 2184183824 (word w3); rw [word_len] at this; rw [this, w3e]; simp only [List.append_assoc]
    · rw [slice_congr fun i i1 i2 => o9 i (by simp only [FONT] at *; nums at *; omega) (by simp only [FONT] at *; nums at *; omega) (by simp only [FONT] at *; nums at *; omega), m2]; exact slice_write ..
    · nums; rw [← hm9, ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same]; decide
    · nums; rw [← hm9, ld_same]; decide
    · show slice m9 2197815296 (8 + 8) = _
      have a1 := slice_write (write c2.mem 2200961024 (word 2197815296)) 2197815296 (word 1649267441679); have a2 := slice_write (write (write c2.mem 2200961024 (word 2197815296)) 2197815296 (word 1649267441679)) 2197815304 (word 12884901888)
      rw [word_len] at a1 a2
      have e1 : slice m9 2197815296 8 = word 1649267441679 := by rw [← hm9, slice_other _ _ _ _ _ (by rw [word_len]; omega), slice_other _ _ _ _ _ (by rw [word_len]; omega)]; exact a1
      have e2 : slice m9 2197815304 8 = word 12884901888 := by rw [← hm9, slice_other _ _ _ _ _ (by rw [word_len]; omega)]; exact a2
      rw [slice_append, e1]; show _ ++ slice m9 2197815304 8 = _; rw [e2]; decide
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h3, UInt64.reduceToNat]
  refine ⟨fun q => ⟨by decide +kernel, hs (fun y => by have := y.2.2.2; omega) _ (V'.but fun i i1 i2 => by simp only; rw [write_off _ _ _ _ (by rw [word_len]; nums at i1; omega), oa i (by nums at i1; omega) (by nums at i2; omega)])⟩, fun few3 => ⟨fun h => ⟨by decide +kernel, go _ (by omega) rfl ?_ rfl rfl⟩, fun h => go _ (by omega) rfl ?_ rfl rfl⟩⟩
  · show (F.w8 (F.mode + 32)).toNat = _; omega
  · show UInt64.toNat 4294967295 = _; simp only [UInt64.reduceToNat]; omega
/-! ## The start as the model wants it -/
/-- **what is wanted of the disks**: the firmware says of each whether something is in it; a read gives as many bytes as were wanted, or fails; if it does not fail, it gives the same bytes each time. `sector i s`: 512 bytes -/
structure Disks (F : Firm) (sector : Nat → Nat → List UInt8) : Prop where
  flag : ∀ i < F.devs, F.byte (F.media i + 5) = 0 ∨ F.byte (F.media i + 5) = 1
  size : ∀ i s, (sector i s).length = 512
  long : ∀ d s n l, F.read d s n = some l → l.length = n
  first : ∀ i < F.devs, ∀ l, 512 ≤ F.bytes i → F.read i 0 (F.bytes i) = some l → l.take 512 = sector i 0
  same : ∀ i < F.devs, F.bytes i = 512 → ∀ s n l, F.read i s (n * 512) = some l → l = (List.range' s n).flatMap (sector i)
def device (F : Firm) (sector : Nat → Nat → List UInt8) (i : Nat) : Device := ⟨F.byte (F.media i + 5) = 1, F.bytes i, (F.w8 (F.media i + 24)).toNat, sector i⟩
def devices (F : Firm) (sector : Nat → Nat → List UInt8) : List Device := (List.range F.devs).map (device F sector)
/-- the screen of this firmware, with this font: letters of `w` times `h` points -/
def display (F : Firm) (w h : UInt8) (font : List UInt8) : Display := ⟨F.w4 (F.info + 4), F.high, F.step, F.w4 (F.info + 12), min (F.w8 (F.mode + 32)).toNat 4294967295, w, h, font⟩
theorem booted {sector w h font} {m : Mem} (hf : font.length = 95 * w.toNat * h.toNat) (hs : (w :: h :: font).length ≤ 65536) (D : Disks F sector) (H : Full F P (w :: h :: font) m) : Booted (outside F P) (display F w h font) (devices F sector) (fun i => m (Code.W + i)) := by
  have few := H.home.few
  have sl : ∀ a n, slice (fun i => m (Code.W + i)) a n = slice m (Code.W + a) n := fun a n => by simp only [slice, Nat.add_assoc]
  have dl : (devices F sector).length = F.devs := by simp [devices]
  have di : ∀ i (h : i < (devices F sector).length), (devices F sector)[i] = device F sector i := fun i h => by simp [devices]
  have bl : ∀ i, F.bytes i < 2 ^ 32 := fun i => by unfold Firm.bytes Firm.w4; split; exact nat4_lt _ _; decide
  refine ⟨by rw [sl, dl]; exact H.screen, ⟨nat4_lt _ _, nat4_lt _ _, nat4_lt _ _, nat4_lt _ _, by simp only [display]; omega⟩, by rw [dl]; exact few.1, fun i hi => ?_, fun d hd => ?_, ?_, ⟨hf, by simp only [display, List.length_cons] at *; omega⟩, fun i hi i1 i2 => ?_, fun d s n l e => D.long d s n l e, fun i hi l => ?_, fun i hi => ?_, dl.symm, rfl, rfl⟩
  · rw [dl] at hi; rw [sl, di, show Code.W + (INFO + 32 + 16 * i) = Code.W + INFO + 32 + 16 * i by omega, H.rows i hi]; unfold row device; simp only [UInt64.ofNat_toNat]
    rcases D.flag i hi with e | e <;> rw [e] <;> rfl
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd; exact ⟨bl i, UInt64.toNat_lt _, D.size i⟩
  · rw [sl]; have := H.font; simp only [display]; rw [List.length_cons, List.length_cons] at this; rw [Nat.add_comm 2]; exact this
  · exact H.zero i hi (by omega) (by omega)
  · rw [di]; rw [dl] at hi; exact D.first i hi l
  · rw [di]; rw [dl] at hi; exact D.same i hi
/-- **the start**: it ends at the head of the loop, as the model begins, or at `stop`; there only if the firmware is not `Able` -/
theorem begins' (A : F.Apart) {sector w h font c s} (hf : font.length = 95 * w.toNat * h.toNat) (hs : (w :: h :: font).length ≤ 65536) (D : Disks F sector) (L : Loaded F P (w :: h :: font) (fun _ => True) c.mem)
    (st : ¬F.Able → ∀ c, Voice F c.mem → Leads F P Good Q ⟨behind stop, c, s, []⟩)
    (k : ∀ w0 c, Booted (outside F P) (display F w h font) (devices F sector) w0 → At F P ⟨w0, []⟩ begin1 REC c → Shows F [] s → Leads F P Good Q ⟨behind loop, c, s, []⟩) : Leads F P Good Q ⟨prog, c, s, []⟩ := by
  refine first_calls A L fun c1 K h8 => ?_
  refine list_devices A K h8 st fun c2 r2 R2 => ?_
  have all : ∀ n i, i + n = F.devs → ∀ c, c.reg 11 = UInt64.ofNat V → Rows F P (w :: h :: font) i c.mem → Leads F P Good Q ⟨behind 107, c, s, []⟩ := by
    intro n; induction n with
    | zero =>
      intro i e c r R; obtain rfl : i = F.devs := by omega
      have r' : c.reg 11 = 2200961024 := by rw [r]; decide
      have n1 := R.next; have n2 := R.count; nums at n1 n2
      rw [at_107]; apply does; unfold s107; walk [r', n1, n2]
      exact ⟨by decide +kernel, ask_screen A (by exact r) (by exact R) st fun c4 R4 y1 y2 => last_ok R4 st y1 y2 fun c5 H p e b => k _ _ (booted hf hs D H) ⟨H.home, fun _ _ => rfl, p, e, Nat.le_refl _, by decide, b⟩ fun Y X b _ _ h => by simp [lit] at h⟩
    | succ n ih => intro i e c r R; exact one_device A r R (by omega) st fun c' r' R' => ih (i + 1) (by omega) c' r' R'
  exact all F.devs 0 (by omega) c2 r2 R2
theorem begins (A : F.Apart) {sector w h font c s} (hf : font.length = 95 * w.toNat * h.toNat) (hs : (w :: h :: font).length ≤ 65536) (D : Disks F sector) (L : Loaded F P (w :: h :: font) (fun _ => True) c.mem) :
    Leads F P Good (fun w' => ((∃ w0, Booted (outside F P) (display F w h font) (devices F sector) w0 ∧ Live F P w0 0 w') ∨ w'.code = behind 215) ∧ w'.seen = []) ⟨prog, c, s, []⟩ :=
  begins' A hf hs D L (fun _ c v => dead A v fun c s => ⟨.inr rfl, rfl⟩) fun w0 c B T Sh => .here ⟨.inl ⟨w0, B, rfl, ⟨w0, []⟩, begin1, REC, T, Sh, fun m out g => ⟨m, [], g, by simp [total], rfl⟩⟩, rfl⟩
end Asm
