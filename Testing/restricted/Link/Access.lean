/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- nano's side conditions of an instruction give what our step asks of the registers (`Acc`). -/
import Link.Classes

set_option maxRecDepth 100000

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Proven.Top
open Proven (xval getX)
open Proven.G
open SimW (RelW LayRv encJ encJX)
open CallProbe (J)
open Nano.V2B (I encIt encR encBt encSt bits encSt_eq encSt_bits bits_lt)

def word (j : J) : BitVec 32 := BitVec.ofNat 32 (encJX j)

theorem op_nat (n : Nat) : op (BitVec.ofNat 32 n) = BitVec.ofNat 7 n := by
  apply BitVec.eq_of_toNat_eq; simp [op]

theorem or7 (a b : Nat) : (a ||| b) % 128 = (a % 128) ||| (b % 128) := Nat.or_mod_two_pow (n := 7)
theorem sh7 (a k : Nat) (h : 7 ≤ k) : (a <<< k) % 128 = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, k = 7 + i := ⟨k - 7, by omega⟩
  rw [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_left_comm]
  exact Nat.mul_mod_right 128 _

theorem op_plain (n c : Nat) (h : n % 128 = c) : op (BitVec.ofNat 32 n) = BitVec.ofNat 7 c := by
  rw [op_nat]; apply BitVec.eq_of_toNat_eq; simp; omega

/-- an instruction that asks nothing -/
theorem acc_other (s : St) (w : BitVec 32) (c : BitVec 7) (h : op w = c)
    (a : c ≠ 0x03#7) (b : c ≠ 0x23#7) (d : c ≠ 0x67#7) : Acc s w :=
  ⟨fun e => absurd (h.symm.trans e) a, fun e => absurd (h.symm.trans e) b,
    fun e => absurd (h.symm.trans e) d⟩

/-- the fields of a load or `jalr` word -/
theorem iword (imm rs1 f3 rd o : Nat) (h1 : rs1 < 32) (h2 : f3 < 8) (h3 : rd < 32) (h4 : o < 128) :
    imm <<< 20 ||| rs1 <<< 15 ||| f3 <<< 12 ||| rd <<< 7 ||| o =
      imm * 2 ^ 20 + (rs1 * 2 ^ 15 + (f3 * 2 ^ 12 + (rd * 2 ^ 7 + o))) := by
  have a : rd <<< 7 ||| o = rd * 2 ^ 7 + o := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : o < 2 ^ 7), Nat.shiftLeft_eq]
  have b : f3 <<< 12 ||| (rd * 2 ^ 7 + o) = f3 * 2 ^ 12 + (rd * 2 ^ 7 + o) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : rd * 2 ^ 7 + o < 2 ^ 12), Nat.shiftLeft_eq]
  have c : rs1 <<< 15 ||| (f3 * 2 ^ 12 + (rd * 2 ^ 7 + o)) =
      rs1 * 2 ^ 15 + (f3 * 2 ^ 12 + (rd * 2 ^ 7 + o)) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : f3 * 2 ^ 12 + (rd * 2 ^ 7 + o) < 2 ^ 15),
      Nat.shiftLeft_eq]
  have d : imm <<< 20 ||| (rs1 * 2 ^ 15 + (f3 * 2 ^ 12 + (rd * 2 ^ 7 + o))) =
      imm * 2 ^ 20 + (rs1 * 2 ^ 15 + (f3 * 2 ^ 12 + (rd * 2 ^ 7 + o))) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt
      (by omega : rs1 * 2 ^ 15 + (f3 * 2 ^ 12 + (rd * 2 ^ 7 + o)) < 2 ^ 20), Nat.shiftLeft_eq]
  rw [Nat.or_assoc, Nat.or_assoc, Nat.or_assoc, a, b, c, d]

theorem ifields (imm rs1 f3' rd o : Nat) (h0 : imm < 4096) (h1 : rs1 < 32) (h2 : f3' < 8) (h3 : rd < 32)
    (h4 : o < 128) :
    let w := BitVec.ofNat 32 (imm <<< 20 ||| rs1 <<< 15 ||| f3' <<< 12 ||| rd <<< 7 ||| o)
    op w = BitVec.ofNat 7 o ∧ f3 w = BitVec.ofNat 3 f3' ∧ (rs1N w).val = rs1 ∧
      immI w = BitVec.ofNat 12 imm := by
  intro w
  have t : w.toNat = imm * 2 ^ 20 + (rs1 * 2 ^ 15 + (f3' * 2 ^ 12 + (rd * 2 ^ 7 + o))) := by
    show (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat, iword _ _ _ _ _ h1 h2 h3 h4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [op, BitVec.extractLsb'_toNat, t, Nat.shiftRight_zero, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [f3, BitVec.extractLsb'_toNat, t, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  · show (w.extractLsb' 15 5).toNat = rs1
    simp only [BitVec.extractLsb'_toNat, t, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [immI, BitVec.extractLsb'_toNat, t, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

theorem sfields (f : BitVec 3) (imm : BitVec 12) (rs2 rs1 : Fin 32) :
    let w := encS f imm rs2 rs1
    op w = 0x23#7 ∧ f3 w = f ∧ rs1N w = rs1 ∧ immS w = imm := by
  intro w
  have o : w.extractLsb' 0 7 = 0x23#7 := by
    simp (discharger := omega) only [w, encS, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self, Nat.reduceSub]
  have g : w.extractLsb' 12 3 = f := by
    simp (discharger := omega) only [w, encS, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self, Nat.reduceSub]
  have r : w.extractLsb' 15 5 = BitVec.ofFin rs1 := by
    simp (discharger := omega) only [w, encS, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self, Nat.reduceSub]
  have hi : w.extractLsb' 25 7 = imm.extractLsb' 5 7 := by
    simp (discharger := omega) only [w, encS, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self, Nat.reduceSub]
  have lo : w.extractLsb' 7 5 = imm.extractLsb' 0 5 := by
    simp (discharger := omega) only [w, encS, BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le, BitVec.extractLsb'_eq_self, Nat.reduceSub]
  refine ⟨o, g, ?_, ?_⟩
  · show (w.extractLsb' 15 5).toFin = rs1
    rw [r]
  · unfold immS
    rw [hi, lo]
    exact Proven.G.imm_cat imm

variable {K : LayRv} {pc : Nat} {st : CallProbe.St} {s : St}

theorem range_of (hK : K.Ok) {a : Nat} (h : SimW.wok K a) :
    (BitVec.ofNat 64 a).toNat = a ∧ a % 8 = 0 ∧ 0x80000000 ≤ a ∧ a + 8 ≤ 0x100000000 := by
  have := hK.wlo; have := hK.whi
  unfold SimW.wok at h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem range_byte (hK : K.Ok) {a : Nat} (h : SimW.sok K a ∨ SimW.bok K a) :
    (BitVec.ofNat 64 a).toNat = a ∧ 0x80000000 ≤ a ∧ a + 1 ≤ 0x100000000 := by
  have := hK.wlo; have := hK.whi; have := hK.ibh; have := hK.ibl; have := hK.obh; have := hK.obl
  have : a < 0x100000000 ∧ 0x80000000 ≤ a := by
    rcases h with (h | h) | (h | (h | h)) <;> (try simp only [SimW.wok, SimW.outB] at h) <;> omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem addr (hR : RelW K (pc, st) (low s) MisaOk) (A : Fin 32) (off : Int) (h1 : -2048 ≤ off)
    (h2 : off < 2048) (h0 : 0 ≤ ((st.x A.val).toNat : Int) + off)
    (hl : ((st.x A.val).toNat : Int) + off < 2 ^ 64) :
    xval s.regs A + (BitVec.ofNat 12 (bits off 12)).signExtend 64 =
      BitVec.ofNat 64 (CallProbe.ea (st.x A.val) off) := by
  rw [← low_x]; exact SimW.eaW hR A off h1 h2 h0 hl

theorem byte_there (hR : RelW K (pc, st) (low s) MisaOk) {a : Nat} (h : SimW.bok K a) :
    (s.mem[a]?).isSome = true := by
  rcases h with h | h
  · have := hR.w _ h (a % 8) (Nat.mod_lt _ (by decide))
    rw [show a - a % 8 + a % 8 = a by omega] at this
    show ((low s).mem[a]?).isSome = true
    rw [this]; rfl
  · show ((low s).mem[a]?).isSome = true
    rw [hR.bw a h]; rfl

/-- every instruction that nano's side conditions allow asks only what they give -/
theorem acc_of (hK : K.Ok) (hR : RelW K (pc, st) (low s) MisaOk) {C : List J} {j : J}
    (hS : SimW.SafeX K C (pc, st)) (hj : C[pc]? = some j) : Acc s (word j) := by
  unfold SimW.SafeX at hS
  simp only [hj] at hS
  have other : ∀ c : Nat, encJX j % 128 = c → c < 128 → c ≠ 3 → c ≠ 0x23 → c ≠ 0x67 →
      Acc s (word j) := fun c h l a b d =>
    acc_other s _ _ (op_plain _ _ h) (fun e => a (by have := congrArg BitVec.toNat e; simp at this; omega))
      (fun e => b (by have := congrArg BitVec.toNat e; simp at this; omega))
      (fun e => d (by have := congrArg BitVec.toNat e; simp at this; omega))
  cases j with
  | addi rd rs imm =>
    refine other 0x13 ?_ (by decide) (by decide) (by decide) (by decide)
    simp [encJX, encJ, I.enc, encIt, or7, sh7]
  | slli rd rs sh =>
    refine other 0x13 ?_ (by decide) (by decide) (by decide) (by decide)
    simp [encJX, encJ, I.enc, encIt, or7, sh7]
  | srli rd rs sh =>
    refine other 0x13 ?_ (by decide) (by decide) (by decide) (by decide)
    obtain ⟨a, b, c⟩ := hS
    rw [show encJX (.srli rd rs sh) = encJ (.srli rd rs sh) from rfl, SimW.encJ_srli _ _ _ a b c]
    simp [I.enc, encIt, or7, sh7]
  | alu o rd a b =>
    refine other 0x33 ?_ (by decide) (by decide) (by decide) (by decide)
    simp only [encJX, encJ, I.enc]
    split <;> simp [encR, or7, sh7]
  | bgeu a b o =>
    refine other 0x63 ?_ (by decide) (by decide) (by decide) (by decide)
    simp [encJX, encJ, I.enc, encBt, or7, sh7]
  | beq a b o =>
    refine other 0x63 ?_ (by decide) (by decide) (by decide) (by decide)
    simp [encJX, I.enc, encBt, or7, sh7]
  | bltu a b o =>
    refine other 0x63 ?_ (by decide) (by decide) (by decide) (by decide)
    simp [encJX, encJ, I.enc, encBt, or7, sh7]
  | blt a b o =>
    refine other 0x63 ?_ (by decide) (by decide) (by decide) (by decide)
    simp [encJX, encJ, encBt, or7, sh7]
  | bne a b o =>
    refine other 0x63 ?_ (by decide) (by decide) (by decide) (by decide)
    obtain ⟨h1, h2, rfl⟩ := hS
    rw [show encJX (.bne a b 4) = encJ (.bne a b 4) from rfl, SimW.encJ_bne _ _ h1 h2]
    simp [I.enc, encBt, or7, sh7]
  | jal rd off =>
    have hd : (UInt64.ofNat rd).toNat < 32 := by
      have := hS.1; simp; omega
    have e : word (.jal rd off) = _ := Bridge.g5_wJ _ (UInt64.ofInt (4 * off)) hd
    refine acc_other s _ 0x6f#7 ?_ (by decide) (by decide) (by decide)
    rw [e]
    simp (discharger := omega) only [op, Proven.wJ, Proven.immJ, BitVec.extractLsb'_or,
      BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le,
      BitVec.extractLsb'_eq_self, Nat.reduceSub]
    simp
  | jalr rd rs =>
    obtain ⟨rfl, h2, k, hk⟩ := hS
    have hv : (UInt64.ofNat rs).toNat = rs := by simp; omega
    have e : word (.jalr 0 rs) = BitVec.ofNat 32 (0 <<< 20 ||| rs <<< 15 ||| 0 <<< 12 ||| 0 <<< 7 ||| 0x67) := by
      have := Bridge.g2_jalr (UInt64.ofNat rs) (by omega)
      rw [hv] at this
      simpa [word, encJX, encJ] using this
    obtain ⟨o, -, r, i⟩ := ifields 0 rs 0 0 0x67 (by decide) h2 (by decide) (by decide) (by decide)
    rw [e]
    refine ⟨fun x => absurd (o.symm.trans x) (by decide),
      fun x => absurd (o.symm.trans x) (by decide), fun _ => ?_⟩
    have A : rs1N (BitVec.ofNat 32 (0 <<< 20 ||| rs <<< 15 ||| 0 <<< 12 ||| 0 <<< 7 ||| 0x67)) =
        (⟨rs, h2⟩ : Fin 32) := Fin.ext r
    rw [A, i, ← low_x, hR.x ⟨rs, h2⟩]
    have := hK.b4; have := hK.bhi
    have hk4 : (st.x rs).toNat % 4 = 0 := by
      have e1 : st.b = K.base := hR.bb
      have e2 : st.lo k = 4 * k := hR.w4 k
      rw [hk, e2]; omega
    show ((st.x rs).toBitVec + (BitVec.ofNat 12 0).signExtend 64).toNat % 4 = 0
    simpa using hk4
  | ld rd rs off =>
    obtain ⟨hrd, ha, h1, h2, h0, hw⟩ := hS
    have e : word (.ld rd rs off) = BitVec.ofNat 32
        ((bits off 12) <<< 20 ||| rs <<< 15 ||| 3 <<< 12 ||| rd <<< 7 ||| 0x03) := by
      simp [word, encJX, encJ, I.enc, encIt]
    obtain ⟨o, f, r, i⟩ := ifields (bits off 12) rs 3 rd 0x03 (bits_lt off 12) ha (by decide)
      hrd (by decide)
    obtain ⟨t, al, lo, top⟩ := range_of hK hw
    rw [e]
    refine ⟨fun _ => ?_, fun x => absurd (o.symm.trans x) (by decide),
      fun x => absurd (o.symm.trans x) (by decide)⟩
    have A : rs1N (BitVec.ofNat 32 ((bits off 12) <<< 20 ||| rs <<< 15 ||| 3 <<< 12 ||| rd <<< 7 ||| 0x03)) =
        (⟨rs, ha⟩ : Fin 32) := Fin.ext r
    have hlt : CallProbe.ea (st.x rs) off < 2 ^ 64 := by omega
    rw [A, i, f, if_pos rfl, addr hR ⟨rs, ha⟩ off h1 h2 h0
      (by show ((st.x rs).toNat : Int) + off < 2 ^ 64; unfold CallProbe.ea at hlt; omega)]
    refine ⟨by rw [t]; exact al, by rw [t]; exact lo, by rw [t]; exact top, fun k hk => ?_⟩
    rw [t]
    show ((low s).mem[CallProbe.ea (st.x rs) off + k]?).isSome = true
    rw [hR.w _ hw k hk]; rfl
  | lbu rd rs off =>
    obtain ⟨hrd, ha, h1, h2, h0, hw⟩ := hS
    have e : word (.lbu rd rs off) = BitVec.ofNat 32
        ((bits off 12) <<< 20 ||| rs <<< 15 ||| 4 <<< 12 ||| rd <<< 7 ||| 0x03) := by
      simp [word, encJX, encJ, I.enc, encIt]
    obtain ⟨o, f, r, i⟩ := ifields (bits off 12) rs 4 rd 0x03 (bits_lt off 12) ha (by decide)
      hrd (by decide)
    obtain ⟨t, lo, top⟩ := range_byte hK (.inr hw)
    rw [e]
    refine ⟨fun _ => ?_, fun x => absurd (o.symm.trans x) (by decide),
      fun x => absurd (o.symm.trans x) (by decide)⟩
    have A : rs1N (BitVec.ofNat 32 ((bits off 12) <<< 20 ||| rs <<< 15 ||| 4 <<< 12 ||| rd <<< 7 ||| 0x03)) =
        (⟨rs, ha⟩ : Fin 32) := Fin.ext r
    have hlt : CallProbe.ea (st.x rs) off < 2 ^ 64 := by omega
    rw [A, i, f, if_neg (by decide), addr hR ⟨rs, ha⟩ off h1 h2 h0
      (by show ((st.x rs).toNat : Int) + off < 2 ^ 64; unfold CallProbe.ea at hlt; omega)]
    refine ⟨Nat.mod_one _, by rw [t]; exact lo, by rw [t]; exact top, fun k hk => ?_⟩
    have : k = 0 := by omega
    subst this
    rw [t]; exact byte_there hR hw
  | sd b a off =>
    obtain ⟨hb, ha, h1, h2, h0, hw⟩ := hS
    have e : word (.sd b a off) = encS (BitVec.ofNat 3 3) (BitVec.ofNat 12 (bits off 12)) ⟨b, hb⟩ ⟨a, ha⟩ := by
      have := encSt_eq 3 (by decide) ⟨b, hb⟩ ⟨a, ha⟩ (bits off 12) (bits_lt off 12)
      rw [← encSt_bits] at this
      simpa [word, encJX, encJ, I.enc] using this
    obtain ⟨o, f, r, i⟩ := sfields (BitVec.ofNat 3 3) (BitVec.ofNat 12 (bits off 12)) ⟨b, hb⟩ ⟨a, ha⟩
    obtain ⟨t, al, lo, top⟩ := range_of hK hw
    rw [e]
    refine ⟨fun x => absurd (o.symm.trans x) (by decide), fun _ => ?_,
      fun x => absurd (o.symm.trans x) (by decide)⟩
    have hlt : CallProbe.ea (st.x a) off < 2 ^ 64 := by omega
    rw [r, i, f, if_neg (by decide), addr hR ⟨a, ha⟩ off h1 h2 h0
      (by show ((st.x a).toNat : Int) + off < 2 ^ 64; unfold CallProbe.ea at hlt; omega)]
    exact ⟨by rw [t]; exact al, by rw [t]; exact lo, by rw [t]; exact top⟩
  | sb b a off =>
    obtain ⟨hb, ha, h1, h2, h0, hw⟩ := hS
    have e : word (.sb b a off) = encS (BitVec.ofNat 3 0) (BitVec.ofNat 12 (bits off 12)) ⟨b, hb⟩ ⟨a, ha⟩ := by
      have := encSt_eq 0 (by decide) ⟨b, hb⟩ ⟨a, ha⟩ (bits off 12) (bits_lt off 12)
      rw [← encSt_bits] at this
      rw [show word (.sb b a off) = BitVec.ofNat 32 (encJ (.sb b a off)) from rfl,
        SimW.encJ_sb _ _ _ hb ha h1 h2]
      simpa [I.enc] using this
    obtain ⟨o, f, r, i⟩ := sfields (BitVec.ofNat 3 0) (BitVec.ofNat 12 (bits off 12)) ⟨b, hb⟩ ⟨a, ha⟩
    obtain ⟨t, lo, top⟩ := range_byte hK (.inl hw)
    rw [e]
    refine ⟨fun x => absurd (o.symm.trans x) (by decide), fun _ => ?_,
      fun x => absurd (o.symm.trans x) (by decide)⟩
    have hlt : CallProbe.ea (st.x a) off < 2 ^ 64 := by omega
    rw [r, i, f, if_pos (by decide), addr hR ⟨a, ha⟩ off h1 h2 h0
      (by show ((st.x a).toNat : Int) + off < 2 ^ 64; unfold CallProbe.ea at hlt; omega)]
    exact ⟨Nat.mod_one _, by rw [t]; exact lo, by rw [t]; exact top⟩

end Link
