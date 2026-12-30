-- SPDX-License-Identifier: GPL-2.0-only
import Moves
import Pieces
/-! # `prep`: what runs before the base
start/base.lean, `Code.Prep.prep`: machine code that lies where the firmware has loaded it. So nothing here is at a fixed address, and which addresses there are is a parameter, `own`. That Kraken's model does the same with the bytes: code/Early86.lean. -/
namespace Early
open Code Code.Prep Base Asm
/-- the code of `prep` behind label `n` -/
@[irreducible] def to (n : Nat) : List Ins := after n prep
/-- `n` bytes from `a` on are there -/
def can (own : Nat → Prop) (a n : Nat) : Prop := a + n ≤ 2 ^ 64 ∧ ∀ k < n, own (a + k)
/-- what changes registers only -/
def quiet (c : Cpu) : Ins → Option Cpu
  | .add d s => some (c.set d (c.reg d + c.reg s)) | .or d s => some (c.set d (c.reg d ||| c.reg s)) | .and d s => some (c.set d (c.reg d &&& c.reg s)) | .sub d s => some (c.set d (c.reg d - c.reg s))
  | .mov d s => some (c.set d (c.reg s)) | .shl d n => some (c.set d (c.reg d <<< UInt64.ofNat n)) | .shr d n => some (c.set d (c.reg d >>> UInt64.ofNat n)) | .num d n => some (c.set d (UInt64.ofNat n))
  | .lea d b n => some (c.set d (c.reg b + off n)) | .cmp d s => some { c with cmp := some (c.reg d, c.reg s) } | .cmpi d n => some { c with cmp := some (c.reg d, off n) } | .lab _ => some c | _ => none
/-- **from code `l` and registers and memory `c` on, the machine comes to code and registers in `Q`**, and touches on the way only what is there -/
inductive Gets (own : Nat → Prop) (Q : List Ins → Cpu → Prop) : List Ins → Cpu → Prop
  | here {l c} : Q l c → Gets own Q l c
  | op {i l c c'} : quiet c i = some c' → Gets own Q l c' → Gets own Q (i :: l) c
  | ld {d b n l c} : can own (c.addr b n) 8 → Gets own Q l (c.set d (ld8 c.mem (c.addr b n))) → Gets own Q (.ld d b n :: l) c
  | st {b n s l c} : can own (c.addr b n) 8 → Gets own Q l (c.put (c.addr b n) (word (c.reg s))) → Gets own Q (.st b n s :: l) c
  | jcc {k n l c a b} : c.cmp = some (a, b) → (holds k a b → Gets own Q (to n) c) → (¬ holds k a b → Gets own Q l c) → Gets own Q (.jcc k n :: l) c
  | jmp {n l c} : Gets own Q (to n) c → Gets own Q (.jmp n :: l) c
theorem Gets.trans {own Q R l c} (h : Gets own Q l c) (g : ∀ l c, Q l c → Gets own R l c) : Gets own R l c := by
  induction h with
  | here q => exact g _ _ q
  | op a _ ih => exact .op a ih
  | ld a _ ih => exact .ld a ih
  | st a _ ih => exact .st a ih
  | jcc a _ _ i1 i2 => exact .jcc a i1 i2
  | jmp _ ih => exact .jmp ih
/-! ## Numbers -/
theorem off_nat {n : Nat} (h : n < 2147483648) : off n = UInt64.ofNat n := if_pos h
theorem off_minus {n a : Nat} (h : 0 < n) (h' : n < 2147483648) (g : n ≤ a) : UInt64.ofNat a + off (minus n) = UInt64.ofNat (a - n) := by
  unfold off minus; rw [if_neg (by omega)]; apply UInt64.toNat_inj.1
  simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_ofNat']; rw [show (4294967296 : UInt64).toNat = 4294967296 from rfl]; omega
theorem addr_at {c : Cpu} {b n a : Nat} (h : c.reg b = UInt64.ofNat a) (hn : n < 2147483648) (l : a + n < 2 ^ 64) : c.addr b n = a + n := by
  unfold Cpu.addr; rw [h, off_nat hn, ← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt l]
theorem lea_at {c : Cpu} {b n a : Nat} (h : c.reg b = UInt64.ofNat a) (hn : n < 2147483648) : c.reg b + off n = UInt64.ofNat (a + n) := by rw [h, off_nat hn, UInt64.ofNat_add]
/-! ## The loops -/
/-- the registers that a loop leaves alone -/
def Keeps (l : List Nat) (c c' : Cpu) : Prop := ∀ i, i ∉ l → c'.reg i = c.reg i
variable {own : Nat → Prop} {Q : List Ins → Cpu → Prop}
theorem copies {n rest} (at' : to n = [.ld 0 8 0, .st 9 0 0, .lea 8 8 8, .lea 9 9 8, .cmp 9 10, .jcc below n] ++ rest) (k : Nat) : ∀ {x y : Nat} {c : Cpu}, c.reg 8 = UInt64.ofNat x → c.reg 9 = UInt64.ofNat y → c.reg 10 = UInt64.ofNat (y + 8 * (k + 1)) →
    can own x (8 * (k + 1)) → can own y (8 * (k + 1)) → y + 8 * (k + 1) < 2 ^ 64 → x + 8 * (k + 1) < 2 ^ 64 → (x + 8 * (k + 1) ≤ y ∨ y + 8 * (k + 1) ≤ x) →
    (∀ c', Keeps [0, 8, 9] c c' → c'.mem = write c.mem y (slice c.mem x (8 * (k + 1))) → c'.reg 8 = UInt64.ofNat (x + 8 * (k + 1)) → c'.reg 9 = UInt64.ofNat (y + 8 * (k + 1)) → Gets own Q rest c') → Gets own Q (to n) c := by
  induction k with
  | zero =>
    intro x y c h8 h9 h10 rx ry ly lx d g
    rw [at']; refine .ld (by rw [addr_at h8 (by decide) (by omega)]; exact rx) ?_
    refine .st (by rw [addr_at (a := y) (by exact h9) (by decide) (by omega)]; exact ry) ?_
    refine .op rfl (.op rfl (.op rfl (.jcc rfl (fun h => absurd h ?_) fun _ => ?_)))
    · show ¬ holds 2 (c.reg 9 + off 8) (c.reg 10); rw [lea_at h9 (by decide), h10]; simp only [holds, if_true]; exact UInt64.lt_irrefl _
    · refine g _ (fun i hi => ?_) ?_ (lea_at h8 (by decide)) (lea_at h9 (by decide))
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; simp [Cpu.set, Cpu.put, hi]
      · show write c.mem _ (word (ld8 c.mem _)) = _; rw [word_ld, addr_at h8 (by decide) (by omega), addr_at (a := y) (by exact h9) (by decide) (by omega)]; rfl
  | succ k ih =>
    intro x y c h8 h9 h10 rx ry ly lx d g
    rw [at']; refine .ld (by rw [addr_at h8 (by decide) (by omega)]; exact ⟨by omega, fun i hi => rx.2 i (by omega)⟩) ?_
    refine .st (by rw [addr_at (a := y) (by exact h9) (by decide) (by omega)]; exact ⟨by omega, fun i hi => ry.2 i (by omega)⟩) ?_
    refine .op rfl (.op rfl (.op rfl (.jcc rfl (fun _ => ?_) fun h => absurd ?_ h)))
    · refine ih (x := x + 8) (y := y + 8) (lea_at h8 (by decide)) (lea_at h9 (by decide)) (h10.trans (by congr 1; omega)) ⟨by omega, fun i hi => by rw [Nat.add_assoc]; exact rx.2 _ (by omega)⟩ ⟨by omega, fun i hi => by rw [Nat.add_assoc]; exact ry.2 _ (by omega)⟩ (by omega) (by omega) (by omega) ?_
      intro c' kp m e8 e9; refine g c' (fun i hi => ?_) ?_ (e8.trans (by congr 1; omega)) (e9.trans (by congr 1; omega))
      · rw [kp i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; simp [Cpu.set, Cpu.put, hi]
      · rw [m]; show write (write c.mem _ (word (ld8 c.mem _))) (y + 8) (slice (write c.mem _ (word (ld8 c.mem _))) (x + 8) _) = _
        rw [word_ld, addr_at h8 (by decide) (by omega), addr_at (a := y) (by exact h9) (by decide) (by omega), slice_other _ _ _ _ _ (by rw [slice_len]; omega), show 8 * (k + 1 + 1) = 8 + 8 * (k + 1) by omega, slice_append, ← write_append, slice_len]; rfl
    · show holds 2 (c.reg 9 + off 8) (c.reg 10); rw [lea_at h9 (by decide), h10]
      simp only [holds, if_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega
theorem fills4 {rest} (at' : to 4 = [.st 9 0 0, .add 0 1, .lea 9 9 8, .cmp 9 10, .jcc below 4] ++ rest) (d : Nat) (k : Nat) : ∀ {z y : Nat} {c : Cpu}, c.reg 0 = UInt64.ofNat z → c.reg 1 = UInt64.ofNat d → c.reg 9 = UInt64.ofNat y → c.reg 10 = UInt64.ofNat (y + 8 * (k + 1)) →
    can own y (8 * (k + 1)) → y + 8 * (k + 1) < 2 ^ 64 →
    (∀ c', Keeps [0, 9] c c' → But c.mem c'.mem y (8 * (k + 1)) → (∀ i < k + 1, ld8 c'.mem (y + 8 * i) = UInt64.ofNat (z + i * d)) → c'.reg 9 = UInt64.ofNat (y + 8 * (k + 1)) → Gets own Q rest c') → Gets own Q (to 4) c := by
  induction k with
  | zero =>
    intro z y c h0 h1 h9 h10 ry ly g
    rw [at']; refine .st (by rw [addr_at h9 (by decide) (by omega)]; exact ry) ?_
    refine .op rfl (.op rfl (.op rfl (.jcc rfl (fun h => absurd h ?_) fun _ => ?_)))
    · show ¬ holds 2 (c.reg 9 + off 8) (c.reg 10); rw [lea_at h9 (by decide), h10]; simp only [holds, if_true]; exact UInt64.lt_irrefl _
    · refine g _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (lea_at h9 (by decide))
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; simp [Cpu.set, Cpu.put, hi]
      · show write c.mem _ (word (c.reg 0)) i = _; rw [addr_at h9 (by decide) (by omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      · show ld8 (write c.mem _ (word (c.reg 0))) _ = _; obtain rfl : i = 0 := by omega
        rw [addr_at h9 (by decide) (by omega), h0, Nat.mul_zero, ld_same]; simp
  | succ k ih =>
    intro z y c h0 h1 h9 h10 ry ly g
    rw [at']; refine .st (by rw [addr_at h9 (by decide) (by omega)]; exact ⟨by omega, fun i hi => ry.2 i (by omega)⟩) ?_
    refine .op rfl (.op rfl (.op rfl (.jcc rfl (fun _ => ?_) fun h => absurd ?_ h)))
    · refine ih (z := z + d) (y := y + 8) (by show c.reg 0 + c.reg 1 = _; rw [h0, h1, UInt64.ofNat_add]) h1 (lea_at h9 (by decide)) (h10.trans (by congr 1; omega)) ⟨by omega, fun i hi => by rw [Nat.add_assoc]; exact ry.2 _ (by omega)⟩ (by omega) ?_
      intro c' kp m e e9; refine g c' (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (e9.trans (by congr 1; omega))
      · rw [kp i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi; simp [Cpu.set, Cpu.put, hi]
      · rw [m i (by omega)]; show write c.mem _ (word (c.reg 0)) i = _; rw [addr_at h9 (by decide) (by omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      · match i with
        | 0 => rw [ld_but m (by omega)]; show ld8 (write c.mem _ (word (c.reg 0))) _ = _; rw [addr_at h9 (by decide) (by omega), h0, Nat.mul_zero, ld_same]; simp
        | i + 1 => rw [show y + 8 * (i + 1) = y + 8 + 8 * i by omega, e i (by omega)]; congr 1; rw [Nat.succ_mul]; omega
    · show holds 2 (c.reg 9 + off 8) (c.reg 10); rw [lea_at h9 (by decide), h10]
      simp only [holds, if_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega
theorem fills5 {rest} (at' : to 5 = [.st 9 0 0, .lea 9 9 8, .cmp 9 10, .jcc below 5] ++ rest) (k : Nat) : ∀ {y : Nat} {c : Cpu}, c.reg 0 = 0 → c.reg 9 = UInt64.ofNat y → c.reg 10 = UInt64.ofNat (y + 8 * (k + 1)) →
    can own y (8 * (k + 1)) → y + 8 * (k + 1) < 2 ^ 64 →
    (∀ c', Keeps [9] c c' → But c.mem c'.mem y (8 * (k + 1)) → (∀ i < k + 1, ld8 c'.mem (y + 8 * i) = 0) → c'.reg 9 = UInt64.ofNat (y + 8 * (k + 1)) → Gets own Q rest c') → Gets own Q (to 5) c := by
  induction k with
  | zero =>
    intro y c h0 h9 h10 ry ly g
    rw [at']; refine .st (by rw [addr_at h9 (by decide) (by omega)]; exact ry) ?_
    refine .op rfl (.op rfl (.jcc rfl (fun h => absurd h ?_) fun _ => ?_))
    · show ¬ holds 2 (c.reg 9 + off 8) (c.reg 10); rw [lea_at h9 (by decide), h10]; simp only [holds, if_true]; exact UInt64.lt_irrefl _
    · refine g _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (lea_at h9 (by decide))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; simp [Cpu.set, Cpu.put, hi]
      · show write c.mem _ (word (c.reg 0)) i = _; rw [addr_at h9 (by decide) (by omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      · show ld8 (write c.mem _ (word (c.reg 0))) _ = _; obtain rfl : i = 0 := by omega
        rw [addr_at h9 (by decide) (by omega), h0, Nat.mul_zero, ld_same]
  | succ k ih =>
    intro y c h0 h9 h10 ry ly g
    rw [at']; refine .st (by rw [addr_at h9 (by decide) (by omega)]; exact ⟨by omega, fun i hi => ry.2 i (by omega)⟩) ?_
    refine .op rfl (.op rfl (.jcc rfl (fun _ => ?_) fun h => absurd ?_ h))
    · refine ih (y := y + 8) h0 (lea_at h9 (by decide)) (h10.trans (by congr 1; omega)) ⟨by omega, fun i hi => by rw [Nat.add_assoc]; exact ry.2 _ (by omega)⟩ (by omega) ?_
      intro c' kp m e e9; refine g c' (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (e9.trans (by congr 1; omega))
      · rw [kp i hi]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; simp [Cpu.set, Cpu.put, hi]
      · rw [m i (by omega)]; show write c.mem _ (word (c.reg 0)) i = _; rw [addr_at h9 (by decide) (by omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      · match i with
        | 0 => rw [ld_but m (by omega)]; show ld8 (write c.mem _ (word (c.reg 0))) _ = _; rw [addr_at h9 (by decide) (by omega), h0, Nat.mul_zero, ld_same]
        | i + 1 => rw [show y + 8 * (i + 1) = y + 8 + 8 * i by omega, e i (by omega)]
    · show holds 2 (c.reg 9 + off 8) (c.reg 10); rw [lea_at h9 (by decide), h10]
      simp only [holds, if_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; omega
/-! ## The code in pieces -/
theorem from2 : to 2 = [.ld 0 8 0, .st 9 0 0, .lea 8 8 8, .lea 9 9 8, .cmp 9 10, .jcc below 2] ++ ([.ld 8 14 0, .mov 0 8, .shl 0 63, .cmpi 0 0, .jcc equal 9, .num 0 HIGH, .and 0 8, .cmpi 0 0, .jcc unequal 9, .and 8 11, .lea 10 14 0x2000, .lab 3] ++ to 3) := by decide +kernel
theorem from3 : to 3 = [.ld 0 8 0, .st 9 0 0, .lea 8 8 8, .lea 9 9 8, .cmp 9 10, .jcc below 3] ++ ([.lea 0 14 0x1003, .st 14 0 0, .lea 0 14 0x2003, .st 14 0x1010 0, .lea 0 12 0x83, .num 1 0x200000, .lea 10 14 0x2800, .lab 4] ++ to 4) := by decide +kernel
theorem from4 : to 4 = [.st 9 0 0, .add 0 1, .lea 9 9 8, .cmp 9 10, .jcc below 4] ++ ([.num 0 0, .lea 10 14 0x3000, .lab 5] ++ to 5) := by decide +kernel
theorem from5 : to 5 = [.st 9 0 0, .lea 9 9 8, .cmp 9 10, .jcc below 5] ++ ([.lea 8 3 (minus GATE), .lea 10 14 (0x3000 + GATE), .lab 6] ++ to 6) := by decide +kernel
theorem from6 : to 6 = [.ld 0 8 0, .st 9 0 0, .lea 8 8 8, .lea 9 9 8, .cmp 9 10, .jcc below 6] ++ ([.st 14 (0x3000 + THEIRS) 7, .st 14 (0x3000 + OURS) 14, .st 14 (0x3000 + STACK) 4, .lea 8 3 PREP, .mov 9 12, .ld 10 3 LEN, .add 10 12, .lab 7] ++ to 7) := by decide +kernel
def last : List Ins := [.num 0 0xFFFFFFFFFFFFFF7F, .and 5 0, .num 0 0x40000, .or 5 0, .lea 14 14 0x3000, .num 15 START, .sub 12 15, .ld 7 6 352, .num 0 7, .num 1 0, .num 2 0, .lea 8 14 FIRST, .jr 8]
theorem from7 : to 7 = [.ld 0 8 0, .st 9 0 0, .lea 8 8 8, .lea 9 9 8, .cmp 9 10, .jcc below 7] ++ (last ++ .lab 9 :: to 9) := by decide +kernel
/-- where `prep` goes on when AllocatePages has answered, and where it stays after `STOP: start` -/
@[irreducible] def BACK : Nat := size (prep1 0)
@[irreducible] def HALT : Nat := BACK + size prep2 + size (prep3 0)
def second : List Ins := [.cmpi 0 0, .jcc unequal 9, .ld 12 4 64, .lea 12 12 0x1FFFFF, .shr 12 21, .shl 12 21, .num 14 0x20000000, .add 14 12, .num 11 ADDRESS, .mov 8 7, .and 8 11, .mov 9 14, .lea 10 14 0x1000, .lab 2] ++ to 2
theorem whole : prep = prep1 BACK ++ second := by decide +kernel
theorem small : BACK < 2147483648 ∧ HALT < 2147483648 := by decide +kernel
theorem from9 : to 9 = [.ld 1 13 64, .lea 2 3 SAY, .ld 0 1 8, .lea 15 3 HALT, .lea 14 3 (minus STUB), .jr 14] ++ [.lab 10, .jmp 10] := by decide +kernel
end Early
