-- SPDX-License-Identifier: GPL-2.0-only
import Claims86
import Given
/-! # A state of Kraken in which Enter is pressed, and one in which the rights are given
`kraken_typed_line`, `kraken_blind_line` and `kraken_typed` speak of a Kraken state at the head of the base's loop, whose memory is that of `sys` when Enter comes or in state 17. If their assumptions contradicted each other, they would say nothing. Here are two states that meet them all: the firmware is `small` (Loaded86.lean), the memory of `sys` is the one of Reached.lean and Given.lean, to which `sys` really comes, and the base's own numbers stand where it writes them. That Kraken comes to these states from the start is not said. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins START places)
/-! ## What the memory of `sys` has outside of its 288 MiB: nothing but the gates -/
def Inside (i : Nat) : Prop := (i < 0x12000000) ∨ (Sys.BOS + 0x8000 ≤ i ∧ i < Sys.BOS + 0xA000)
/-- this record writes only inside -/
def tidy (r : Sys.Rec) : Bool :=
  let k := r.1.toNat % 4294967296; let a := r.2.1.toNat % 4294967296; let b := r.2.2.1.toNat % 4294967296; let c := r.2.2.2.toNat % 4294967296
  if k = 1 then Nat.ble (b + c) 0x12000000 else if k = 2 then Nat.ble (a + 8) 0x12000000 else if k = 11 then Nat.ble (a + c) 0x12000000 else if k = 13 then Nat.ble 0x8000 b && Nat.ble (b + c) 0xA000 else true
theorem act_tidy {key : Nat} {D : Nat → Nat → List UInt8} {r : Sys.Rec} {s : Sys.Mem × List UInt8} (h : tidy r = true) (i : Nat) (o : ¬ Inside i) : (Sys.act key D r s).1 i = s.1 i := by
  unfold tidy at h; unfold Sys.act; dsimp only at h ⊢
  generalize r.1.toNat % 4294967296 = k at *; generalize r.2.1.toNat % 4294967296 = a at *; generalize r.2.2.1.toNat % 4294967296 = b at *; generalize r.2.2.2.toNat % 4294967296 = c at *
  have e1 : Sys.BLK = 0x1320000 := rfl; have e2 : Sys.CEL = 0x1200000 := rfl; have e3 : Sys.BOS = 536870912 := rfl
  unfold Inside at o
  by_cases k1 : k = 1
  · rw [if_pos k1] at h ⊢; have := Nat.le_of_ble_eq_true h; dsimp only; rw [Sys.patch_out i]; omega
  rw [if_neg k1] at h ⊢; by_cases k2 : k = 2
  · rw [if_pos k2] at h ⊢; have := Nat.le_of_ble_eq_true h; dsimp only; rw [Sys.patch_out i]; omega
  rw [if_neg k2] at h ⊢; by_cases k3 : k = 3
  · rw [if_pos k3]; split
    · rfl
    · have z : Sys.size' a ≤ 16384 := by unfold Sys.size'; split; omega; split <;> omega
      dsimp only; rw [Sys.patch_out i (by omega), Sys.patch_out i (by omega)]
  rw [if_neg k3]; by_cases k4 : k = 4
  · rw [if_pos k4]; dsimp only; rw [Sys.patch_out i]; omega
  rw [if_neg k4]; by_cases k5 : k = 5
  · rw [if_pos k5]; dsimp only; rw [Sys.patch_out i]; omega
  rw [if_neg k5]; by_cases k11 : k = 11
  · rw [if_pos k11] at h ⊢; have := Nat.le_of_ble_eq_true h; dsimp only; rw [Sys.patch_out i]; omega
  rw [if_neg k11] at h ⊢; by_cases k13 : k = 13
  · rw [if_pos k13] at h ⊢; rw [Bool.and_eq_true] at h; have := Nat.le_of_ble_eq_true h.1; have := Nat.le_of_ble_eq_true h.2; dsimp only; rw [Sys.patch_out i]; omega
  · rw [if_neg k13]
theorem acts_tidy {key : Nat} {D : Nat → Nat → List UInt8} (i : Nat) (o : ¬ Inside i) : ∀ (l : List Sys.Rec) (s : Sys.Mem × List UInt8), l.all tidy = true → (Sys.acts key D l s).1 i = s.1 i := by
  intro l; induction l with
  | nil => intro s _; rfl
  | cons r l ih => intro s h; rw [List.all_cons, Bool.and_eq_true] at h; exact (ih _ h.2).trans (act_tidy h.1 i o)
/-- the 28 rounds -/
theorem outside (i : Nat) (o : ¬ Inside i) : (Sys.M25 i = 0) ∧ (Sys.M28 i = 0) := by
  have s := fun {key : Nat} {l : List Sys.Rec} {s : Sys.Mem × List UInt8} (h : l.all tidy = true) => acts_tidy (key := key) (D := Sys.D0) i o l s h
  have h1 : Sys.M1 i = Sys.M0 i := s (l := Sys.r0) (by decide +kernel)
  have h2 : Sys.M2 i = Sys.M1 i := s (l := Sys.r1) (by decide +kernel)
  have h3 : Sys.M3 i = Sys.M2 i := s (l := Sys.r2) (by decide +kernel)
  have h4 : Sys.M4 i = Sys.M3 i := s (l := Sys.r3) (by decide +kernel)
  have h5 : Sys.M5 i = Sys.M4 i := s (l := Sys.r4) (by decide +kernel)
  have h6 : Sys.M6 i = Sys.M5 i := s (l := Sys.r5) (by decide +kernel)
  have h7 : Sys.M7 i = Sys.M6 i := s (l := Sys.r6) (by decide +kernel)
  have h8 : Sys.M8 i = Sys.M7 i := s (l := Sys.r7) (by decide +kernel)
  have h9 : Sys.M9 i = Sys.M8 i := s (l := Sys.r8) (by decide +kernel)
  have h10 : Sys.M10 i = Sys.M9 i := s (l := Sys.r9) (by decide +kernel)
  have h11 : Sys.M11 i = Sys.M10 i := s (l := Sys.r10) (by decide +kernel)
  have h12 : Sys.M12 i = Sys.M11 i := s (l := Sys.r11) (by decide +kernel)
  have h13 : Sys.M13 i = Sys.M12 i := s (l := Sys.r12) (by decide +kernel)
  have h14 : Sys.M14 i = Sys.M13 i := s (l := Sys.r13) (by decide +kernel)
  have h15 : Sys.M15 i = Sys.M14 i := s (l := Sys.r14) (by decide +kernel)
  have h16 : Sys.M16 i = Sys.M15 i := s (l := Sys.r15) (by decide +kernel)
  have h17 : Sys.M17 i = Sys.M16 i := s (l := Sys.r16) (by decide +kernel)
  have h18 : Sys.M18 i = Sys.M17 i := s (l := Sys.r17) (by decide +kernel)
  have h19 : Sys.M19 i = Sys.M18 i := s (l := Sys.r18) (by decide +kernel)
  have h20 : Sys.M20 i = Sys.M19 i := s (l := Sys.r19) (by decide +kernel)
  have h21 : Sys.M21 i = Sys.M20 i := s (l := Sys.r20) (by decide +kernel)
  have h22 : Sys.M22 i = Sys.M21 i := s (l := Sys.r21) (by decide +kernel)
  have h23 : Sys.M23 i = Sys.M22 i := s (l := Sys.r22) (by decide +kernel)
  have h24 : Sys.M24 i = Sys.M23 i := s (l := Sys.r23) (by decide +kernel)
  have h25 : Sys.M25 i = Sys.M24 i := s (l := Sys.r24) (by decide +kernel)
  have z : Sys.M25 i = 0 := by
    rw [h25, h24, h23, h22, h21, h20, h19, h18, h17, h16, h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]; unfold Sys.M0; refine Sys.patch_out i ?_; unfold Inside at o; omega
  have b : Sys.s25.1 i = Sys.M25 i := s (by decide +kernel)
  have l : Sys.wordsOut.length = 15 := by decide +kernel
  have e1 : Sys.CEL = 0x1200000 := rfl
  have w : Sys.after25 i = Sys.s25.1 i := by unfold Sys.after25; rw [Sys.patch_out i (by unfold Inside at o; omega), Sys.patch_out i (by unfold Inside at o; omega)]
  have h26 : Sys.M26 i = Sys.after25 i := s (by decide +kernel)
  have h27 : Sys.M27 i = Sys.M26 i := s (l := Sys.r26) (by decide +kernel)
  have h28 : Sys.M28 i = Sys.M27 i := s (l := Sys.r27) (by decide +kernel)
  exact ⟨z, by rw [h28, h27, h26, w, b, z]⟩
/-! ## The numbers of the base -/
/-- numbers of 8 bytes at their addresses -/
def numbers (m : Mem) : List (Nat × UInt64) → Mem
  | [] => m
  | x :: l => Base.write (numbers m l) x.1 (Base.word x.2)
/-- no two of these addresses are nearer than 8 -/
def apart : List Nat → Bool
  | [] => true
  | x :: l => (l.all fun y => Nat.ble (x + 8) y || Nat.ble (y + 8) x) && apart l
theorem numbers_at (m : Mem) : ∀ (l : List (Nat × UInt64)), apart (l.map (·.1)) = true → ∀ (a : Nat) (v : UInt64), (a, v) ∈ l → Asm.ld8 (numbers m l) a = v := by
  intro l; induction l with
  | nil => intro _ a v h; cases h
  | cons x l ih =>
    intro h a v k; rw [List.map_cons] at h; unfold apart at h; rw [Bool.and_eq_true] at h; unfold numbers
    rcases List.mem_cons.1 k with rfl | k
    · exact ld_same _ _ _
    · have := List.all_eq_true.1 h.1 _ (List.mem_map_of_mem k); simp only [Bool.or_eq_true] at this
      rw [ld_other' _ _ _ _ (by rcases this with q | q; exact .inr (Nat.le_of_ble_eq_true q); exact .inl (Nat.le_of_ble_eq_true q))]; exact ih h.2 a v k
theorem numbers_off (m : Mem) (i : Nat) : ∀ (l : List (Nat × UInt64)), (∀ x ∈ l, i < x.1 ∨ x.1 + 8 ≤ i) → numbers m l i = m i := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons x l ih => intro h; unfold numbers Base.write; rw [if_neg (by rw [Base.word_len]; have := h x (by simp); omega)]; exact ih fun y hy => h y (by simp [hy])
section
variable (comp : Nat → CompiledA) (M : Sys.Mem) (x : List UInt8)
local instance : Boots := small
noncomputable local instance : Progs := six
@[reducible] def firm : Firm := Boots.firm (B := small)
/-- the records that `sys` gives in this round: `M` is its memory, `x` what it gets -/
def out (x : List UInt8) : List UInt8 := Sys.m x
/-- where the base has its numbers (`Home`, `At`), and what stands there -/
noncomputable def base0 : List (Nat × UInt64) := [(Code.V, UInt64.ofNat Code.REC), (Code.V + 216, UInt64.ofNat (Code.REC + (out x).length)), (Code.V + 16, firm.add), (Code.V + 32, firm.gate), (Code.V + 48, firm.copy), (Code.V + 4248, firm.handle), (Code.V + 112, firm.boss), (Code.V + 72, firm.keys), (Code.V + 56, firm.stroke),
  (Code.V + 4192, firm.wait), (Code.V + 4344, firm.stall), (Code.V + 88, firm.text), (Code.V + 80, firm.say), (Code.V + 120, firm.colour), (Code.V + 136, UInt64.ofNat 2),
  (Code.DEV + 64 * 0, firm.this 0), (Code.DEV + 64 * 0 + 8, firm.id 0), (Code.DEV + 64 * 0 + 16, firm.read 0), (Code.DEV + 64 * 0 + 24, firm.write 0), (Code.DEV + 64 * 0 + 40, firm.about 0),
  (Code.DEV + 64 * 1, firm.this 1), (Code.DEV + 64 * 1 + 8, firm.id 1), (Code.DEV + 64 * 1 + 16, firm.read 1), (Code.DEV + 64 * 1 + 24, firm.write 1), (Code.DEV + 64 * 1 + 40, firm.about 1),
  (Code.TABLE + 8 * 0, UInt64.ofNat (spot 0)), (Code.TABLE + 8 * 1, UInt64.ofNat (spot 1)), (Code.TABLE + 8 * 2, UInt64.ofNat (spot 2)), (Code.TABLE + 8 * 3, UInt64.ofNat (spot 3)), (Code.TABLE + 8 * 4, UInt64.ofNat (spot 4)), (Code.TABLE + 8 * 5, UInt64.ofNat (spot 5))]
/-- the window of the base: its numbers, the records, and the memory of `sys` -/
noncomputable def window : Mem := fun a => if Code.W ≤ a then M (a - Code.W) else numbers (Base.write (fun _ => 0) Code.REC (out x)) (base0 x) a
/-- the real memory: the same, and in BOSS the gates -/
noncomputable def real0 : Mem := fun y => if 0x10000000 + 0x8000 ≤ y ∧ y < 0x10000000 + 0xA000 then M (Sys.BOS + (y - 0x10000000)) else window M x y
/-- **the state**: at the head of the loop, with this memory, and registers as in `startOf` -/
noncomputable def pressedOf (s0 : X86KState) : X86KState := { startOf comp s0 with
  core := { (startOf comp s0).core with pc := Int64.ofNat (lab Code.loop), data := { (startOf comp s0).core.data with dmem := piece (real0 M x) Code.TABLE 0xC000 ∪ piece (real0 M x) Code.REC 0x1F800000 ∪ piece (real0 M x) 0x10000000 0x200000 } } }
open Classical in
theorem pressed_mem (s0 : X86KState) (y : Nat) (hy : y < 2 ^ 64) : (pressedOf comp M x s0).core.data.dmem[BitVec.ofNat 64 y]? = if Own (F := firm) y then some (real0 M x y) else none := by
  show (piece _ _ _ ∪ piece _ _ _ ∪ piece _ _ _)[BitVec.ofNat 64 y]? = _
  rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union, piece_get _ _ _ _ (by decide) hy, piece_get _ _ _ _ (by decide) hy, piece_get _ _ _ _ (by decide) hy]
  have bo : (Boots.firm (B := small)).boss.toNat = 0x10000000 := by decide +kernel
  have ow : Own (F := Boots.firm (B := small)) y ↔ (0x10000000 ≤ y ∧ y < 0x10000000 + 0x200000) ∨ (Code.REC ≤ y ∧ y < Code.REC + 0x1F800000) ∨ (Code.TABLE ≤ y ∧ y < Code.TABLE + 0xC000) := by
    unfold Own; rw [bo]; unfold canRead; ns; omega
  by_cases q3 : 0x10000000 ≤ y ∧ y < 0x10000000 + 0x200000
  · rw [if_pos q3, if_pos (ow.2 (.inl q3))]; rfl
  · rw [if_neg q3]; by_cases q2 : Code.REC ≤ y ∧ y < Code.REC + 0x1F800000
    · rw [if_pos q2, if_pos (ow.2 (.inr (.inl q2)))]; rfl
    · rw [if_neg q2]; by_cases q1 : Code.TABLE ≤ y ∧ y < Code.TABLE + 0xC000
      · rw [if_pos q1, if_pos (ow.2 (.inr (.inr q1)))]; rfl
      · rw [if_neg q1, if_neg fun o => (ow.1 o).elim q3 fun o => o.elim q2 q1]; rfl
/-- in the window the base finds what stands there -/
theorem pressed_window (s0 : X86KState) (a : Nat) (h : (Code.TABLE ≤ a ∧ a < Code.TABLE + 0xC000) ∨ (Code.REC ≤ a ∧ a < Code.REC + 0x1F800000)) : memOf (F := firm) (pressedOf comp M x s0) a = window M x a := by
  have m : Mine a := by unfold Mine; ns at h ⊢; omega
  have l : a < 2 ^ 64 := by ns at h; omega
  have o : Own (F := firm) a := by unfold Own canRead; ns at h ⊢; omega
  unfold memOf; rw [if_pos m, pressed_mem comp M x s0 a l, if_pos o]; unfold real0; rw [if_neg (by ns at h; omega)]; rfl
/-- and `sys` finds its own memory, the gates in BOSS included -/
theorem pressed_view (out0 : ∀ (i : Nat), ¬ Inside i → M i = 0) (s0 : X86KState) : view (memOf (F := firm) (pressedOf comp M x s0)) = M := by
  have bo : (Boots.firm (B := small)).boss.toNat = 0x10000000 := by decide +kernel
  have eb : Sys.BOS = 536870912 := rfl
  funext i; unfold view; by_cases h : i < 0x12000000
  · rw [pressed_window comp M x s0 _ (.inr (by rw [num_W]; ns; omega))]; unfold window; rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · have m : ¬ Mine (Code.W + i) := by unfold Mine; rw [num_W]; ns; omega
    unfold memOf; rw [if_neg m]; split
    · rename_i g; rw [bo, pressed_mem comp M x s0 _ (by rw [num_W, eb] at g ⊢; omega), if_pos (by unfold Own; rw [bo]; rw [num_W, eb] at g ⊢; omega)]
      unfold real0; rw [if_pos (by rw [num_W, eb] at g ⊢; omega)]; rw [Option.getD_some]; exact congrArg M (by rw [num_W, eb] at g ⊢; omega)
    · rename_i g; exact (out0 i (by unfold Inside; rw [num_W, eb] at g; rw [eb]; omega)).symm
theorem keys0 : (base0 x).map (·.1) = (base0 []).map (·.1) := by simp only [base0, List.map_cons, List.map_nil]
theorem apart0 : apart ((base0 x).map (·.1)) = true := by rw [keys0]; decide +kernel
theorem all_places : ∀ z ∈ (base0 x), ((Code.TABLE ≤ z.1 ∧ z.1 + 8 ≤ Code.TABLE + 0xC000) ∨ (Code.V ≤ z.1 ∧ z.1 + 8 ≤ Code.W)) := by
  intro z h; have : (((base0 x).map (·.1)).all fun a => (Nat.ble Code.TABLE a && Nat.ble (a + 8) (Code.TABLE + 0xC000)) || (Nat.ble Code.V a && Nat.ble (a + 8) Code.W)) = true := by rw [keys0]; decide +kernel
  have := List.all_eq_true.1 this z.1 (List.mem_map_of_mem h); simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  exact this.imp (fun q => ⟨Nat.le_of_ble_eq_true q.1, Nat.le_of_ble_eq_true q.2⟩) fun q => ⟨Nat.le_of_ble_eq_true q.1, Nat.le_of_ble_eq_true q.2⟩
theorem pressed_number (s0 : X86KState) {a : Nat} {v : UInt64} (h : (a, v) ∈ (base0 x)) : Asm.ld8 (memOf (F := firm) (pressedOf comp M x s0)) a = v := by
  have p := all_places x _ h; dsimp only at p; rw [num_V, num_W] at p; ns at p
  refine (ld_congr (m := numbers (Base.write (fun _ => 0) Code.REC (out x)) (base0 x)) fun i h1 h2 => ?_).trans (numbers_at _ (base0 x) (apart0 x) a v h)
  rw [pressed_window comp M x s0 i (by ns; omega)]; unfold window; rw [if_neg (by rw [num_W]; omega)]
theorem out_len : (out x).length ≤ 540000 := Sys.m_short _
theorem pressed_records (s0 : X86KState) : Base.slice (memOf (F := firm) (pressedOf comp M x s0)) Code.REC (out x).length = (out x) := by
  have l := out_len x
  refine (Base.slice_congr (w := Base.write (fun _ => 0) Code.REC (out x)) fun i h1 h2 => ?_).trans (Base.slice_write _ _ _)
  rw [pressed_window comp M x s0 i (.inr (by omega))]; unfold window; rw [if_neg (by rw [num_W]; ns at h1 h2; omega)]
  exact numbers_off _ i (base0 x) fun z hz => by have := all_places x z hz; rw [num_V, num_W] at this; ns at this h1 h2; omega
variable {comp} {M} {x} {src : Nat → List UInt8} {d : Disks}
/-- for every state of `sys` to which rounds lead: a state of Kraken at the head of the loop that has it. As in `loaded_met`, only nano's compiler is left open -/
theorem pressed_met (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) (out0 : ∀ (i : Nat), ¬ Inside i → M i = 0) (R : Sys.Rounds ⟨Sys.M0, d, Sys.x0⟩ ⟨M, d, x⟩) (f8 : Sys.phase ⟨M, d, x⟩ ≠ 8) (f9 : Sys.n8 M (Sys.CEL + 72) = 0) :
    (Programs six src comp (codeOf comp)) ∧ (Away (codeOf comp)) ∧ (Boxed (Boots.firm (B := small))) ∧
      (Head ⟨Sys.M0, d, Sys.x0⟩ d (cpuOf (F := firm) (pressedOf comp M x s0)) ⟨M, d, x⟩ [] (out x) Code.REC) ∧ (Is (F := firm) (pressedOf comp M x s0) (behind Code.loop) (cpuOf (F := firm) (pressedOf comp M x s0))) ∧ ((pressedOf comp M x s0).code = codeOf comp) := by
  have A := loaded_met comp s0 made sem fit
  have room : Room (F := firm) (pressedOf comp M x s0) := by
    have cd : (pressedOf comp M x s0).code = (startOf comp s0).code := rfl
    refine ⟨fun x hx i hi => ?_, fun a ha => ?_⟩
    · rw [cd]; exact A.room.base x hx i hi
    · rw [pressed_mem comp M x s0 a ha]; by_cases o : Own (F := firm) a
      · rw [if_pos o]; exact ⟨fun _ => o, fun _ => rfl⟩
      · rw [if_neg o]; exact ⟨fun h => (by cases h), fun h => absurd h o⟩
  refine ⟨A.programs, A.away, A.box, ?_, ?_, rfl⟩
  · have n := fun {a : Nat} {v : UInt64} (h : (a, v) ∈ base0 x) => pressed_number comp M x s0 h
    refine ⟨R, (List.nil_append _).symm, rfl, ?_, ⟨n (by simp [base0]), n (by simp [base0]), Nat.le_refl _, by have := out_len x; omega, pressed_records comp M x s0, fun k hk => ?_⟩, ⟨n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (v := UInt64.ofNat 2) (by simp [base0]), by decide, fun i hi => ?_⟩, rfl, fun e => absurd e f8, fun _ => by show (Sys.n8 M (Sys.CEL + 72) < _) ∧ _; rw [f9]; exact ⟨by decide +kernel, by unfold Firm.whole; decide +kernel⟩⟩
    · rw [show view (cpuOf (F := firm) (pressedOf comp M x s0)).mem = M from pressed_view comp M x out0 s0]; exact .nil _
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact n (v := UInt64.ofNat (spot 0)) (by simp [base0])
      · exact n (v := UInt64.ofNat (spot 1)) (by simp [base0])
      · exact n (v := UInt64.ofNat (spot 2)) (by simp [base0])
      · exact n (v := UInt64.ofNat (spot 3)) (by simp [base0])
      · exact n (v := UInt64.ofNat (spot 4)) (by simp [base0])
      · exact n (v := UInt64.ofNat (spot 5)) (by simp [base0])
    · have hi : i < 2 := hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> exact ⟨n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0]), n (by simp [base0])⟩
  · exact land (F := firm) room (by decide +kernel) (by unfold place; rfl)
section
variable (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) (same : ∀ (q : Nat), q ≤ 1 → d 0 q = Sys.D0 0 q) (full : ∀ (q : Nat), (d 0 q).length = 512)
include s0 made sem fit same full
/-- **the assumptions of `kraken_typed_line` and `kraken_blind_line` hold together**: a machine, Kraken's state and the disks `d` in it, where Enter is pressed and the line `r:2 w:2 S a x` starts the program `S`. The disks may be any that have the mark, the partitions and the limits of Booted.lean in blocks 0 and 1 -/
theorem enter_met : (Programs six src comp (codeOf comp)) ∧ (Away (codeOf comp)) ∧ (Boxed (Boots.firm (B := small))) ∧ (Sys.Entered ⟨Sys.M0, d, Sys.x0⟩ ⟨Sys.M25, d, Sys.x25⟩ ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩ [83] [[97], [120]]) ∧
    (Head ⟨Sys.M0, d, Sys.x0⟩ d (cpuOf (F := firm) (pressedOf comp Sys.M25 Sys.x25 s0)) ⟨Sys.M25, d, Sys.x25⟩ [] (out Sys.x25) Code.REC) ∧ (Is (F := firm) (pressedOf comp Sys.M25 Sys.x25 s0) (behind Code.loop) (cpuOf (F := firm) (pressedOf comp Sys.M25 Sys.x25 s0))) ∧ ((pressedOf comp Sys.M25 Sys.x25 s0).code = codeOf comp) := by
  obtain ⟨a, b, c, e⟩ := pressed_met s0 made sem fit (fun i o => (outside i o).1) (Sys.reached same) (show Sys.n8 Sys.M25 (Sys.CEL + 32) ≠ 8 by decide +kernel) (by decide +kernel); exact ⟨a, b, c, Sys.entered_met same full, e⟩
/-- **those of `kraken_typed` too**: three rounds later the rights are given that the line means, and `sys` is in state 17 -/
theorem typed_met : (Programs six src comp (codeOf comp)) ∧ (Away (codeOf comp)) ∧ (Boxed (Boots.firm (B := small))) ∧ (Sys.Start ⟨Sys.M0, d, Sys.x0⟩) ∧ (Sys.phase ⟨Sys.M28, d, Sys.x28⟩ = 17) ∧ (Sys.typed Sys.x28 = ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩) ∧
    (Turn (F := firm) ⟨Sys.M0, d, Sys.x0⟩ ⟨Sys.M28, d, Sys.x28⟩ d (cpuOf (F := firm) (pressedOf comp Sys.M28 Sys.x28 s0))) ∧ (Is (F := firm) (pressedOf comp Sys.M28 Sys.x28 s0) (behind Code.loop) (cpuOf (F := firm) (pressedOf comp Sys.M28 Sys.x28 s0))) ∧ ((pressedOf comp Sys.M28 Sys.x28 s0).code = codeOf comp) := by
  obtain ⟨b0, R, f, k⟩ := Sys.given_met same full
  obtain ⟨a, b, c, H, I, e⟩ := pressed_met s0 made sem fit (fun i o => (outside i o).2) R (by rw [f]; decide) (by decide +kernel); exact ⟨a, b, c, b0, f, k, H, I, e⟩
/-- so all three promises can be broken by a machine in a state that is there: in step `j`, whichever it is, block 0 is spoilt; or it looks at block 2999, which is neither on partition 1 nor allowed -/
theorem small_line_bad (j : Nat) : (¬ ClaimTypedLine (P := six) (B := small) (codeOf comp) (still.writes j 0 0)) ∧ (¬ ClaimBlindLine (P := six) (B := small) (codeOf comp) (peeks j 0 2999 (d 0 2999))) ∧ (¬ ClaimTyped (P := six) (B := small) (codeOf comp) (still.writes j 0 0)) := by
  obtain ⟨_, _, _, T, H, I, hc⟩ := enter_met s0 made sem fit same full
  obtain ⟨_, _, _, b, f, k, H', I', hc'⟩ := typed_met s0 made sem fit same full
  refine ⟨typed_line_bad (r := ⟨pressedOf comp Sys.M25 Sys.x25 s0, d⟩) T (.inl rfl) (.inl rfl) H I hc j 0 0 (by decide), ?_, typed_bad (r := ⟨pressedOf comp Sys.M28 Sys.x28 s0, d⟩) b H' f I' hc' j 0 0 (by rw [k]; decide)⟩
  have no : ¬ Sandbox.may (Sys.shared ⟨Sys.M25, d, Sys.x25⟩ ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩).read 2999 := fun h => by
    have b : Sys.begin1 (d 0 0) = 8 := by rw [same 0 (by decide)]; decide +kernel
    have h := Sys.file_may.1 h; unfold Sys.In1 at h; rw [Sys.at_blocks same, show Sys.n8 (Sys.State.mem ⟨Sys.M25, d, Sys.x25⟩) (Sys.CEL + 72) = 0 from Sys.at_disk] at h
    rcases h with h | h | h
    · omega
    · have h : Sys.begin1 (d 0 0) ≤ 2999 ∧ 2999 < Sys.begin1 (d 0 0) + 2560 := h; rw [b] at h; omega
    · exact absurd h (by decide)
  have g := blind_line_bad (r := ⟨pressedOf comp Sys.M25 Sys.x25 s0, d⟩) T (.inl rfl) (.inl rfl) H I hc j 2999 no
  rw [show Sys.n8 (Sys.State.mem ⟨Sys.M25, d, Sys.x25⟩) (Sys.CEL + 72) = 0 from Sys.at_disk] at g; exact g
end
end
end Sand.Bytes
