-- SPDX-License-Identifier: GPL-2.0-only
import Busy
import Mover
import Good86
/-! # The machine of the example
Its firmware gives what it is asked for: memory, one disk of 3000 blocks, each block, each key that a script says. Its processor runs the bytes of a program (Mover.lean). -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Sys (PRC TAB MEM CEL n8)
/-- the firmware's tables: as in Loaded86.lean, but with one disk: not removable, there, whole, to be written, 512 bytes a block, the last block 2999 -/
def cells1 : List (UInt64 × UInt64) := [
  (0x10000 + 40, 0x41000), (0x10000 + 96, 0x32000), (0x10000 + 152, 0x33000), (0x10000 + 184, 0x42000), (0x10000 + 248, 0x43000), (0x10000 + 256, 0x34000), (0x10000 + 312, 0x35000), (0x10000 + 360, 0x44000),
  (0x20000 + 48, 0x21000), (0x20000 + 64, 0x22000), (0x21000 + 8, 0x37000), (0x21000 + 16, 0x21100), (0x22000 + 8, 0x38000), (0x22000 + 40, 0x45000), (0x22000 + 48, 0x46000), (0x23000, 0x23100),
  (0x27000 + 8, 0x28000), (0x27000 + 24, 0x39000), (0x27000 + 32, 0x3A000), (0x28000, 1099511627776), (0x28000 + 8, 2199023255552), (0x28000 + 24, 2999)]
/-- our memory lies 0x72000000 higher for the firmware than for us: that of `sys` at 4 GiB -/
@[reducible] def able : Boots where
  add := 0x72000000
  gate := 0x30000
  boot := 0x10000
  system := 0x20000
  copy := 0x31000
  list := 0x23000
  room := 0x10000000
  byte := fun p => (((cells1.lookup (p &&& 0xFFFFFFFFFFFFFFF8)).getD 0) >>> ((p &&& 7) <<< 3)).toUInt8
  devs := 1
  block := fun _ => 0x27000
  end' := by decide +kernel
  below := by decide
  ring := Level.Goes3
attribute [local instance] able six
theorem able_boss : able.boss = 0x10000000 := by decide +kernel
theorem able_whole : (Boots.firm (B := able)).whole 0 := by show _ = _; decide +kernel
theorem able_fair : Fair able := by
  refine ⟨fun _ => (show able.copy ≠ able.w8 (0x27000 + 24) by decide +kernel), fun _ => (show able.copy ≠ able.w8 (0x27000 + 32) by decide +kernel), by decide +kernel, by decide +kernel, fun a b ha hb e => ?_⟩
  rw [able_boss] at e; have e := congrArg UInt64.toNat e; rw [show LIMIT = 2684354560 from rfl] at ha
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at e
  simp only [show (able.add).toNat = 1912602624 from rfl, UInt64.reduceToNat] at e; omega
theorem able_apart : Apart able := by
  have k : ∀ (i : Nat), i < 13 → ∀ (j : Nat), j < 13 → kinds (B := able) i = kinds (B := able) j → i = j := by decide +kernel
  have r : ∀ (j : Nat), j < 13 → able.w8 (0x27000 + 24) ≠ kinds (B := able) j := by decide +kernel
  have w : ∀ (j : Nat), j < 13 → able.w8 (0x27000 + 32) ≠ kinds (B := able) j := by decide +kernel
  have f : ∀ (n : Nat), n < 256 → (∀ (j : Nat), j < 13 → kinds (B := able) j ≠ able.boss + UInt64.ofNat (4 * n) + 0x5800) ∧ (able.w8 (0x27000 + 24) ≠ able.boss + UInt64.ofNat (4 * n) + 0x5800) := by decide +kernel
  exact ⟨fun i j hi hj => k i hi j hj, fun _ j hj => r j hj, fun _ j hj => w j hj, fun _ _ => (show able.w8 (0x27000 + 24) ≠ able.w8 (0x27000 + 32) by decide +kernel), fun n hn => ⟨(f n hn).1, fun _ => (f n hn).2⟩, fun i j hi hj _ => by have hi : i < 1 := hi; have hj : j < 1 := hj; omega, fun i j hi hj _ => by have hi : i < 1 := hi; have hj : j < 1 := hj; omega, by decide⟩
theorem able_write : ∀ (n : Nat), n < 256 → able.w8 (0x27000 + 32) ≠ able.boss + UInt64.ofNat (4 * n) + 0x5800 := by decide +kernel
/-! ## Where it begins -/
variable (comp : Nat → CompiledA)
/-- as in Loaded86.lean, but for the one number that is another one -/
def ableOf (s0 : X86KState) : X86KState := { startOf comp s0 with core := { (startOf comp s0).core with data := { (startOf comp s0).core.data with regs := (startOf comp s0).core.data.regs.set64 .r12 able.add.toBitVec } } }
theorem able_mem (s0 : X86KState) : memOf (F := Boots.firm (B := able)) (ableOf comp s0) = memOf (F := Boots.firm (B := small)) (startOf comp s0) := by
  have bo : (Boots.firm (B := able)).boss = (Boots.firm (B := small)).boss := by show able.boss = small.boss; rw [able_boss]; decide +kernel
  funext a; unfold memOf ableOf Mine; rw [bo]
/-- all that `Believed` asks of the start -/
theorem able_loaded {src : Nat → List UInt8} (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) :
    Loaded (P := named src comp) (B := able) src comp (ableOf comp s0) := by
  obtain ⟨⟨rb, ro⟩, a1, ⟨p1, p2, _, p4, p5, p6⟩, ⟨w1, w2, w3, w4, w5⟩, _, b2, b3, b4, b5, b6, b7, _⟩ := loaded_met comp s0 made sem fit
  have bo : small.boss = 0x10000000 := by decide +kernel
  rw [bo] at w2 w3 w4 w5
  have g : ∀ (k : Nat), k < 16 → rg (ableOf comp s0).core.data k = if k = 12 then able.add else rg (startOf comp s0).core.data k := fun k hk => by
    show UInt64.ofBitVec (((startOf comp s0).core.data.regs.set64 .r12 able.add.toBitVec).get64 (x86Reg k)) = _
    rw [get64_set64]
    have n : ∀ (k : Nat), k < 16 → ((Reg64.r12 = x86Reg k) ↔ k = 12) := by decide
    by_cases z : k = 12
    · rw [if_pos ((n k hk).2 z), if_pos z]
    · rw [if_neg fun e => z ((n k hk).1 e), if_neg z]; rfl
  refine Loaded.mk (P := named src comp) (B := able) ⟨rb, fun a ha => (ro a ha).trans ?_⟩ a1 (Programs.mk (P := named src comp) p1 p2 (fun _ _ _ _ e => e) p4 p5 p6) ⟨w1, ?_, ?_, ?_, ?_⟩ (g 12 (by decide)) ((g 6 (by decide)).trans b2) ((g 14 (by decide)).trans b3) ((g 13 (by decide)).trans b4) ((g 7 (by decide)).trans b5) ?_ (fun k hk => ?_)
    (Level.boxed_ride Level.mover_own Level.mover_wide (F := Boots.firm (B := able)) fun _ _ _ _ h => h.1)
  · have e : (Boots.firm (B := able)).boss = (Boots.firm (B := small)).boss := able_boss.trans bo.symm
    unfold Own; rw [e]
  · rw [able_boss]; exact w2
  · rw [able_boss]; exact w3
  · rw [able_boss]; exact w4
  · rw [able_boss]; exact w5
  · rw [able_mem]; exact b6
  · rw [able_mem]; exact b7 k hk
end Sand.Bytes
