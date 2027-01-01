-- SPDX-License-Identifier: GPL-2.0-only
import Runs1
import Booted
/-! # The first round of the example
What the base has written down by then is, number for number, what the rounds of `Booted.lean` begin with (`M0`): one disk of 3000 blocks, BOSS at 256 MiB, the memory of `sys` at 4 GiB. Two places are left out: how fast the clock goes, and the end piece for programs of nano. Nothing is said of the memory from 32 MiB on. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Sys (n8 M0 inf0)
attribute [local instance] able good1
theorem n8_byte {m : Sys.Mem} {a v : Nat} (h : n8 m a = v) (k : Nat) (hk : k < 8) : m (a + k) = UInt8.ofNat (v / 256 ^ k) := by
  have l : ∀ (i : Nat), (m i).toNat < 256 := fun i => UInt8.toNat_lt _
  have b0 := l a; have b1 := l (a + 1); have b2 := l (a + 2); have b3 := l (a + 3); have b4 := l (a + 4); have b5 := l (a + 5); have b6 := l (a + 6); have b7 := l (a + 7)
  unfold n8 at h; refine UInt8.toNat_inj.1 ?_; rw [UInt8.toNat_ofNat', ← h]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.add_zero, Nat.reducePow] <;> omega
/-- the ten numbers -/
def told1 : List Nat := [1, 0, 0x10000000, 0x100000000, 1099511627776, 2199023255552, 2999, 0, 0, 0]
theorem told_inf : ∀ q < 10, q ≠ 1 → ∀ k < 8, UInt8.ofNat (told1.getD q 0 / 256 ^ k) = inf0.getD (8 * q + k) 0 := by decide +kernel
/-- where the memory at the first round is known -/
def Known1 (i : Nat) : Prop := (i < 0x2000000) ∧ (i < 0x1300008 ∨ 0x1300010 ≤ i) ∧ (i < 0x1370000 ∨ 0x1370040 ≤ i)
theorem able_start [P : Progs] {m0 : Mem} {c : Cpu} (r : Ready (A := good1) m0 c) : (∀ (i : Nat), Known1 i → view c.mem i = M0 i) ∧ (n8 (view c.mem) 0x1300010 = 0x10000000) ∧ (n8 (view c.mem) 0x1300018 = 0x100000000) := by
  have bo : n8 (view c.mem) 0x1300010 = 0x10000000 := by rw [n8_view, r.boss]; exact congrArg UInt64.toNat able_boss
  have re : n8 (view c.mem) 0x1300018 = 0x100000000 := by rw [n8_view, r.real]; rfl
  refine ⟨fun i hi => ?_, bo, re⟩
  have W0 : ∀ (x : Nat), Code.W + 0x1300020 + 48 * 0 + x = Code.W + (0x1300020 + x) := fun x => by omega
  obtain ⟨t0, t8, t16, t24, t32⟩ := r.told 0 (show 0 < 1 by decide)
  have t24 := t24.resolve_right fun ⟨_, sy, z⟩ => sy.2 (by decide) z
  have t32 := t32 (by decide +kernel)
  have get : ∀ (q : Nat), q < 10 → q ≠ 1 → n8 (view c.mem) (0x1300000 + 8 * q) = told1.getD q 0 := fun q hq n1 => by
    rcases (by omega : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [n8_view]; exact congrArg UInt64.toNat r.many
    · exact bo
    · exact re
    · rw [n8_view]; exact (congrArg UInt64.toNat t0).trans (by decide +kernel)
    · rw [n8_view]; exact (congrArg UInt64.toNat t8).trans (by decide +kernel)
    · rw [n8_view]; exact (congrArg UInt64.toNat t16).trans (by decide +kernel)
    · rw [n8_view]; exact congrArg UInt64.toNat t24
    · rw [n8_view]; exact congrArg UInt64.toNat t32.1
    · rw [n8_view]; exact congrArg UInt64.toNat t32.2
  obtain ⟨h1, h2, h3⟩ := hi
  by_cases x : 0x1300000 ≤ i ∧ i < 0x1300050
  · have e : i = 0x1300000 + 8 * ((i - 0x1300000) / 8) + (i - 0x1300000) % 8 := by omega
    have k := told_inf ((i - 0x1300000) / 8) (by omega) (by omega) ((i - 0x1300000) % 8) (by omega)
    have g := n8_byte (get ((i - 0x1300000) / 8) (by omega) (by omega)) ((i - 0x1300000) % 8) (by omega)
    rw [← e] at g; rw [g, k]; unfold M0 Sys.patch; rw [show (Nat.ble 0x1300000 i && Nat.blt i (0x1300000 + 80)) = true from by rw [Sys.ble_t (by omega), show Nat.blt i (0x1300000 + 80) = true from Sys.ble_t (by omega)]; rfl, cond_true]; exact congrArg (fun n => inf0.getD n 0) (by omega)
  · have z : view c.mem i = 0 := r.zero i h1 (by show ¬ Said 1 i; unfold Said; omega)
    rw [z]; unfold M0 Sys.patch; 
    rcases (by omega : i < 0x1300000 ∨ 0x1300050 ≤ i) with h | h
    · rw [Sys.ble_f h, Bool.false_and, cond_false]
    · rw [show Nat.blt i (0x1300000 + 80) = false from Sys.ble_f (by omega), Bool.and_false, cond_false]
end Sand.Bytes
