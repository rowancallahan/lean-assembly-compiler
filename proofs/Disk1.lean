-- SPDX-License-Identifier: GPL-2.0-only
import Volume0
import Booted
import Found
/-! # The disk of the example
3000 blocks: the mark, the limits, a FAT32 volume from block 8 on with one file, `S`, the program of 36 bytes; and block 2568, the first of partition 2, which holds 512 times 0x37. All others hold zeros. -/
set_option autoImplicit false
namespace Disk1
open Sys (D0)
/-- the file `S` -/
def prog : List UInt8 := [0xBF, 8, 0x0A, 0, 0, 0xBE, 0, 0, 0, 0x82, 0xB8, 1, 0, 0, 0, 0xCD, 0x80, 0xBF, 0, 0, 0, 0, 0xB8, 1, 0, 0, 0, 0xCD, 0x80, 0xB8, 0, 0, 0, 0, 0xCD, 0x80]
def secret : List UInt8 := List.replicate 512 0x37
def disk (a q : Nat) : List UInt8 := if a = 0 then (if q < 2 then D0 0 q else if q < 8 then List.replicate 512 0 else if q = 2568 then secret else Volume0.sector prog (q - 8)) else List.replicate 512 0
theorem full (a q : Nat) : (disk a q).length = 512 := by
  unfold disk; split
  · split
    · rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> decide +kernel
    · split
      · exact List.length_replicate
      · split
        · exact List.length_replicate
        · exact Volume0.full0 _ _
  · exact List.length_replicate
theorem first2 (q : Nat) (h : q ≤ 1) : disk 0 q = D0 0 q := by unfold disk; rw [if_pos rfl, if_pos (by omega)]
/-- partition 1 -/
def part (q : Nat) : List UInt8 := disk 0 (8 + q)
theorem there : Sandbox.program 2560 part [83] = some prog := by decide +kernel
/-! ## The way to the file is short -/
def name11 : List UInt8 := Sandbox.entry [83]
theorem ask0 : Fat.m (Fat.ask part [name11] []) = 1 :: Fat.be4 0 := by decide +kernel
theorem ask1 : Fat.m (Fat.ask part [name11] [0]) = 1 :: Fat.be4 2 := by decide +kernel
theorem ask2 : Fat.m (Fat.ask part [name11] [0, 2]) = 1 :: Fat.be4 1 := by decide +kernel
theorem ask3 : (Fat.m (Fat.ask part [name11] [0, 2, 1])).head? = some 2 := by decide +kernel
/-- block `w` is wanted where the answer names `c`: it is `c`, or it lies 2^32 or more behind it, and holds zeros -/
theorem wanted {w c : Nat} (hc : c < 2 ^ 32) (e : Fat.be4 w = Fat.be4 c) : (w = c) ∨ (part w = List.replicate 512 0) := by
  by_cases h : w < 2 ^ 32
  · exact .inl (Fat.be4_inj (t := []) (u := []) h hc (by rw [e])).1
  · refine .inr ?_
    unfold part disk; rw [if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    unfold Volume0.sector; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    refine List.ext_getElem (by simp [Volume0.data]) fun i h1 h2 => ?_
    have z : ∀ (i : Nat), 36 ≤ i → prog.getD i 0 = 0 := fun i hi => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show prog.length ≤ i from hi)]; rfl
    simp only [Volume0.data, List.getElem_map, List.getElem_range, List.getElem_replicate]; exact z _ (by omega)
theorem ask_snoc (r : List Nat) (w : Nat) : Fat.ask part [name11] (r ++ [w]) = Fat.ask part [name11] r ++ (Fat.be4 w ++ part w) := by
  unfold Fat.ask; rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.append_assoc]
/-- **at most three sectors are read** -/
theorem short {read : List Nat} (h : Sys.Way part name11 read) : read.length ≤ 3 := by
  suffices g : (read = []) ∨ (read = [0]) ∨ (read = [0, 2]) ∨ (read = [0, 2, 1]) ∨ ((read.length ≤ 3) ∧ (Fat.m (Fat.ask part [name11] read)).head? = some 0) by
    rcases g with rfl | rfl | rfl | rfl | g <;> first | exact g.1 | decide
  have inj : ∀ {w c : Nat}, (1 : UInt8) :: Fat.be4 w = 1 :: Fat.be4 c → Fat.be4 w = Fat.be4 c := fun h => (List.cons.inj h).2
  induction h with
  | none => exact .inl rfl
  | @more r w _ e _ ih =>
    rcases ih with rfl | rfl | rfl | rfl | ⟨_, g⟩
    · have q := inj (e.symm.trans ask0)
      rcases wanted (by decide) q with rfl | z
      · exact .inr (.inl rfl)
      · refine .inr (.inr (.inr (.inr ⟨by simp, ?_⟩))); rw [ask_snoc, q, z]; decide +kernel
    · have q := inj (e.symm.trans ask1)
      rcases wanted (by decide) q with rfl | z
      · exact .inr (.inr (.inl rfl))
      · refine .inr (.inr (.inr (.inr ⟨by simp, ?_⟩))); rw [ask_snoc, q, z]; decide +kernel
    · have q := inj (e.symm.trans ask2)
      rcases wanted (by decide) q with rfl | z
      · exact .inr (.inr (.inr (.inl rfl)))
      · refine .inr (.inr (.inr (.inr ⟨by simp, ?_⟩))); rw [ask_snoc, q, z]; decide +kernel
    · have g := ask3; rw [e] at g; injection g with g; exact absurd g (by decide)
    · rw [e] at g; injection g with g; exact absurd g (by decide)
end Disk1
