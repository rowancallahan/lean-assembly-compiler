-- SPDX-License-Identifier: GPL-2.0-only
import Level
/-! Values for the registers of `once` in way.S, right and wrong ones, and what the rules of Level.lean say of them: for trip.py. A line: which instruction, value, answer. TEST. -/
open Level
def tables : List (Nat × Nat) := [(0x1808, 0x00AF9B000000FFFF), (0x1828, 0x890000000067 + 0x2000 * 2 ^ 16)]
/-- as the firmware leaves it, with our segments, at real addresses that lead to themselves (one page of 1 GiB) -/
def s : State Unit := ⟨⟨0, 8, 2, 0, 0⟩, (), ⟨0x80010033, 0x4000, 0x668, 0xD01, 0, 0x1800, 55, 0, 0, 0, 0, 0, 0x400, 40⟩,
  fun q => ((((0x4000, 0x5003) :: (0x5000, 0x83) :: tables).find? fun (a, _) => a ≤ q ∧ q < a + 8).map fun (a, w) => UInt8.ofNat (w / 256 ^ (q - a))).getD 0, ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩⟩
def say (n : String) (x : Nat) (a : Answer Unit) : IO Unit := IO.println s!"{n} {x} {match a with | .goes _ => "goes" | .fault n c => s!"{n},{c}" | .unsaid => "unsaid"}"
def main : IO Unit := do
  for x in [0x80010035, 0x80010033, 0xE0010035, 0x80010034, 0x00010035, 0x00010034, 0xA0010035, 0x180010035] do say "cr0" x (setCr0 x s)
  for x in [0x24, 0x20, 0x6A8, 0x04, 0x1024, 0x100000024] do say "cr4" x (setCr4 x s)
  for x in [0x340624, 0x340E24, 0x40624, 0x140624, 0x24, 0x340604, 0x341624] do say "guards" x (setCr4 x s)      -- the second `mov cr4`, behind `mov cr3`
  for x in [0xD00, 0xD01, 0x500, 0xC00] do say "efer" x (writeMsr 0xC0000080 x s)
  for x in [0x28, 0, 3, 0x08, 0x2C, 0x30, 0x38, 0x18] do say "ltr" x (loadTask x s)
  for x in [0x400, 0x455, 0x100000400] do say "dr7" x (setDr7 x s)
