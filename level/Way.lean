-- SPDX-License-Identifier: GPL-2.0-only
import Forms
/-! # Our own code, as bytes: the same as way.S
`way.py` compares `way` with what the assembler makes of way.S, byte for byte. -/
set_option autoImplicit false
namespace Level
/-- a number as 4 bytes, the low one first -/
def le4 (n : Nat) : List UInt8 := [.ofNat n, .ofNat (n / 256), .ofNat (n / 65536), .ofNat (n / 16777216)]
def le8 (n : Nat) : List UInt8 := le4 n ++ le4 (n / 4294967296)
/-- the traps for which the processor puts a code on the stack (3A, 7.13 and table 7-1) -/
def coded (n : Nat) : Bool := n = 8 ∨ (10 ≤ n ∧ n ≤ 14) ∨ n = 17 ∨ n = 21 ∨ n = 29 ∨ n = 30
/-- the registers in the order of `save`: rax rcx rdx rbx rbp rsi rdi r8 .. r15, by Intel's numbers -/
def order : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def pushes (r : Nat) : List UInt8 := if r < 8 then [.ofNat (0x50 + r)] else [0x41, .ofNat (0x48 + r)]
def pops (r : Nat) : List UInt8 := if r < 8 then [.ofNat (0x58 + r)] else [0x41, .ofNat (0x50 + r)]
/-- one instruction after the other from the distance `o` on -/
def inRow : Nat → List (List UInt8) → Nat → Option (List UInt8)
  | _, [], _ => none
  | o, l :: L, x => if x = o then some l else inRow (o + l.length) L x
def save : List (List UInt8) := order.map pushes
def load : List (List UInt8) := ([0x48, 0xB8] ++ le8 0x1B) :: [0x8E, 0xD8] :: [0x8E, 0xC0] :: [0x8E, 0xE0] :: [0x8E, 0xE8] :: ([0x48, 0x8D, 0xA7] ++ le4 0) :: order.reverse.map pops ++ [[0x48, 0x8D, 0xA4, 0x24] ++ le4 16, [0x48, 0xCF]]
def markOne (i : Nat) : List (List UInt8) := [[0x48, 0x8B, 0x86] ++ le4 i, [0x48, 0x09, 0xD0], [0x48, 0x89, 0x86] ++ le4 i]
def marksCode : List (List UInt8) := [[0x48, 0xBA] ++ le8 0x60, [0x48, 0xB9] ++ le8 0, [0x4C, 0x8D, 0x87] ++ le4 0x4000,
  [0x48, 0x8B, 0x87] ++ le4 0, [0x48, 0x39, 0xC8], [0x0F, 0x84] ++ le4 10, [0x48, 0x09, 0xD0], [0x48, 0x89, 0x87] ++ le4 0, [0x48, 0x8D, 0xBF] ++ le4 8, [0x4C, 0x39, 0xC7], [0x0F, 0x85] ++ le4 (4294967296 - 42),
  [0x48, 0xBA] ++ le8 (2 ^ 40)] ++ markOne 8 ++ markOne 16 ++ markOne 24 ++ markOne 32
/-- once, behind the marks -/
def onceCode : List (List UInt8) := [[0x0F, 0x01, 0x13], [0x0F, 0x01, 0x5B, 0x10], [0x48, 0xB9] ++ le8 0xC0000080, [0x48, 0xB8] ++ le8 0xD00, [0x48, 0xBA] ++ le8 0, [0x0F, 0x30], [0x48, 0xB9] ++ le8 0x174, [0x48, 0xB8] ++ le8 0, [0x0F, 0x30],
  [0x48, 0xB8] ++ le8 0x24, [0x0F, 0x22, 0xE0], [0x48, 0xB8] ++ le8 0x80010035, [0x0F, 0x22, 0xC0], [0x48, 0x8D, 0x87] ++ le4 (4294967296 - 0x4000), [0x0F, 0x22, 0xD8], [0x48, 0xB8] ++ le8 0x300024, [0x0F, 0x22, 0xE0], [0x48, 0xB8] ++ le8 0x28, [0x0F, 0x00, 0xD8], [0x48, 0xB8] ++ le8 0, [0x0F, 0x00, 0xD0],
  [0x48, 0xB8] ++ le8 0x400, [0x0F, 0x23, 0xF8], [0x49, 0x8D, 0xBD] ++ le4 0, 0xE9 :: le4 (4294967296 - 0x184)]
/-- the traps that stop the machine: NMI, double fault, machine check -/
def stops (n : Nat) : Bool := n = 2 ∨ n = 8 ∨ n = 18
/-- piece `n`: three of them are `hlt` and `jmp` back to it; else `push 0` if there is no code, `push n`, `jmp save` -/
def piece (n x : Nat) : Option (List UInt8) :=
  if stops n then (if x = 0 then some [0xF4] else if x = 1 then some (0xE9 :: le4 (4294967296 - 6)) else none)
  else if coded n then (if x = 0 then some (0x68 :: le4 n) else if x = 5 then some (0xE9 :: le4 (4096 - (16 * n + 10))) else none)
  else if x = 0 then some (0x68 :: le4 0) else if x = 5 then some (0x68 :: le4 n) else if x = 10 then some (0xE9 :: le4 (4096 - (16 * n + 15))) else none
/-- **our code**: at the distance `o` from its beginning this instruction -/
def wayLines (o : Nat) : Option (List UInt8) :=
  if o < 4096 then piece (o / 16) (o % 16) else if o < 0x1040 then inRow 0x1000 save o else if o < 0x108F then inRow 0x1040 load o else if o < 0x1090 then inRow 0x108F [[0xFA]] o else if o < 0x1123 then inRow 0x1090 marksCode o else inRow 0x1123 onceCode o
end Level
