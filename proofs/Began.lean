-- SPDX-License-Identifier: GPL-2.0-only
import Wiped
import Onward
/-! # The first part of the base: from the first instruction to the head of the loop -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal low)
def first_start : List Ins := List.flatten [Code.vars, [.st 11 16 12, .st 11 24 6, .st 11 32 14, .st 11 40 13, .st 11 48 7, .num 3 Code.W, .num 2 (Code.W + Code.OWN), .num 0 0, .lab 90]]
theorem open_start : prog = first_start ++ behind 90 := by decide +kernel
def first_90 : List Ins := List.flatten [[.st 3 0 0, .lea 3 3 8, .cmp 3 2, .jcc below 90, .ld 2 11 24], Code.real 1 (Code.V + 0x1000), [.num 8 384, .ld 0 11 48, .adr 15 100, .ld 14 11 32]]
theorem open_90 : behind 90 = first_90 ++ (.jr 14 :: (.lab 100 :: behind 100)) := by decide +kernel
def first_100 : List Ins := List.flatten [Code.vars, [.num 1 0, .num 2 0, .num 8 0, .num 9 0, .ld 0 11 (0x1000 + 256), .adr 15 101, .ld 14 11 32]]
theorem open_100 : behind 100 = first_100 ++ (.jr 14 :: (.lab 101 :: behind 101)) := by decide +kernel
def first_101 : List Ins := List.flatten [Code.vars, [.ld 2 11 40], Code.real 1 (Code.V + 0x2000), [.num 8 104, .ld 0 11 48, .adr 15 102, .ld 14 11 32]]
theorem open_101 : behind 101 = first_101 ++ (.jr 14 :: (.lab 102 :: behind 102)) := by decide +kernel
def first_102 : List Ins := List.flatten [Code.vars, [.ld 0 11 0x2040, .st 11 88 0, .ld 2 11 0x2030, .st 11 72 2], Code.real 1 (Code.V + 0x2100), [.num 8 24, .ld 0 11 48, .adr 15 103, .ld 14 11 32]]
theorem open_102 : behind 102 = first_102 ++ (.jr 14 :: (.lab 103 :: behind 103)) := by decide +kernel
def first_103 : List Ins := List.flatten [Code.vars, [.ld 0 11 0x2108, .st 11 56 0, .ld 0 11 0x2110, .st 11 64 0, .ld 2 11 88], Code.real 1 (Code.V + 0x2100), [.num 8 56, .ld 0 11 48, .adr 15 104, .ld 14 11 32]]
theorem open_103 : behind 103 = first_103 ++ (.jr 14 :: (.lab 104 :: behind 104)) := by decide +kernel
def first_104 : List Ins := List.flatten [Code.vars, [.ld 0 11 0x2108, .st 11 80 0, .ld 0 11 0x2128, .st 11 120 0, .ld 1 11 88, .ld 0 11 0x2130, .adr 15 119, .ld 14 11 32]]
theorem open_104 : behind 104 = first_104 ++ (.jr 14 :: (.lab 119 :: behind 119)) := by decide +kernel
def first_119 : List Ins := List.flatten [Code.vars, [.num 0 0x7FFFFFFF, .st 11 144 0], Code.real 9 (Code.V + 144), [.num 1 1, .num 2 1, .num 8 1024, .ld 0 11 (0x1000 + 40), .adr 15 120, .ld 14 11 32]]
theorem open_119 : behind 119 = first_119 ++ (.jr 14 :: (.lab 120 :: behind 120)) := by decide +kernel
def first_120 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal Code.stop, .ld 1 11 144, .num 0 0x1FFFFF, .add 1 0, .shr 1 21, .shl 1 21, .st 11 112 1, .num 2 0x200000, .num 8 0, .ld 0 11 (0x1000 + 360), .adr 15 126, .ld 14 11 32]]
theorem open_120 : behind 120 = first_120 ++ (.jr 14 :: (.lab 126 :: behind 126)) := by decide +kernel
def first_126 : List Ins := List.flatten [Code.vars, [.ld 1 11 112], Code.real 2 Code.RING, [.num 8 Code.RINGLEN, .ld 0 11 48, .adr 15 121, .ld 14 11 32]]
theorem open_126 : behind 126 = first_126 ++ (.jr 14 :: (.lab 121 :: behind 121)) := by decide +kernel
def first_121 : List Ins := List.flatten [Code.vars, [.ld 0 11 112, .lea 0 0 8, .adr 15 127, .ld 14 11 32]]
theorem open_121 : behind 121 = first_121 ++ (.jr 14 :: (.lab 127 :: behind 127)) := by decide +kernel
def first_127 : List Ins := List.flatten [Code.vars, [.ld 14 11 112, .lea 14 14 16, .adr 15 122]]
theorem open_127 : behind 127 = first_127 ++ (.jr 14 :: (.lab 122 :: behind 122)) := by decide +kernel
def first_122 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc equal Code.stop, .st 11 152 0, .num 1 50000, .ld 0 11 (0x1000 + 248), .adr 15 123, .ld 14 11 32]]
theorem open_122 : behind 122 = first_122 ++ (.jr 14 :: (.lab 123 :: behind 123)) := by decide +kernel
def first_123 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal Code.stop, .ld 14 11 112, .lea 14 14 16, .adr 15 124]]
theorem open_123 : behind 123 = first_123 ++ (.jr 14 :: (.lab 124 :: behind 124)) := by decide +kernel
def first_124 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc equal Code.stop, .ld 1 11 152, .sub 0 1, .num 3 (Code.W + 0x1300000), .st 3 8 0, .ld 0 11 112, .st 3 16 0, .ld 0 11 16, .num 1 Code.W, .add 0 1, .st 3 24 0, .num 12 (Code.RING + 0x3F00), .num 13 (Code.W + 0x1370000), .num 14 64, .adr 10 125, .jmp Code.move, .lab 125]]
theorem open_124 : behind 124 = first_124 ++ behind 125 := by decide +kernel
def first_125 : List Ins := List.flatten [Code.vars, Code.real 2 Code.BLOCKS, Code.real 9 (Code.V + 136), Code.real 10 (Code.V + 144), [.num 1 2, .num 8 0, .ld 0 11 (0x1000 + 312), .adr 15 105, .ld 14 11 32]]
theorem open_125 : behind 125 = first_125 ++ (.jr 14 :: (.lab 105 :: behind 105)) := by decide +kernel
def first_105 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal Code.stop, .ld 8 11 136, .num 3 (Code.W + 0x1300000), .st 3 0 8, .cmpi 8 601, .jcc atLeast Code.stop, .shl 8 3, .ld 2 11 144], Code.real 1 Code.HANDLES, [.ld 0 11 48, .adr 15 106, .ld 14 11 32]]
theorem open_105 : behind 105 = first_105 ++ (.jr 14 :: (.lab 106 :: behind 106)) := by decide +kernel
def first_106 : List Ins := List.flatten [Code.vars, [.num 0 0, .st 11 152 0, .lab 107]]
theorem open_106 : behind 106 = first_106 ++ behind 107 := by decide +kernel
def first_107 : List Ins := List.flatten [[.ld 1 11 152, .ld 0 11 136, .cmp 1 0, .jcc atLeast 110, .shl 1 3, .num 3 Code.HANDLES, .add 3 1, .ld 1 3 0], Code.real 2 Code.BLOCKS, Code.real 8 (Code.V + 160), [.ld 0 11 (0x1000 + 152), .adr 15 108, .ld 14 11 32]]
theorem open_107 : behind 107 = first_107 ++ (.jr 14 :: (.lab 108 :: behind 108)) := by decide +kernel
def first_108 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal Code.stop, .ld 2 11 160], Code.real 1 (Code.V + 0x2200), [.num 8 48, .ld 0 11 48, .adr 15 109, .ld 14 11 32]]
theorem open_108 : behind 108 = first_108 ++ (.jr 14 :: (.lab 109 :: behind 109)) := by decide +kernel
def first_109 : List Ins := List.flatten [Code.vars, [.ld 2 11 0x2208], Code.real 1 (Code.V + 0x2300), [.num 8 48, .ld 0 11 48, .adr 15 111, .ld 14 11 32]]
theorem open_109 : behind 109 = first_109 ++ (.jr 14 :: (.lab 111 :: behind 111)) := by decide +kernel
def first_111 : List Ins := List.flatten [Code.vars, [.ld 1 11 152, .shl 1 6, .num 3 Code.DEV, .add 3 1, .ld 0 11 160, .st 3 0 0, .ld 0 11 0x2300, .st 3 40 0], Code.low 0, [.st 3 8 0, .ld 0 11 0x2218, .st 3 16 0, .ld 0 11 0x2220, .st 3 24 0, .ld 0 11 0x2228, .st 3 32 0, .ld 1 11 152, .num 0 48, .mul 1 0, .num 3 (Code.W + 0x1300020), .add 3 1, .ld 0 11 0x2300, .st 3 0 0, .ld 0 11 0x2308, .st 3 8 0, .ld 0 11 0x2318, .st 3 16 0, .ld 0 11 0x2200, .num 1 0x20001, .cmp 0 1, .jcc below 131, .ld 0 11 0x2320, .st 3 32 0, .ld 0 11 0x2328, .st 3 40 0, .lab 131]]
theorem open_111 : behind 111 = first_111 ++ behind 131 := by decide +kernel
def first_131 : List Ins := List.flatten [[.ld 8 11 152], Code.handle, [.ld 1 11 (Code.X + 8)], Code.real 2 (Code.NAMES + 16 * 1), Code.real 8 (Code.V + Code.X), [.ld 0 11 (0x1000 + 152), .adr 15 128, .ld 14 11 32]]
theorem open_131 : behind 131 = first_131 ++ (.jr 14 :: (.lab 128 :: behind 128)) := by decide +kernel
def first_128 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal 129, .ld 2 11 Code.X], Code.real 1 (Code.V + Code.X + 64), [.num 8 8, .ld 0 11 48, .adr 15 130, .ld 14 11 32]]
theorem open_128 : behind 128 = first_128 ++ (.jr 14 :: (.lab 130 :: behind 130)) := by decide +kernel
def first_130 : List Ins := List.flatten [Code.vars, [.ld 0 11 (Code.X + 64), .num 1 Code.OLD, .cmp 0 1, .jcc unequal 129, .ld 1 11 152, .num 0 48, .mul 1 0, .num 3 (Code.W + 0x1300020), .add 3 1, .num 0 1, .st 3 24 0, .lab 129]]
theorem open_130 : behind 130 = first_130 ++ behind 129 := by decide +kernel
def first_129 : List Ins := List.flatten [[.ld 1 11 152, .lea 1 1 1, .st 11 152 1, .jmp 107, .lab 110]]
theorem open_129 : behind 129 = first_129 ++ behind 110 := by decide +kernel
def first_110 : List Ins := List.flatten [[.num 3 Code.REC, .st 11 0 3, .num 0 (512 * 4294967296), .st 3 0 0, .num 0 (3 * 4294967296), .st 3 8 0, .lea 3 3 16, .st 11 216 3, .jmp Code.loop]]
theorem open_110 : behind 110 = first_110 ++ (behind 110).drop first_110.length := by decide +kernel
/-! ## What the firmware says at the start -/
/-- **the firmware as the base finds it**: the numbers that entry.S gives; its own memory `byte`, as far as it is read here: it stays as it is; which disks there are, and the address that AllocatePages will give for BOSS -/
class Boots where
  (add gate boot system copy list room : UInt64)
  byte : UInt64 → UInt8
  devs : Nat
  block : Nat → UInt64
  /-- our memory does not go over the end of the addresses (`real` of `sys` begins at Code.W + add) -/
  end' : (UInt64.ofNat Code.W + add).toNat + 0x12000000 < 18446744073709551616
  /-- 4 MiB below 2 GiB, as asked -/
  below : room.toNat + 0x400000 ≤ 0x80000000
  ring : Nat → Nat → Sys.Mem → Sys.Mem → Prop
namespace Boots
variable (B : Boots)
def rd (p : UInt64) (n : Nat) : List UInt8 := (List.range n).map fun i => B.byte (p + UInt64.ofNat i)
def w8 (p : UInt64) : UInt64 := UInt64.ofNat (nat8 (B.rd p 8))
/-- a function by its place in the table of the boot services (UEFI 2.10, 4.4) -/
def fn (k : Nat) : UInt64 := B.w8 (B.boot + UInt64.ofNat k)
def keys : UInt64 := B.w8 (B.system + 48)
def text : UInt64 := B.w8 (B.system + 64)
def media (i : Nat) : UInt64 := B.w8 (B.block i + 8)
/-- the first multiple of 2 MiB in the 4 MiB -/
def boss : UInt64 := (B.room + 0x1FFFFF) >>> 21 <<< 21
theorem boss_low : B.boss.toNat + 0x200000 ≤ 0x80000000 := by
  have b := B.below; unfold boss
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_add]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]; omega
/-- the firmware of the loop, `Firm`, is this one: each number is read from the firmware's memory, by its place in the tables of UEFI (2.10: 4.3, 4.4, 12.3, 12.4, 13.9) -/
instance firm [B : Boots] : Firm where
  gate := B.gate
  add := B.add
  copy := B.copy
  handle := B.fn 152
  keys := B.keys
  stroke := B.w8 (B.keys + 8)
  wait := B.fn 96
  stall := B.fn 248
  text := B.text
  say := B.w8 (B.text + 8)
  colour := B.w8 (B.text + 40)
  boss := B.boss
  low := B.boss_low
  ring := B.ring
  disks := B.devs
  this := B.block
  id := fun i => B.w8 (B.media i) <<< 32 >>> 32
  read := fun i => B.w8 (B.block i + 24)
  write := fun i => B.w8 (B.block i + 32)
  about := fun i => B.w8 (B.media i)
/-- the pieces of its memory that are read here -/
def Fixed (p : UInt64) (n : Nat) : Prop := ((p, n) = (B.boot, 384)) ∨ ((p, n) = (B.system, 104)) ∨ ((p, n) = (B.keys, 24)) ∨ ((p, n) = (B.text, 56)) ∨ ((p, n) = (B.list, 8 * B.devs)) ∨ (∃ (i : Nat), (i < B.devs) ∧ (((p, n) = (B.block i, 48)) ∨ ((p, n) = (B.media i, 48))))
end Boots
/-- where a copy may go: the base's place for copies and that for the names of the disks -/
def Shelf (a n : Nat) : Prop := (Code.V + 4096 ≤ a) ∧ (a + n ≤ Code.DEV)
/-- the names of the protocols for disks, and of the one that tells the kind (UEFI 2.10, 13.9; PI 1.8) -/
def BLOCK_GUID : List UInt8 := [0x21, 0x5b, 0x4e, 0x96, 0x59, 0x64, 0xd2, 0x11, 0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b]
variable [P : Progs] [B : Boots]
/-- what the base may ask here -/
inductive Wants (c : Cpu) : Prop
  | look (a n : Nat) : c.reg 0 = B.copy → c.reg 1 = UInt64.ofNat a + B.add → c.reg 8 = UInt64.ofNat n → B.Fixed (c.reg 2) n → Shelf a n → Wants c
  | peek (x n : Nat) : c.reg 0 = B.copy → c.reg 1 = UInt64.ofNat x + B.add → c.reg 8 = UInt64.ofNat n → Room x n → Wants c
  | dog : c.reg 0 = B.fn 256 → c.reg 1 = 0 → c.reg 2 = 0 → c.reg 8 = 0 → c.reg 9 = 0 → Wants c
  | clear : c.reg 0 = B.w8 (B.text + 48) → c.reg 1 = B.text → Wants c
  | room : c.reg 0 = B.fn 40 → c.reg 1 = 1 → c.reg 2 = 1 → c.reg 8 = 1024 → c.reg 9 = UInt64.ofNat (Code.V + 144) + B.add → ld8 c.mem (Code.V + 144) = 0x7FFFFFFF → Wants c
  | zero : c.reg 0 = B.fn 360 → c.reg 1 = B.boss → c.reg 2 = 0x200000 → c.reg 8 = 0 → Wants c
  | put : c.reg 0 = B.copy → c.reg 1 = B.boss → c.reg 2 = UInt64.ofNat Code.RING + B.add → c.reg 8 = UInt64.ofNat Code.RINGLEN → Wants c
  | note : c.reg 0 = B.boss + 8 → Wants c
  | stall : c.reg 0 = B.fn 248 → c.reg 1 = 50000 → Wants c
  | devs : c.reg 0 = B.fn 312 → c.reg 1 = 2 → c.reg 2 = UInt64.ofNat Code.BLOCKS + B.add → slice c.mem Code.BLOCKS 16 = BLOCK_GUID → c.reg 8 = 0 → c.reg 9 = UInt64.ofNat (Code.V + 136) + B.add → c.reg 10 = UInt64.ofNat (Code.V + 144) + B.add → Wants c
  | open' (i : Nat) : i < B.devs → c.reg 0 = B.fn 152 → c.reg 1 = B.w8 (B.list + UInt64.ofNat (8 * i)) → c.reg 2 = UInt64.ofNat Code.BLOCKS + B.add → slice c.mem Code.BLOCKS 16 = BLOCK_GUID → c.reg 8 = UInt64.ofNat (Code.V + 160) + B.add → Wants c
  | ask (x : Nat) : c.reg 0 = B.fn 152 → c.reg 8 = UInt64.ofNat x + B.add → Room x 8 → Wants c
/-- **what comes of it**: assumed of the firmware. No call here writes to a disk -/
structure Gives (c c' : Cpu) : Prop where
  /-- CopyMem, from its own memory into ours -/
  look : ¬ Flushing c → ∀ (a n : Nat), c.reg 0 = B.copy → c.reg 1 = UInt64.ofNat a + B.add → c.reg 8 = UInt64.ofNat n → B.Fixed (c.reg 2) n → Shelf a n → c'.mem = Base.write c.mem a (B.rd (c.reg 2) n)
  /-- the same; what comes is not said -/
  peek : ∀ (x n : Nat), c.reg 0 = B.copy → c.reg 1 = UInt64.ofNat x + B.add → c.reg 8 = UInt64.ofNat n → Room x n → ∀ (a : Nat), (a < x ∨ x + n ≤ a) → c'.mem a = c.mem a
  /-- SetWatchdogTimer; ClearScreen; Stall; SetMem and CopyMem to BOSS, of which a piece can be seen here (`Mem` in proofs/Disks.lean): it becomes 0, and the copy of around.S lies before it; `note` of around.S -/
  dog : c.reg 0 = B.fn 256 → c.reg 1 = 0 → c.reg 2 = 0 → c.reg 8 = 0 → c.reg 9 = 0 → c'.mem = c.mem
  clear : c.reg 0 = B.w8 (B.text + 48) → c.reg 1 = B.text → c'.mem = c.mem
  zero : c.reg 0 = B.fn 360 → c.reg 1 = B.boss → c.reg 2 = 0x200000 → c.reg 8 = 0 → ∀ (a : Nat), (a < Code.W + Sys.BOS ∨ Code.W + Sys.BOS + 0x200000 ≤ a) → c'.mem a = c.mem a
  put : c.reg 0 = B.copy → c.reg 1 = B.boss → c.reg 2 = UInt64.ofNat Code.RING + B.add → c.reg 8 = UInt64.ofNat Code.RINGLEN → c'.mem = c.mem
  note : c.reg 0 = B.boss + 8 → c'.mem = c.mem
  stall : c.reg 0 = B.fn 248 → c.reg 1 = 50000 → c'.mem = c.mem
  /-- AllocatePages: below the address that stands there; the place, if it says 0; what lies in it then is not said -/
  room : c.reg 0 = B.fn 40 → c.reg 1 = 1 → c.reg 2 = 1 → c.reg 8 = 1024 → c.reg 9 = UInt64.ofNat (Code.V + 144) + B.add → ld8 c.mem (Code.V + 144) = 0x7FFFFFFF →
    (∀ (a : Nat), (a < Code.V + 144 ∨ Code.V + 152 ≤ a) → (a < Code.W + Sys.BOS ∨ Code.W + Sys.BOS + 0x200000 ≤ a) → c'.mem a = c.mem a) ∧ (c'.reg 0 = 0 → ld8 c'.mem (Code.V + 144) = B.room)
  /-- LocateHandleBuffer: how many disks, and where their names stand -/
  devs : c.reg 0 = B.fn 312 → c.reg 1 = 2 → c.reg 2 = UInt64.ofNat Code.BLOCKS + B.add → slice c.mem Code.BLOCKS 16 = BLOCK_GUID → c.reg 8 = 0 → c.reg 9 = UInt64.ofNat (Code.V + 136) + B.add → c.reg 10 = UInt64.ofNat (Code.V + 144) + B.add →
    (∀ (a : Nat), (a < Code.V + 136 ∨ Code.V + 152 ≤ a) → c'.mem a = c.mem a) ∧ (c'.reg 0 = 0 → (B.devs < 18446744073709551616) ∧ (ld8 c'.mem (Code.V + 136) = UInt64.ofNat B.devs) ∧ (ld8 c'.mem (Code.V + 144) = B.list))
  /-- HandleProtocol: what disk `i` can do; or for another protocol, then what comes is not said -/
  open' : ∀ (i : Nat), i < B.devs → c.reg 0 = B.fn 152 → c.reg 1 = B.w8 (B.list + UInt64.ofNat (8 * i)) → c.reg 2 = UInt64.ofNat Code.BLOCKS + B.add → slice c.mem Code.BLOCKS 16 = BLOCK_GUID → c.reg 8 = UInt64.ofNat (Code.V + 160) + B.add →
    (∀ (a : Nat), (a < Code.V + 160 ∨ Code.V + 168 ≤ a) → c'.mem a = c.mem a) ∧ (c'.reg 0 = 0 → ld8 c'.mem (Code.V + 160) = B.block i)
  ask : ∀ (x : Nat), c.reg 0 = B.fn 152 → c.reg 8 = UInt64.ofNat x + B.add → Room x 8 → ∀ (a : Nat), (a < x ∨ x + 8 ≤ a) → c'.mem a = c.mem a
/-- what more is known of the answers: `c`: the machine behind the call, at the label `n`. Nothing, if nothing is said; for the example of one run it is what its firmware does -/
class Answers where
  says : Nat → Cpu → Prop
instance (priority := low) whatever : Answers := ⟨fun _ _ => True⟩
/-- code, calls of the firmware, and `begin` of around.S, which reads the clock and sets the switches of the processor -/
inductive Begins [A : Answers] (T : List Ins → Cpu → Prop) : List Ins → Cpu → Prop
  | now {l c} : T l c → Begins T l c
  | code {U : List Ins → Cpu → Prop} {l c} : Leads U l c → (∀ (l : List Ins) (c : Cpu), U l c → Begins T l c) → Begins T l c
  | call {l c n} : c.reg 14 = B.gate → c.reg 15 = place n → isPlace n → Wants c → (∀ (c' : Cpu), Gives c c' → A.says n c' → Begins T (behind n) c') → Begins T (.jr 14 :: l) c
  | clock {l c n} : c.reg 14 = B.boss + 16 → c.reg 15 = place n → isPlace n → (∀ (c' : Cpu), c'.mem = c.mem → A.says n c' → Begins T (behind n) c') → Begins T (.jr 14 :: l) c
/-! ## What is known of the memory on the way -/
/-- the part that the base fills for `sys`: four numbers, and 48 bytes for each of `n` disks; and the end piece for programs of nano -/
def Said (n i : Nat) : Prop := (0x1300000 ≤ i ∧ i < 0x1300020 + 48 * n) ∨ (0x1370000 ≤ i ∧ i < 0x1370040)
structure Olds (n : Nat) (m0 m : Mem) (l : List (Nat × UInt64)) : Prop where
  low : ∀ (a : Nat), a < Code.REC → m a = m0 a
  zero : ∀ (i : Nat), i < 0x2000000 → ¬ Said n i → m (Code.W + i) = 0
  num : ∀ q ∈ l, ld8 m q.1 = q.2
/-- before the disks are written down -/
abbrev Old (m0 m : Mem) (l : List (Nat × UInt64)) : Prop := Olds 0 m0 m l
/-- `n` bytes at `x` are neither code nor what stays zero -/
def Free (d x n : Nat) : Prop := (Code.REC ≤ x ∧ x + n ≤ Code.W) ∨ (Code.W + 0x1300000 ≤ x ∧ x + n ≤ Code.W + 0x1300020 + 48 * d) ∨ (Code.W + 0x1370000 ≤ x ∧ x + n ≤ Code.W + 0x1370040)
theorem Olds.off {k0 : Nat} {m0 m m' : Mem} {l : List (Nat × UInt64)} (h : Olds k0 m0 m l) {x n : Nat} (e : ∀ (a : Nat), (a < x ∨ x + n ≤ a) → m' a = m a) (f : Free k0 x n) (w : ∀ q ∈ l, q.1 + 8 ≤ x ∨ x + n ≤ q.1) : Olds k0 m0 m' l := by
  unfold Free at f; nums at f
  exact ⟨fun a ha => (e a (by nums at ha; omega)).trans (h.low a ha), fun i hi s => (e _ (by unfold Said at s; nums; omega)).trans (h.zero i hi s), fun q hq => (ld_congr fun a h1 h2 => e a (by have := w q hq; omega)).trans (h.num q hq)⟩
/-- the same, but for the window on BOSS, too -/
theorem Olds.but {k0 : Nat} {m0 m m' : Mem} {l : List (Nat × UInt64)} (h : Olds k0 m0 m l) {x n : Nat} (e : ∀ (a : Nat), (a < x ∨ x + n ≤ a) → (a < Code.W + Sys.BOS ∨ Code.W + Sys.BOS + 0x200000 ≤ a) → m' a = m a) (f : Free k0 x n) (w : ∀ q ∈ l, q.1 + 8 ≤ x ∨ x + n ≤ q.1) (z : ∀ q ∈ l, q.1 + 8 ≤ 2919235584) : Olds k0 m0 m' l := by
  unfold Free at f; have bo : Sys.BOS = 536870912 := rfl; rw [bo] at e; nums at f e
  exact ⟨fun a ha => (e a (by nums at ha; omega) (by nums at ha; omega)).trans (h.low a ha), fun i hi s => (e _ (by unfold Said at s; nums; omega) (by nums; omega)).trans (h.zero i hi s), fun q hq => (ld_congr fun a h1 h2 => e a (by have := w q hq; omega) (by have := z q hq; omega)).trans (h.num q hq)⟩
theorem Olds.put {k0 : Nat} {m0 m : Mem} {l : List (Nat × UInt64)} (h : Olds k0 m0 m l) (x : Nat) (v : UInt64) (f : Free k0 x 8) (w : ∀ q ∈ l, q.1 + 8 ≤ x ∨ x + 8 ≤ q.1) : Olds k0 m0 (write m x (word v)) ((x, v) :: l) := by
  obtain ⟨a, b, c⟩ := h.off (m' := write m x (word v)) (x := x) (n := 8) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) f w
  exact ⟨a, b, fun q hq => (List.mem_cons.1 hq).elim (fun e => by rw [e]; exact ld_same _ _ _) (c q)⟩
theorem Olds.also {k0 : Nat} {m0 m : Mem} {l : List (Nat × UInt64)} (h : Olds k0 m0 m l) {x : Nat} {v : UInt64} (e : ld8 m x = v) : Olds k0 m0 m ((x, v) :: l) := ⟨h.low, h.zero, fun q hq => (List.mem_cons.1 hq).elim (fun z => by rw [z]; exact e) (h.num q)⟩
theorem Olds.only {k0 : Nat} {m0 m : Mem} {l l' : List (Nat × UInt64)} (h : Olds k0 m0 m l) (s : ∀ q ∈ l', q ∈ l) : Olds k0 m0 m l' := ⟨h.low, h.zero, fun q hq => h.num q (s q hq)⟩
theorem Olds.at' {k0 : Nat} {m0 m : Mem} {l : List (Nat × UInt64)} {k : Nat} {v : UInt64} (h : Olds k0 m0 m l) (i : (k, v) ∈ l) : ld8 m k = v := by have e := h.num (k, v) i; dsimp only at e; exact e
/-- a number in a piece that was copied from the firmware's memory -/
theorem ld_copied (m : Mem) (a n k : Nat) (p : UInt64) (h : k + 8 ≤ n) : ld8 (write m a (B.rd p n)) (a + k) = B.w8 (p + UInt64.ofNat k) := by
  unfold ld8 Boots.w8; rw [slice_part _ _ _ _ _ (by unfold Boots.rd; simp; exact h)]; congr 2
  unfold Boots.rd; apply List.ext_getElem
  · simp; omega
  · intro i h1 h2; simp at h1 h2 ⊢; congr 1; rw [UInt64.add_assoc]
theorem rd_len (p : UInt64) (n : Nat) : (B.rd p n).length = n := by simp [Boots.rd]
/-! ## The way, piece by piece. `L0` .. `L5`: the numbers that are in their place -/
def L0 : List (Nat × UInt64) := [(2159018000, B.add), (2159018008, B.boot), (2159018016, B.gate), (2159018024, B.system), (2159018032, B.copy)]
def L1 : List (Nat × UInt64) := [(2159022120, B.fn 40), (2159022176, B.fn 96), (2159022232, B.fn 152), (2159022328, B.fn 248), (2159022336, B.fn 256), (2159022392, B.fn 312), (2159022440, B.fn 360)] ++ L0
def L2 : List (Nat × UInt64) := [(2159018056, B.keys), (2159018072, B.text)] ++ L1
def L3 : List (Nat × UInt64) := (2159018040, B.w8 (B.keys + 8)) :: L2
def L4 : List (Nat × UInt64) := [(2159018104, B.w8 (B.text + 40)), (2159018064, B.w8 (B.text + 8))] ++ L3
def L5 : List (Nat × UInt64) := (2159018096, B.boss) :: L4
macro "lists" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [L0, L1, L2, L3, L4, L5, List.cons_append, List.nil_append] $[$loc]?)
/-- number `k` is `v`, from the list -/
macro "known" h:term : tactic => `(tactic| exact Olds.at' $h (by lists; simp only [List.mem_cons, true_or, or_true]))
/-- the four numbers of `Speaks` are there from L4 on -/
theorem Olds.speaks {k0 : Nat} {m0 m : Mem} {K : List (Nat × UInt64)} (h : Olds k0 m0 m K) (h1 : (2159018000, B.add) ∈ K) (h2 : (2159018016, B.gate) ∈ K) (h3 : (2159018072, B.text) ∈ K) (h4 : (2159018064, B.w8 (B.text + 8)) ∈ K) : Speaks m := by
  have e1 : ld8 m 2159018000 = B.add := Olds.at' h h1
  have e2 : ld8 m 2159018016 = B.gate := Olds.at' h h2
  have e3 : ld8 m 2159018072 = B.text := Olds.at' h h3
  have e4 : ld8 m 2159018064 = B.w8 (B.text + 8) := Olds.at' h h4
  constructor
  · nums; exact e1
  · nums; exact e2
  · nums; exact e3
  · nums; exact e4
macro "speaks" h:term : tactic => `(tactic| exact Olds.speaks $h (by lists; simp only [List.mem_cons, true_or, or_true]) (by lists; simp only [List.mem_cons, true_or, or_true]) (by lists; simp only [List.mem_cons, true_or, or_true]) (by lists; simp only [List.mem_cons, true_or, or_true]))
/-- other numbers than those that change -/
macro "away" : tactic => `(tactic| (lists; simp))
variable [A : Answers] {T : List Ins → Cpu → Prop} {m0 : Mem}
/-- the firmware's answer to a call that is none of record 14 -/
structure Gave (c c' : Cpu) : Prop extends Gives c c' where
  outside : ¬ Flushing c
/-- a call that leaves the memory alone, or a copy, with the numbers before and after -/
theorem to_call {l : List Ins} {c : Cpu} (n : Nat) (hp : isPlace n) (K : List (Nat × UInt64)) (W : Cpu → Prop) (w : ∀ (c : Cpu), W c → Wants c) (L : Leads (fun l c2 => (l = .jr 14 :: (.lab n :: behind n)) ∧ (c2.reg 14 = B.gate) ∧ (c2.reg 15 = place n) ∧ (W c2) ∧ (Old m0 c2.mem K)) l c)
    (next : ∀ (c2 c3 : Cpu), W c2 → Old m0 c2.mem K → Gave c2 c3 → A.says n c3 → Begins T (behind n) c3) (no : ∀ q ∈ Sites, place n ≠ place q.1 := by decide +kernel) : Begins T l c := by
  refine .code L ?_; rintro l c2 ⟨rfl, g, g', q, o⟩; exact .call g g' hp (w _ q) fun c3 R sy => next c2 c3 q o ⟨R, not_flushing g' no⟩ sy
/-- what a copy asks for -/
def Looks (a n : Nat) (p : UInt64) (c : Cpu) : Prop := (c.reg 0 = B.copy) ∧ (c.reg 1 = UInt64.ofNat a + B.add) ∧ (c.reg 8 = UInt64.ofNat n) ∧ (c.reg 2 = p)
theorem Looks.wants {a n : Nat} {p : UInt64} (f : B.Fixed p n) (s : Shelf a n) (c : Cpu) (h : Looks a n p c) : Wants c := .look a n h.1 h.2.1 h.2.2.1 (by rw [h.2.2.2]; exact f) s
theorem Looks.gives {a n : Nat} {p : UInt64} (f : B.Fixed p n) (s : Shelf a n) {c c' : Cpu} (h : Looks a n p c) (R : Gave c c') : c'.mem = write c.mem a (B.rd p n) := by have e := R.look R.outside a n h.1 h.2.1 h.2.2.1 (by rw [h.2.2.2]; exact f) s; rw [h.2.2.2] at e; exact e
/-- after a copy: the old numbers, and one from the piece -/
theorem Olds.copied {k0 : Nat} {m m' : Mem} {K : List (Nat × UInt64)} {a n : Nat} {p : UInt64} (h : Olds k0 m0 m K) (e : m' = write m a (B.rd p n)) (f : Free k0 a n) (w : ∀ q ∈ K, q.1 + 8 ≤ a ∨ a + n ≤ q.1) : Olds k0 m0 m' K :=
  h.off (fun x hx => by rw [e]; exact write_off _ _ _ _ (by rw [rd_len]; omega)) f w
theorem ld_of {m m' : Mem} {a n : Nat} {p : UInt64} (e : m' = write m a (B.rd p n)) (k : Nat) (h : k + 8 ≤ n) : ld8 m' (a + k) = B.w8 (p + UInt64.ofNat k) := by rw [e]; exact ld_copied _ _ _ _ _ h
theorem b100 {c : Cpu} (h : Old m0 c.mem L0) (g11 : c.reg 11 = 2159017984) (next : ∀ (c' : Cpu), Old m0 c'.mem L1 → Begins T (behind 100) c') :
    Begins T ([.ld 2 11 24] ++ (Code.real 1 (Code.V + 0x1000) ++ ([.num 8 384, .ld 0 11 48, .adr 15 100, .ld 14 11 32] ++ (.jr 14 :: (.lab 100 :: behind 100))))) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have ad : ld8 c.mem 2159018000 = B.add := by known h
  have cp : ld8 c.mem 2159018032 = B.copy := by known h
  have bo : ld8 c.mem 2159018008 = B.boot := by known h
  have f : B.Fixed B.boot 384 := .inl rfl
  have s : Shelf 2159022080 384 := by unfold Shelf; decide
  refine to_call (m0 := m0) 100 (by decide +kernel) L0 (Looks 2159022080 384 B.boot) (Looks.wants f s) ?_ fun c2 c3 q o R sy => ?_
  · rw [← List.append_assoc, ← List.append_assoc]; apply does; unfold Code.real; walk [g11, gt, ad, cp, bo]
    exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, h⟩
  · have e := q.gives f s R; have o3 := o.copied e (by unfold Free; decide) (by away)
    exact next c3 (((((((o3.also (ld_of e 360 (by decide))).also (ld_of e 312 (by decide))).also (ld_of e 256 (by decide))).also (ld_of e 248 (by decide))).also (ld_of e 152 (by decide))).also (ld_of e 96 (by decide))).also (ld_of e 40 (by decide)))
theorem b101 {c : Cpu} (h : Old m0 c.mem L1) (next : ∀ (c' : Cpu), Old m0 c'.mem L1 → Begins T (behind 101) c') : Begins T (behind 100) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have fn : ld8 c.mem 2159022336 = B.fn 256 := by known h
  refine to_call (m0 := m0) 101 (by decide +kernel) L1 (fun c => (c.reg 0 = B.fn 256) ∧ (c.reg 1 = 0) ∧ (c.reg 2 = 0) ∧ (c.reg 8 = 0) ∧ (c.reg 9 = 0)) (fun _ q => .dog q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_100]; apply does; unfold first_100; walk [gt, fn]; exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, h⟩
  · exact next c3 (by rw [R.dog q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2]; exact o)
theorem b102 {c : Cpu} (h : Old m0 c.mem L1) (next : ∀ (c' : Cpu), Old m0 c'.mem ([(2159026240, B.text), (2159026224, B.keys)] ++ L1) → Begins T (behind 102) c') : Begins T (behind 101) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have ad : ld8 c.mem 2159018000 = B.add := by known h
  have cp : ld8 c.mem 2159018032 = B.copy := by known h
  have sy : ld8 c.mem 2159018024 = B.system := by known h
  have f : B.Fixed B.system 104 := .inr (.inl rfl)
  have s : Shelf 2159026176 104 := by unfold Shelf; decide
  refine to_call (m0 := m0) 102 (by decide +kernel) L1 (Looks 2159026176 104 B.system) (Looks.wants f s) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_101]; apply does; unfold first_101 Code.real; walk [gt, ad, cp, sy]; exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, h⟩
  · have e := q.gives f s R; have o3 := o.copied e (by unfold Free; decide) (by away)
    exact next c3 ((o3.also (ld_of e 48 (by decide))).also (ld_of e 64 (by decide)))
/-- **what came back is an answer with which the base does not go on**. The machine stands at the label `n`, right behind a call; register 0 has the answer. 120: AllocatePages, below 2 GiB; 123: Stall; 105: LocateHandleBuffer, the list of the disks, or there are more than 600; 108: HandleProtocol, what a disk can do: here anything but 0 is an error. 122 and 124: `begin` of around.S, which looks at the processor: 0 if something is missing -/
def Bad (n : Nat) (c : Cpu) : Prop := ((n = 120 ∨ n = 123 ∨ n = 105 ∨ n = 108) ∧ (c.reg 0 ≠ 0)) ∨ ((n = 122 ∨ n = 124) ∧ (c.reg 0 = 0)) ∨ ((n = 105) ∧ (600 < B.devs))
/-- .. and then it stops, with no other call before that -/
def Broken (n : Nat) (c : Cpu) : Prop := (Bad n c) ∧ (A.says n c) ∧ (Leads (fun l c' => Over l c') (behind n) c)
macro "free" : tactic => `(tactic| (unfold Free; decide))
theorem b103 {c : Cpu} (h : Old m0 c.mem ([(2159026240, B.text), (2159026224, B.keys)] ++ L1)) (next : ∀ (c' : Cpu), Old m0 c'.mem ((2159026440, B.w8 (B.keys + 8)) :: L2) → Begins T (behind 103) c') : Begins T (behind 102) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have ad : ld8 c.mem 2159018000 = B.add := by known h
  have cp : ld8 c.mem 2159018032 = B.copy := by known h
  have tx : ld8 c.mem 2159026240 = B.text := by known h
  have ks : ld8 c.mem 2159026224 = B.keys := by known h
  have f : B.Fixed B.keys 24 := .inr (.inr (.inl rfl))
  have s : Shelf 2159026432 24 := by unfold Shelf; decide
  refine to_call (m0 := m0) 103 (by decide +kernel) L2 (Looks 2159026432 24 B.keys) (Looks.wants f s) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_102]; apply does; unfold first_102 Code.real; walk [gt, ad, cp, tx, ks]
    exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ((((h.only (l' := L1) (fun q hq => List.mem_append_right _ hq)).put _ _ (by free) (by away)).put _ _ (by free) (by away)))⟩
  · have e := q.gives f s R; exact next c3 ((o.copied e (by free) (by away)).also (ld_of e 8 (by decide)))
theorem b104 {c : Cpu} (h : Old m0 c.mem ((2159026440, B.w8 (B.keys + 8)) :: L2)) (next : ∀ (c' : Cpu), Old m0 c'.mem ([(2159026480, B.w8 (B.text + 48)), (2159026472, B.w8 (B.text + 40)), (2159026440, B.w8 (B.text + 8))] ++ L3) → Begins T (behind 104) c') : Begins T (behind 103) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have ad : ld8 c.mem 2159018000 = B.add := by known h
  have cp : ld8 c.mem 2159018032 = B.copy := by known h
  have tx : ld8 c.mem 2159018072 = B.text := by known h
  have ks : ld8 c.mem 2159026440 = B.w8 (B.keys + 8) := by known h
  have f : B.Fixed B.text 56 := .inr (.inr (.inr (.inl rfl)))
  have s : Shelf 2159026432 56 := by unfold Shelf; decide
  refine to_call (m0 := m0) 104 (by decide +kernel) L3 (Looks 2159026432 56 B.text) (Looks.wants f s) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_103]; apply does; unfold first_103 Code.real; walk [gt, ad, cp, tx, ks]
    refine .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    exact ((h.only (l' := L2) (fun q hq => List.mem_cons_of_mem _ hq)).put _ _ (by free) (by away)).off (x := 2159018048) (n := 8) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) (by free) (by away)
  · have e := q.gives f s R; exact next c3 ((((o.copied e (by free) (by away)).also (ld_of e 8 (by decide))).also (ld_of e 40 (by decide))).also (ld_of e 48 (by decide)))
theorem b119 {c : Cpu} (h : Old m0 c.mem ([(2159026480, B.w8 (B.text + 48)), (2159026472, B.w8 (B.text + 40)), (2159026440, B.w8 (B.text + 8))] ++ L3)) (next : ∀ (c' : Cpu), Old m0 c'.mem L4 → Begins T (behind 119) c') : Begins T (behind 104) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have tx : ld8 c.mem 2159018072 = B.text := by known h
  have t8 : ld8 c.mem 2159026440 = B.w8 (B.text + 8) := by known h
  have t40 : ld8 c.mem 2159026472 = B.w8 (B.text + 40) := by known h
  have t48 : ld8 c.mem 2159026480 = B.w8 (B.text + 48) := by known h
  refine to_call (m0 := m0) 119 (by decide +kernel) L4 (fun c => (c.reg 0 = B.w8 (B.text + 48)) ∧ (c.reg 1 = B.text)) (fun _ q => .clear q.1 q.2) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_104]; apply does; unfold first_104; walk [gt, tx, t8, t40, t48]
    exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ((h.only (l' := L3) (fun q hq => List.mem_append_right _ hq)).put _ _ (by free) (by away)).put _ _ (by free) (by away)⟩
  · exact next c3 (by rw [R.clear q.1 q.2]; exact o)
theorem b120 {c : Cpu} (h : Old m0 c.mem L4) (next : ∀ (c' : Cpu), Old m0 c'.mem L4 → (c'.reg 0 = 0 → ld8 c'.mem 2159018128 = B.room) → A.says 120 c' → Begins T (behind 120) c') : Begins T (behind 119) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have ad : ld8 c.mem 2159018000 = B.add := by known h
  have fn : ld8 c.mem 2159022120 = B.fn 40 := by known h
  refine to_call (m0 := m0) 120 (by decide +kernel) L4 (fun c => (c.reg 0 = B.fn 40) ∧ (c.reg 1 = 1) ∧ (c.reg 2 = 1) ∧ (c.reg 8 = 1024) ∧ (c.reg 9 = UInt64.ofNat (Code.V + 144) + B.add) ∧ (ld8 c.mem (Code.V + 144) = 0x7FFFFFFF)) (fun _ q => .room q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_119]; apply does; unfold first_119 Code.real; walk [gt, ad, fn]
    exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, ld_same _ _ _⟩, h.off (x := 2159018128) (n := 8) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) (by free) (by away)⟩
  · obtain ⟨m3, e⟩ := R.room q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2
    exact next c3 (o.but (x := 2159018128) (n := 8) (fun a ha hb => m3 a (by nums; omega) hb) (by free) (by away) (by away)) e sy
theorem b126 {c : Cpu} (stop : ∀ (n : Nat) (c : Cpu), Broken n c → T (behind n) c) (h : Old m0 c.mem L4) (rm : c.reg 0 = 0 → ld8 c.mem 2159018128 = B.room) (sy : A.says 120 c) (next : ∀ (c' : Cpu), Old m0 c'.mem L5 → Begins T (behind 126) c') : Begins T (behind 120) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have fn : ld8 c.mem 2159022440 = B.fn 360 := by known h
  rcases Classical.em (c.reg 0 = 0) with z | z
  rotate_left
  · refine .now (stop 120 c ⟨.inl ⟨.inl rfl, z⟩, sy, ?_⟩); rw [open_120]; apply does; unfold first_120; walk [z]; exact ⟨by decide +kernel, .now ⟨.inl rfl, by speaks h⟩⟩
  refine to_call (m0 := m0) 126 (by decide +kernel) L5 (fun c => (c.reg 0 = B.fn 360) ∧ (c.reg 1 = B.boss) ∧ (c.reg 2 = 0x200000) ∧ (c.reg 8 = 0)) (fun _ q => .zero q.1 q.2.1 q.2.2.1 q.2.2.2) ?_ fun c2 c3 q o R sy => ?_
  · have rm := rm z; rw [open_120]; apply does; unfold first_120; walk [z, gt, fn, rm]
    exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, h.put _ _ (by free) (by away)⟩
  · exact next c3 (o.but (x := 2155872256) (n := 0) (fun a _ hb => R.zero q.1 q.2.1 q.2.2.1 q.2.2.2 a hb) (by free) (by away) (by away))
theorem b121 {c : Cpu} (h : Old m0 c.mem L5) (next : ∀ (c' : Cpu), Old m0 c'.mem L5 → Begins T (behind 121) c') : Begins T (behind 126) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have ad : ld8 c.mem 2159018000 = B.add := by known h
  have cp : ld8 c.mem 2159018032 = B.copy := by known h
  have bo : ld8 c.mem 2159018096 = B.boss := by known h
  refine to_call (m0 := m0) 121 (by decide +kernel) L5 (fun c => (c.reg 0 = B.copy) ∧ (c.reg 1 = B.boss) ∧ (c.reg 2 = UInt64.ofNat Code.RING + B.add) ∧ (c.reg 8 = UInt64.ofNat Code.RINGLEN)) (fun _ q => .put q.1 q.2.1 q.2.2.1 q.2.2.2) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_126]; apply does; unfold first_126 Code.real; walk [gt, ad, cp, bo]; exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, h⟩
  · exact next c3 (by rw [R.put q.1 q.2.1 q.2.2.1 q.2.2.2]; exact o)
theorem b127 {c : Cpu} (h : Old m0 c.mem L5) (next : ∀ (c' : Cpu), Old m0 c'.mem L5 → Begins T (behind 127) c') : Begins T (behind 121) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have bo : ld8 c.mem 2159018096 = B.boss := by known h
  refine to_call (m0 := m0) 127 (by decide +kernel) L5 (fun c => c.reg 0 = B.boss + 8) (fun _ q => .note q) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_121]; apply does; unfold first_121; walk [gt, bo]; exact .now ⟨rfl, rfl, rfl, rfl, h⟩
  · exact next c3 (by rw [R.note q]; exact o)
/-- the clock is read: `begin` of around.S -/
theorem to_clock {l : List Ins} {c : Cpu} (n : Nat) (hp : isPlace n) (K : List (Nat × UInt64)) (L : Leads (fun l c2 => (l = .jr 14 :: (.lab n :: behind n)) ∧ (c2.reg 14 = B.boss + 16) ∧ (c2.reg 15 = place n) ∧ (Old m0 c2.mem K)) l c)
    (next : ∀ (c' : Cpu), Old m0 c'.mem K → A.says n c' → Begins T (behind n) c') : Begins T l c := by
  refine .code L ?_; rintro l c2 ⟨rfl, g, g', o⟩
  exact .clock g g' hp fun c3 e sy => next c3 (by rw [e]; exact o) sy
theorem b122 {c : Cpu} (h : Old m0 c.mem L5) (next : ∀ (c' : Cpu), Old m0 c'.mem L5 → A.says 122 c' → Begins T (behind 122) c') : Begins T (behind 127) c := by
  have bo : ld8 c.mem 2159018096 = B.boss := by known h
  refine to_clock 122 (by decide +kernel) L5 ?_ next
  rw [open_127]; apply does; unfold first_127; walk [bo]; exact .now ⟨rfl, rfl, rfl, h⟩
theorem b123 {c : Cpu} (sy : A.says 122 c) (stop : ∀ (n : Nat) (c : Cpu), Broken n c → T (behind n) c) (h : Old m0 c.mem L5) (next : ∀ (c' : Cpu), Old m0 c'.mem L5 → A.says 123 c' → Begins T (behind 123) c') : Begins T (behind 122) c := by
  have gt : ld8 c.mem 2159018016 = B.gate := by known h
  have fn : ld8 c.mem 2159022328 = B.fn 248 := by known h
  rcases Classical.em (c.reg 0 = 0) with z | z
  · refine .now (stop 122 c ⟨.inr (.inl ⟨.inl rfl, z⟩), sy, ?_⟩); rw [open_122]; apply does; unfold first_122; walk [z]; exact ⟨by decide +kernel, .now ⟨.inl rfl, by speaks h⟩⟩
  refine to_call (m0 := m0) 123 (by decide +kernel) L5 (fun c => (c.reg 0 = B.fn 248) ∧ (c.reg 1 = 50000)) (fun _ q => .stall q.1 q.2) ?_ fun c2 c3 q o R sy => ?_
  · rw [open_122]; apply does; unfold first_122; walk [z, gt, fn]
    exact .now ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, h.off (x := 2159018136) (n := 8) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)) (by free) (by away)⟩
  · exact next c3 (by rw [R.stall q.1 q.2]; exact o) sy
theorem b124 {c : Cpu} (sy : A.says 123 c) (stop : ∀ (n : Nat) (c : Cpu), Broken n c → T (behind n) c) (h : Old m0 c.mem L5) (next : ∀ (c' : Cpu), Old m0 c'.mem L5 → A.says 124 c' → Begins T (behind 124) c') : Begins T (behind 123) c := by
  have bo : ld8 c.mem 2159018096 = B.boss := by known h
  rcases Classical.em (c.reg 0 = 0) with z | z
  · refine to_clock 124 (by decide +kernel) L5 ?_ next
    rw [open_123]; apply does; unfold first_123; walk [z, bo]; exact .now ⟨rfl, rfl, rfl, h⟩
  · refine .now (stop 123 c ⟨.inl ⟨.inr (.inl rfl), z⟩, sy, ?_⟩); rw [open_123]; apply does; unfold first_123; walk [z]; exact ⟨by decide +kernel, .now ⟨.inl rfl, by speaks h⟩⟩
end Sand
