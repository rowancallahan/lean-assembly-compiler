-- SPDX-License-Identifier: GPL-2.0-only
import BaseCode
import Base
/-! # The machine on which start/base.lean runs, in short
Registers, the memory of the window, the code still to come. That Kraken's model of x86-64 does the same with the bytes is another file, code/Bytes.lean.
Two things are one step here: a program of nano, and a call of the firmware through the gate. What they give is a parameter, and what is wanted of the firmware is `Reply`. -/
namespace Asm
open Code Base
/-- all code of the base -/
@[irreducible] def prog : List Ins := start ++ Code.base
def isLab (n : Nat) : Ins → Bool | .lab m => m == n | _ => false
/-- the code behind label `n` -/
def after (n : Nat) : List Ins → List Ins | [] => [] | i :: l => if isLab n i then l else after n l
@[irreducible] def behind (n : Nat) : List Ins := after n prog
/-- the address of label `n` -/
@[irreducible] def place (n : Nat) : UInt64 := UInt64.ofNat (((labels (places START prog)).lookup n).getD 0)
@[irreducible] def isPlace (n : Nat) : Prop := ((labels (places START prog)).lookup n).isSome

/-- registers by their numbers; what was compared last, if nothing has changed the flags since; the memory by address -/
structure Cpu where
  reg : Nat → UInt64
  cmp : Option (UInt64 × UInt64)
  mem : Mem
def Cpu.set (c : Cpu) (r : Nat) (v : UInt64) : Cpu := { c with reg := fun i => if i = r then v else c.reg i, cmp := none }
def Cpu.put (c : Cpu) (a : Nat) (l : List UInt8) : Cpu := { c with mem := write c.mem a l, cmp := none }
/-- 8 bytes of the memory as a number, the low one first -/
def ld8 (m : Mem) (a : Nat) : UInt64 := UInt64.ofNat (nat8 (slice m a 8))
/-- a displacement: 4 bytes, with a sign -/
def off (n : Nat) : UInt64 := if n < 2147483648 then UInt64.ofNat n else UInt64.ofNat n - 4294967296
def Cpu.addr (c : Cpu) (b n : Nat) : Nat := (c.reg b + off n).toNat
def LIMIT : Nat := 0x84000000
def canRead (a n : Nat) : Prop := (TABLE ≤ a ∧ a + n ≤ FONTS + 0x11000) ∨ (Code.W ≤ a ∧ a + n ≤ LIMIT)
/-- it writes nowhere else -/
def canWrite (a n : Nat) : Prop := Code.W ≤ a ∧ a + n ≤ LIMIT
instance (a n) : Decidable (canRead a n) := inferInstanceAs (Decidable (_ ∨ _))
instance (a n) : Decidable (canWrite a n) := inferInstanceAs (Decidable (_ ∧ _))
def holds (k : Nat) (a b : UInt64) : Prop := if k = 2 then a < b else if k = 3 then b ≤ a else if k = 4 then a = b else a ≠ b
instance (k a b) : Decidable (holds k a b) := by unfold holds; infer_instance

/-- how a piece of code ends: at a label; at a jump to the address in a register, with the code behind it; it goes on with what follows; or it does what it must not -/
inductive Out where | goes (n : Nat) (c : Cpu) | far (r : Nat) (l : List Ins) (c : Cpu) | through (c : Cpu) | bad
def exec : List Ins → Cpu → Out
  | [], c => .through c
  | i :: l, c => match i with
    | .add d s => exec l (c.set d (c.reg d + c.reg s))
    | .or d s => exec l (c.set d (c.reg d ||| c.reg s))
    | .and d s => exec l (c.set d (c.reg d &&& c.reg s))
    | .sub d s => exec l (c.set d (c.reg d - c.reg s))
    | .mov d s => exec l (c.set d (c.reg s))
    | .mul d s => exec l (c.set d (c.reg d * c.reg s))
    | .shl d n => exec l (c.set d (c.reg d <<< UInt64.ofNat n))
    | .shr d n => exec l (c.set d (c.reg d >>> UInt64.ofNat n))
    | .num d n => exec l (c.set d (UInt64.ofNat n))
    | .adr d n => exec l (c.set d (place n))
    | .lea d b n => exec l (c.set d (c.reg b + off n))
    | .cmp d s => exec l { c with cmp := some (c.reg d, c.reg s) }
    | .cmpi d n => exec l { c with cmp := some (c.reg d, off n) }
    | .ld d b n => if canRead (c.addr b n) 8 then exec l (c.set d (ld8 c.mem (c.addr b n))) else .bad
    | .ldb d b n => if canRead (c.addr b n) 1 then exec l (c.set d (c.mem (c.addr b n)).toUInt64) else .bad
    | .st b n s => if canWrite (c.addr b n) 8 then exec l (c.put (c.addr b n) (word (c.reg s))) else .bad
    | .stb b n s => if canWrite (c.addr b n) 1 then exec l (c.put (c.addr b n) [(c.reg s).toUInt8]) else .bad
    | .jcc k n => match c.cmp with | some (a, b) => if holds k a b then .goes n c else exec l c | none => .bad
    | .jmp n => .goes n c
    | .jr r => .far r l c
    | .lab _ => exec l c
    | .even => .bad
/-! ## The firmware, and what is wanted of it -/
/-- **what the firmware has**: `add` leads from an address here to the real one; the address of the gate, of its two tables, of its CopyMem; its own memory; what a device gives from a sector on, so many bytes, or that it fails; the keys, the first one first: 4 bytes, or an error; the list of the devices, how many, and each one; the screen -/
structure Firm where
  (add gate boot system copy list gop : UInt64)
  byte : UInt64 → UInt8
  read : Nat → Nat → Nat → Option (List UInt8)
  key : Nat → Option UInt64
  devs : Nat
  block : Nat → UInt64
  /-- for `always_waits` only: the three questions of the start, which disks, what one of them can do, which screen, are answered without an error (the last clause of `Reply`) -/
  able : Prop
namespace Firm
variable (F : Firm)
def rd (p : UInt64) (n : Nat) : List UInt8 := (List.range n).map fun i => F.byte (p + UInt64.ofNat i)
def w8 (p : UInt64) : UInt64 := UInt64.ofNat (nat8 (F.rd p 8))
def w4 (p : UInt64) : Nat := nat4 (F.rd p 4) 0
def real (a : Nat) : UInt64 := UInt64.ofNat a + F.add
/-- a function by its place in the table of the boot services, UEFI 2.10, 4.4 -/
def fn (k : UInt64) : UInt64 := F.w8 (F.boot + k)
def input : UInt64 := F.w8 (F.system + 48)
def output : UInt64 := F.w8 (F.system + 64)
def media (i : Nat) : UInt64 := F.w8 (F.block i + 8)
def reads (i : Nat) : UInt64 := F.w8 (F.block i + 24)
def mode : UInt64 := F.w8 (F.gop + 24)
def info : UInt64 := F.w8 (F.mode + 8)
def screen : UInt64 := F.w8 (F.mode + 24)
def high : Nat := F.w4 (F.info + 8)
def step : Nat := F.w4 (F.info + 32)
/-- the pieces of its memory that are read here. They stay as they are -/
def Fixed (p : UInt64) (n : Nat) : Prop :=
  (p, n) ∈ [(F.boot, 384), (F.system, 104), (F.input, 24), (F.output, 16), (F.list, 8 * F.devs), (F.gop, 32), (F.mode, 40), (F.info, 40)] ∨ ∃ i < F.devs, (p, n) = (F.block i, 32) ∨ (p, n) = (F.media i, 32)
end Firm
/-- `m'` is `m`, but perhaps for `n` bytes from `a` on -/
def But (m m' : Mem) (a n : Nat) : Prop := ∀ i, i < a ∨ a + n ≤ i → m' i = m i
abbrev Screen := Nat → UInt8
/-- the names of the two protocols, UEFI 2.10, 13.9 and 12.9: EFI_BLOCK_IO_PROTOCOL_GUID and EFI_GRAPHICS_OUTPUT_PROTOCOL_GUID -/
def BLOCK_IO : List UInt8 := [0x21, 0x5b, 0x4e, 0x96, 0x59, 0x64, 0xd2, 0x11, 0x8e, 0x39, 0, 0xa0, 0xc9, 0x69, 0x72, 0x3b]
def GRAPHICS_OUTPUT : List UInt8 := [0xde, 0xa9, 0x42, 0x90, 0xdc, 0x23, 0x38, 0x4a, 0x96, 0xfb, 0x7a, 0xde, 0xd0, 0x80, 0x51, 0x6a]
/-- **what the base may ask the firmware for**: the conditions of `Reply` below, one case for each function, and the word STOP. Of the functions for a disk only ReadBlocks is there -/
inductive Asks (F : Firm) (c : Cpu) : Prop
  | look (a n) : c.reg 0 = F.copy → c.reg 1 = F.real a → c.reg 8 = UInt64.ofNat n → F.Fixed (c.reg 2) n → canWrite a n → Asks F c
  | draw (x a n) : c.reg 0 = F.copy → c.reg 1 = F.screen + UInt64.ofNat x → c.reg 2 = F.real a → c.reg 8 = UInt64.ofNat n → canWrite a n → x + n ≤ F.high * (4 * F.step) → Asks F c
  | dog : c.reg 0 = F.fn 256 → c.reg 1 = 0 → c.reg 2 = 0 → c.reg 8 = 0 → c.reg 9 = 0 → Asks F c
  | devs (a b) : c.reg 0 = F.fn 312 → c.reg 1 = 2 → c.reg 2 = F.real BLOCKS → slice c.mem BLOCKS 16 = BLOCK_IO → c.reg 8 = 0 → c.reg 9 = F.real a → c.reg 10 = F.real b → canWrite a 8 → b = a + 8 → canWrite b 8 → Asks F c
  | open' (i a) : c.reg 0 = F.fn 152 → i < F.devs → c.reg 1 = F.w8 (F.list + UInt64.ofNat (8 * i)) → c.reg 2 = F.real BLOCKS → slice c.mem BLOCKS 16 = BLOCK_IO → c.reg 8 = F.real a → canWrite a 8 → Asks F c
  | shows (a) : c.reg 0 = F.fn 320 → c.reg 1 = F.real GRAPHICS → slice c.mem GRAPHICS 16 = GRAPHICS_OUTPUT → c.reg 2 = 0 → c.reg 8 = F.real a → canWrite a 8 → Asks F c
  | read (i n a) : i < F.devs → c.reg 0 = F.reads i → c.reg 1 = F.block i → (c.reg 2).toNat = F.w4 (F.media i) → c.reg 9 = UInt64.ofNat n → n ≤ 65536 → c.reg 10 = F.real a → canWrite a n → Asks F c
  | wait (a b) : c.reg 0 = F.fn 96 → c.reg 1 = 1 → c.reg 2 = F.real a → canRead a 8 → ld8 c.mem a = F.w8 (F.input + 16) → c.reg 8 = F.real b → canWrite b 8 → Asks F c
  | key (a) : c.reg 0 = F.w8 (F.input + 8) → c.reg 1 = F.input → c.reg 2 = F.real a → canWrite a 4 → Asks F c
  | say : c.reg 0 = F.w8 (F.output + 8) → c.reg 1 = F.output → c.reg 2 = F.real WORD → Asks F c
/-- **the contract of the gate and the firmware.** The gate was called with registers and memory `c`, the screen `s`, after `k` waits for a key; it comes back with `c'` and `s'`. Nothing is said of the other registers -/
structure Reply (F : Firm) (c : Cpu) (s : Screen) (k : Nat) (c' : Cpu) (s' : Screen) : Prop where
  /-- CopyMem, from its own memory into ours -/
  look : ∀ a n, c.reg 0 = F.copy → c.reg 1 = F.real a → c.reg 8 = UInt64.ofNat n → F.Fixed (c.reg 2) n → canWrite a n → c'.mem = write c.mem a (F.rd (c.reg 2) n) ∧ s' = s
  /-- CopyMem, from our memory to the screen: `x` counts the screen's bytes -/
  draw : ∀ x a n, c.reg 0 = F.copy → c.reg 1 = F.screen + UInt64.ofNat x → c.reg 2 = F.real a → c.reg 8 = UInt64.ofNat n → canWrite a n → x + n ≤ F.high * (4 * F.step) → c'.mem = c.mem ∧ s' = write s x (slice c.mem a n)
  /-- SetWatchdogTimer -/
  dog : c.reg 0 = F.fn 256 → c.reg 1 = 0 → c.reg 2 = 0 → c.reg 8 = 0 → c.reg 9 = 0 → c'.mem = c.mem ∧ s' = s
  /-- LocateHandleBuffer: all devices that are disks, or parts of one -/
  devs : ∀ a b, c.reg 0 = F.fn 312 → c.reg 1 = 2 → c.reg 2 = F.real BLOCKS → slice c.mem BLOCKS 16 = BLOCK_IO → c.reg 8 = 0 → c.reg 9 = F.real a → c.reg 10 = F.real b → canWrite a 8 → b = a + 8 → canWrite b 8 →
    But c.mem c'.mem a 16 ∧ s' = s ∧ (c'.reg 0 = 0 → ld8 c'.mem a = UInt64.ofNat F.devs ∧ F.devs < 2 ^ 64 ∧ ld8 c'.mem b = F.list)
  /-- HandleProtocol: what device `i` can do -/
  open' : ∀ i a, c.reg 0 = F.fn 152 → i < F.devs → c.reg 1 = F.w8 (F.list + UInt64.ofNat (8 * i)) → c.reg 2 = F.real BLOCKS → slice c.mem BLOCKS 16 = BLOCK_IO → c.reg 8 = F.real a → canWrite a 8 → But c.mem c'.mem a 8 ∧ s' = s ∧ (c'.reg 0 = 0 → ld8 c'.mem a = F.block i)
  /-- LocateProtocol: the screen -/
  shows : ∀ a, c.reg 0 = F.fn 320 → c.reg 1 = F.real GRAPHICS → slice c.mem GRAPHICS 16 = GRAPHICS_OUTPUT → c.reg 2 = 0 → c.reg 8 = F.real a → canWrite a 8 → But c.mem c'.mem a 8 ∧ s' = s ∧ (c'.reg 0 = 0 → ld8 c'.mem a = F.gop)
  /-- ReadBlocks: it gives the bytes, or fails; then what lies in the place for them is not known -/
  read : ∀ i n a, i < F.devs → c.reg 0 = F.reads i → c.reg 1 = F.block i → (c.reg 2).toNat = F.w4 (F.media i) → c.reg 9 = UInt64.ofNat n → n ≤ 65536 → c.reg 10 = F.real a → canWrite a n → But c.mem c'.mem a n ∧ s' = s ∧
    match F.read i (c.reg 8).toNat n with | none => c'.reg 0 ≠ 0 | some l => c'.reg 0 = 0 ∧ l.length = n ∧ slice c'.mem a n = l
  /-- WaitForEvent, on one event -/
  wait : ∀ a b, c.reg 0 = F.fn 96 → c.reg 1 = 1 → c.reg 2 = F.real a → canRead a 8 → ld8 c.mem a = F.w8 (F.input + 16) → c.reg 8 = F.real b → canWrite b 8 → But c.mem c'.mem b 8 ∧ s' = s
  /-- ReadKeyStroke -/
  key : ∀ a, c.reg 0 = F.w8 (F.input + 8) → c.reg 1 = F.input → c.reg 2 = F.real a → canWrite a 4 → But c.mem c'.mem a 4 ∧ s' = s ∧
    match F.key (k - 1) with | none => c'.reg 0 ≠ 0 | some x => c'.reg 0 = 0 ∧ (slice c'.mem a 4) = four x
  /-- a firmware that is `able`: LocateHandleBuffer, HandleProtocol and LocateProtocol, asked as the base asks, say no error -/
  able : F.able → Asks F c → c.reg 0 = F.fn 312 ∨ c.reg 0 = F.fn 152 ∨ c.reg 0 = F.fn 320 → c'.reg 0 = 0
/-- the functions of the firmware are different ones, as far as it matters: none of the others is WaitForEvent -/
def Firm.Apart (F : Firm) : Prop := F.fn 96 ∉ [F.copy, F.fn 256, F.fn 312, F.fn 152, F.fn 320, F.w8 (F.input + 8), F.w8 (F.output + 8)] ∧ ∀ i < F.devs, F.fn 96 ≠ F.reads i

/-! ## The programs -/
/-- what each program gives for an input, or that it gives up; and where it lies -/
structure Progs where
  sem : Nat → List UInt8 → Option (List UInt8)
  at' : Nat → UInt64
/-- what a program's answer does: its bytes from `o` on, its length and a status; or nothing, and another status -/
def Gave (x : Option (List UInt8)) (o : Nat) (m : Mem) (c' : Cpu) : Prop := match x with
  | some l => l.length ≤ 2097152 ∧ c'.mem = write m o l ∧ c'.reg 7 = (if l = [] then 1 else 0) ∧ c'.reg 6 = UInt64.ofNat l.length
  | none => c'.mem = m ∧ (c'.reg 7 = 0xFFFFFFFFFFFFFFFF ∨ c'.reg 7 = 0xFFFFFFFFFFFFFFFE)
/-- program `k` was started with `c`, on `n` bytes, and is back with `c'` -/
def Ran (P : Progs) (k n o : Nat) (c c' : Cpu) : Prop := Gave (P.sem k (slice c.mem Code.W n)) o c.mem c'

/-! ## A run -/
/-- the code to come, registers and memory, the screen, and the screen as it was at each wait for a key, the newest first -/
structure World where
  code : List Ins
  cpu : Cpu
  screen : Screen
  seen : List Screen
/-- **from `w` on, whatever the firmware answers, the machine comes to a state in `Q`**, never to something that it must not do; and each time that it waits for a key on the way, `Good` is so of what was seen -/
inductive Leads (F : Firm) (P : Progs) (Good : List Screen → Prop) (Q : World → Prop) : World → Prop
  | here {w} : Q w → Leads F P Good Q w
  | through {l rest c c' s t} : exec l c = .through c' → Leads F P Good Q ⟨rest, c', s, t⟩ → Leads F P Good Q ⟨l ++ rest, c, s, t⟩
  | goes {l rest c c' s t n} : exec l c = .goes n c' → isPlace n → Leads F P Good Q ⟨behind n, c', s, t⟩ → Leads F P Good Q ⟨l ++ rest, c, s, t⟩
  | far {l l' rest c c' s t r} : exec l c = .far r l' c' → Leads F P Good Q ⟨.jr r :: (l' ++ rest), c', s, t⟩ → Leads F P Good Q ⟨l ++ rest, c, s, t⟩
  | back {l c s t r n} : c.reg r = place n → isPlace n → Leads F P Good Q ⟨behind n, c, s, t⟩ → Leads F P Good Q ⟨.jr r :: l, c, s, t⟩
  | gate {l c s t r n} : c.reg r = F.gate → c.reg 15 = place n → isPlace n → (c.reg 0 = F.fn 96 → Good (s :: t)) → Asks F c →
      (∀ c' s', Reply F c s (if c.reg 0 = F.fn 96 then s :: t else t).length c' s' → Leads F P Good Q ⟨behind n, c', s', if c.reg 0 = F.fn 96 then s :: t else t⟩) → Leads F P Good Q ⟨.jr r :: l, c, s, t⟩
  | run {l c s t r n o k} : k < MANY → c.reg r = P.at' k → n ≤ 1048576 → c.reg 7 = UInt64.ofNat Code.W → c.reg 6 = UInt64.ofNat n → c.reg 2 = UInt64.ofNat WORK → c.reg 4 = UInt64.ofNat TOP → c.reg 8 = UInt64.ofNat o →
      o = Code.W + 0x200000 ∨ o = REC → c.reg 15 = place Code.back → (∀ c', Ran P k n o c c' → Leads F P Good Q ⟨behind Code.back, c', s, t⟩) → Leads F P Good Q ⟨.jr r :: l, c, s, t⟩
end Asm
