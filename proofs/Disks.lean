-- SPDX-License-Identifier: GPL-2.0-only
import Called
/-! # The records that read and write a block: 4, 15 and 6
What the machine code of sandbox/base.lean does around the firmware's `ReadBlocks` and `WriteBlocks`: which disk, which block, where to, and what comes of the answer. Assumed is `Reply`: what the firmware's function does when it is called like this, through the gate of start/entry.S. -/
namespace Sand
open Asm Base
open _root_.Code (Ins below atLeast equal unequal)
/-- block by block, what lies on each disk. A disk is a whole one (`Firm.whole`). The firmware also has a handle for each partition, whose blocks are blocks of a whole disk under another number; the base never reads or writes with such a handle, and here an empty list stands for its blocks -/
abbrev Disks := Nat → Nat → List UInt8
/-! `Mem` is our memory, from 0x80000000 to 0xA0000000 (`canRead`, `canWrite`); what a `Mem` holds at other addresses means nothing, but for one place: from Code.W + `Sys.BOS` + 0x8000 on lie the segments, the task state and the gates in BOSS, 0x2000 bytes, as in proofs/Rounds.lean. The firmware's own memory is not in the model. -/
/-- **the firmware, as the base has found it at the start**: the gate; `add` leads from an address here to the real one; how many disks there are, and for each: its protocol, its number (MediaId) and its two functions; `copy`: CopyMem, `handle`: HandleProtocol -/
class Firm where
  (gate add copy handle : UInt64)
  /-- the keyboard: its protocol, ReadKeyStroke; WaitForEvent; Stall, which lets time pass; the text on the screen: its protocol, OutputString, SetAttribute -/
  (keys stroke wait stall text say colour : UInt64)
  /-- where around.S lies for the firmware -/
  boss : UInt64
  /-- 2 MiB below 2 GiB, so outside of the window -/
  low : boss.toNat + 0x200000 ≤ 0x80000000
  /-- what around.S and ring 3 make of the memory of `sys`, with the context at `a` and the page tables at `b`; here nothing is said of it. In code/Crossing.lean it is `Crossed` -/
  ring : Nat → Nat → Sys.Mem → Sys.Mem → Prop
  disks : Nat
  (this id read write : Nat → UInt64)
  /-- the first 8 bytes of what the firmware has said about disk `i` at the start (EFI_BLOCK_IO_MEDIA): its number, 4 bytes, then: can it be taken out, is it there, is it a partition, is it read only -/
  about : Nat → UInt64
/-- not a partition -/
def Firm.whole (F : Firm) (i : Nat) : Prop := (F.about i <<< 8) >>> 56 = 0
/-- these numbers stand where the base has written them -/
structure Home [F : Firm] (m : Mem) : Prop where
  add : ld8 m (Code.V + 16) = F.add
  gate : ld8 m (Code.V + 32) = F.gate
  copy : ld8 m (Code.V + 48) = F.copy
  handle : ld8 m (Code.V + 4248) = F.handle
  boss : ld8 m (Code.V + 112) = F.boss
  keys : ld8 m (Code.V + 72) = F.keys
  stroke : ld8 m (Code.V + 56) = F.stroke
  wait : ld8 m (Code.V + 4192) = F.wait
  stall : ld8 m (Code.V + 4344) = F.stall
  text : ld8 m (Code.V + 88) = F.text
  say : ld8 m (Code.V + 80) = F.say
  colour : ld8 m (Code.V + 120) = F.colour
  many : ld8 m (Code.V + 136) = UInt64.ofNat F.disks
  few : F.disks ≤ 600
  dev : ∀ (i : Nat), i < F.disks → (ld8 m (Code.DEV + 64 * i) = F.this i) ∧ (ld8 m (Code.DEV + 64 * i + 8) = F.id i) ∧ (ld8 m (Code.DEV + 64 * i + 16) = F.read i) ∧ (ld8 m (Code.DEV + 64 * i + 24) = F.write i) ∧ (ld8 m (Code.DEV + 64 * i + 40) = F.about i)
/-- what the piece needs that writes STOP: what leads to a real address, the gate, the screen and its function for text -/
structure Speaks [F : Firm] (m : Mem) : Prop where
  add : ld8 m (Code.V + 16) = F.add
  gate : ld8 m (Code.V + 32) = F.gate
  text : ld8 m (Code.V + 88) = F.text
  say : ld8 m (Code.V + 80) = F.say
theorem Home.speaks [F : Firm] {m : Mem} (h : Home m) : Speaks m := ⟨h.add, h.gate, h.text, h.say⟩
/-- the machine stops: STOP, or STOP with a word about the disk (`dead`); after it comes an endless loop (proofs/Stops.lean) -/
def Over [F : Firm] (l : List Ins) (c : Cpu) : Prop := ((l = behind Code.stop) ∨ (l = behind Code.dead)) ∧ (Speaks c.mem)
/-- a function of disk `i` is called with block `q`, 512 bytes, and the base's own buffer (UEFI 2.10, 13.9: This, MediaId, LBA, BufferSize, Buffer). It is a whole disk, and what HandleProtocol has said just now, at V + 12288, is the same as at the start: so **here it is assumed that a disk whose handle still leads to the same place, and which takes its old number, is still the same disk** -/
def Calls [F : Firm] (i : Nat) (q : UInt64) (c : Cpu) : Prop := (F.whole i) ∧ (ld8 c.mem (Code.V + 12288) = F.this i) ∧ (i < F.disks) ∧ (c.reg 1 = F.this i) ∧ (c.reg 2 = F.id i) ∧ (c.reg 8 = q) ∧ (c.reg 9 = 512) ∧ (c.reg 10 = UInt64.ofNat Code.BUF + F.add)
/-- **the calls of record 14** (UEFI 2.10, 10.2, 13.9, 13.14, 14.7, 17.2; PI 1.8, DiskInfo), by the label behind each; and which pieces `(x, n)`, `n` bytes at V + 12288 + x, it may write: where the call says that an answer is to go -/
def Sites : List (Nat × List (Nat × Nat)) :=
  [(241, [(0, 8)]), (242, [(0, 8)]), (243, [(64, 48)]), (217, []),
   (244, [(24, 16)]), (245, [(1024, 512), (40, 8)]), (246, [(0, 8)]), (247, [(48, 8), (8, 8)]), (248, [(0, 8)]), (249, [(128, 16)]), (251, [(256, 256)]),
   (252, [(0, 8)]), (253, [(128, 40)]), (254, [(256, 256)]),
   (255, [(0, 8)]), (256, [(128, 104)]), (257, [(896, 16)]), (259, [(928, 16)]), (263, [(704, 16)]), (264, [(384, 128), (704, 16)])]
/-- it is a call of record 14 -/
def Flushing (c : Cpu) : Prop := ∃ q ∈ Sites, c.reg 15 = place q.1
theorem not_flushing {c : Cpu} {n : Nat} (h : c.reg 15 = place n) (no : ∀ q ∈ Sites, place n ≠ place q.1) : ¬ Flushing c := fun ⟨q, hq, e⟩ => no q hq (h.symm.trans e)
/-- the command that the three calls which pass one to the disk give it: FLUSH CACHE or FLUSH CACHE EXT; SYNCHRONIZE CACHE; the same, in what goes over USB -/
def Command (n : Nat) (m : Mem) : Prop := (n = 251 → m (Code.V + 12802) = 0xE7 ∨ m (Code.V + 12802) = 0xEA) ∧ (n = 254 → m (Code.V + 12800) = 0x35) ∧ (n = 263 → m (Code.V + 12815) = 0x35)
/-- `n` bytes at `x`, a place among the copies of what the firmware has (from number 12288 / 8 of the base on) -/
def Room (x n : Nat) : Prop := (Code.V + 12288 ≤ x) ∧ (x + n ≤ Code.V + 13824)
/-- the firmware's answer to the question for disk `i`: yes, and it is where it was -/
def Found [F : Firm] (i : Nat) (c : Cpu) : Prop := (c.reg 0 = 0) ∧ (ld8 c.mem (Code.V + 12288) = F.this i)
/-- **what has gone wrong so far**: `sick`: an order to read or write a block has failed, or the disk is in the old IDE mode; `gone i`: disk `i` was not there any more, or another one in its place. And `press k`: the firmware has reported the key `k`, its letter only; `key k`: all 4 bytes, where record 12 asks. `rest`: it was told to let 50 ms pass, and has come back -/
class Hist where
  sick : Prop
  gone : Nat → Prop
  press : Nat → Prop
  key : Nat → Prop
  rest : Prop
/-- time goes on: what has gone wrong, has gone wrong -/
def Hist.le (Z Z' : Hist) : Prop := (Z.sick → Z'.sick) ∧ (∀ (i : Nat), Z.gone i → Z'.gone i) ∧ (∀ (k : Nat), Z.press k → Z'.press k) ∧ (∀ (k : Nat), Z.key k → Z'.key k) ∧ (Z.rest → Z'.rest)
/-- if nothing is said: anything may have gone wrong -/
@[reducible] def anything : Hist := ⟨True, fun _ => True, fun _ => True, fun _ => True, True⟩
instance (priority := low) : Hist := anything
theorem Hist.le_any (Z : Hist) : Z.le anything := ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩
/-- the letter that ReadKeyStroke has left (UEFI 2.10, 12.3): behind two bytes for keys without a letter, two with the letter; 0 if it did not say 0, for then there was no key -/
def letterOf (c : Cpu) : Nat := if c.reg 0 = 0 then (c.mem (Code.V + 106)).toNat + 256 * (c.mem (Code.V + 107)).toNat else 0
/-- all 4 bytes that it has left: the number of a key without a letter, and 65536 times the letter; 0 if it did not say 0 -/
def strokeOf (c : Cpu) : Nat := if c.reg 0 = 0 then (c.mem (Code.V + 104)).toNat + 256 * (c.mem (Code.V + 105)).toNat + 65536 * ((c.mem (Code.V + 106)).toNat + 256 * (c.mem (Code.V + 107)).toNat) else 0
/-- `Z`: what has gone wrong, this answer included. **What the firmware does then**: it reads: no disk changes, and nothing of our memory but the buffer; if it says 0, there lies the block; if not, anything -/
structure Reply [F : Firm] [Z : Hist] (d : Disks) (c : Cpu) (d' : Disks) (c' : Cpu) : Prop where
  read : ∀ (i : Nat) (q : UInt64), Calls i q c → c.reg 0 = F.read i → (d' = d) ∧ (∀ (a : Nat), (a < Code.BUF ∨ Code.BUF + 512 ≤ a) → c'.mem a = c.mem a) ∧ (c'.reg 0 = 0 → ∀ (j : Nat), j < 512 → c'.mem (Code.BUF + j) = (d i q.toNat).getD j 0)
  /-- it writes: no other block changes, on no disk, and nothing of our memory, whatever it says; if it says 0, the block is what lies in the buffer; and a block keeps its 512 bytes: what a disk has after an error may be other bytes, not more or fewer -/
  write : ∀ (i : Nat) (q : UInt64), Calls i q c → c.reg 0 = F.write i → (c'.mem = c.mem) ∧ (∀ (e b : Nat), (e ≠ i ∨ b ≠ q.toNat) → d' e b = d e b) ∧ (c'.reg 0 = 0 → d' i q.toNat = slice c.mem Code.BUF 512) ∧ (∀ (e b : Nat), (d e b).length = 512 → (d' e b).length = 512)
  /-- HandleProtocol gives the place of a protocol, 8 bytes; which, is not said -/
  handle : ∀ (x : Nat), c.reg 0 = F.handle → c.reg 8 = UInt64.ofNat x + F.add → Room x 8 → (d' = d) ∧ (∀ (a : Nat), (a < x ∨ x + 8 ≤ a) → c'.mem a = c.mem a)
  /-- CopyMem, to our memory; what comes is not said -/
  copy : ∀ (x n : Nat), c.reg 0 = F.copy → c.reg 1 = UInt64.ofNat x + F.add → c.reg 8 = UInt64.ofNat n → Room x n → (d' = d) ∧ (∀ (a : Nat), (a < x ∨ x + n ≤ a) → c'.mem a = c.mem a)
  /-- CopyMem, from the memory of `sys` to BOSS. What it brings is said for the other records only: in record 14 the firmware names functions, and nothing says that none of them is CopyMem -/
  give : ∀ (a b n : Nat), c.reg 0 = F.copy → c.reg 1 = F.boss + UInt64.ofNat b → c.reg 2 = UInt64.ofNat (Code.W + a) + F.add → c.reg 8 = UInt64.ofNat n → a + n ≤ 0x12000000 → 0x8000 ≤ b → b + n ≤ 0xA000 →
    (d' = d) ∧ (¬ Flushing c → c'.mem = Base.write c.mem (Code.W + Sys.BOS + b) (slice c.mem (Code.W + a) n))
  /-- WaitForEvent: the number of the event, 8 bytes; ReadKeyStroke: a key, 4 bytes; which, is not said -/
  wait : c.reg 0 = F.wait → c.reg 8 = UInt64.ofNat (Code.V + 96) + F.add → (d' = d) ∧ (∀ (a : Nat), (a < Code.V + 96 ∨ Code.V + 104 ≤ a) → c'.mem a = c.mem a)
  stroke : c.reg 0 = F.stroke → c.reg 1 = F.keys → c.reg 2 = UInt64.ofNat (Code.V + 104) + F.add → (d' = d) ∧ (∀ (a : Nat), (a < Code.V + 104 ∨ Code.V + 108 ≤ a) → c'.mem a = c.mem a)
  /-- Stall with 50 ms, as the base asks for them: time passes; how much, is not said -/
  stall : c.reg 0 = F.stall → c.reg 1 = 50000 → (d' = d) ∧ (c'.mem = c.mem)
  /-- OutputString and SetAttribute change the screen, of which nothing is said here -/
  say : c.reg 0 = F.say → c.reg 1 = F.text → (d' = d) ∧ (c'.mem = c.mem)
  colour : c.reg 0 = F.colour → c.reg 1 = F.text → (d' = d) ∧ (c'.mem = c.mem)
  /-- a call of record 14 changes no block and writes only its pieces -/
  flush : ∀ (n : Nat) (l : List (Nat × Nat)), (n, l) ∈ Sites → c.reg 15 = place n → Command n c.mem → (d' = d) ∧ (∀ (a : Nat), (∀ q ∈ l, a < Code.V + 12288 + q.1 ∨ Code.V + 12288 + q.1 + q.2 ≤ a) → c'.mem a = c.mem a)
  /-- `int n; ret` of around.S, called as a function: the firmware's handler for interrupt `n` leaves our memory and the disks alone -/
  forward : ∀ (n : Nat), n < 256 → c.reg 0 = F.boss + UInt64.ofNat (4 * n) + 0x5800 → (d' = d) ∧ (c'.mem = c.mem)
  /-- an error has a reason: the answer to a read or a write is not 0. That a call of record 14 may be one to these functions is not said -/
  sick : ¬ Flushing c → ∀ (i : Nat) (q : UInt64), Calls i q c → (c.reg 0 = F.read i ∨ c.reg 0 = F.write i) → c'.reg 0 ≠ 0 → Z.sick
  /-- the name of the disk's kind has come: it is the old IDE mode -/
  old : c.reg 15 = place 236 → ld8 c'.mem (Code.V + 12352) = UInt64.ofNat Code.OLD → Z.sick
  /-- before a read or a write the firmware was asked for disk `i`: it does not say 0, or it names another place -/
  gone : ∀ (i : UInt64), (c.reg 15 = place 267 ∨ c.reg 15 = place 268) → ld8 c.mem (Code.V + 184) = i → ¬ Found i.toNat c' → Z.gone i.toNat
  /-- the firmware was asked for a key -/
  press : c.reg 15 = place 211 → Z.press (letterOf c')
  /-- and at record 12 -/
  key : c.reg 15 = place 270 → Z.key (strokeOf c')
  /-- 50 ms, as ordered -/
  rest : c.reg 0 = F.stall → c.reg 1 = 50000 → Z.rest
/-- which blocks the firmware may be asked for, and told to write, in the piece of the run that is looked at: disk, block. All of them, if nothing is said; proofs/Kin.lean says the first for a command with its rights, proofs/Moment.lean the second. `ring`: with which context, page tables and memory of `sys` around.S may be called -/
class Scope where
  may : Nat → Nat → Prop
  put : Nat → Nat → Prop
  ring : Nat → Nat → Sys.Mem → Prop
instance (priority := low) everything : Scope := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => True⟩
/-- the calls of which `Reply` says something; `R`: the blocks that may be read, `W`: written -/
inductive Asks [F : Firm] (R W : Nat → Nat → Prop) (c : Cpu) : Prop
  | read (i : Nat) (q : UInt64) : Calls i q c → c.reg 0 = F.read i → R i q.toNat → Asks R W c
  | write (i : Nat) (q : UInt64) : Calls i q c → c.reg 0 = F.write i → W i q.toNat → Asks R W c
  | handle (x : Nat) : c.reg 0 = F.handle → c.reg 8 = UInt64.ofNat x + F.add → Room x 8 → Asks R W c
  | copy (x n : Nat) : c.reg 0 = F.copy → c.reg 1 = UInt64.ofNat x + F.add → c.reg 8 = UInt64.ofNat n → Room x n → Asks R W c
  | give (a b n : Nat) : c.reg 0 = F.copy → c.reg 1 = F.boss + UInt64.ofNat b → c.reg 2 = UInt64.ofNat (Code.W + a) + F.add → c.reg 8 = UInt64.ofNat n → a + n ≤ 0x12000000 → 0x8000 ≤ b → b + n ≤ 0xA000 → Asks R W c
  | wait : c.reg 0 = F.wait → c.reg 1 = 1 → c.reg 2 = UInt64.ofNat (Code.V + 64) + F.add → c.reg 8 = UInt64.ofNat (Code.V + 96) + F.add → Asks R W c
  | stroke : c.reg 0 = F.stroke → c.reg 1 = F.keys → c.reg 2 = UInt64.ofNat (Code.V + 104) + F.add → Asks R W c
  | stall : c.reg 0 = F.stall → c.reg 1 = 50000 → Asks R W c
  | say : c.reg 0 = F.say → c.reg 1 = F.text → Asks R W c
  | colour : c.reg 0 = F.colour → c.reg 1 = F.text → Asks R W c
  | flush (n : Nat) (l : List (Nat × Nat)) : (n, l) ∈ Sites → c.reg 15 = place n → Command n c.mem → Asks R W c
  | forward (n : Nat) : n < 256 → c.reg 0 = F.boss + UInt64.ofNat (4 * n) + 0x5800 → Asks R W c
/-- which bits of byte `i` of the page tables the processor leaves alone: not 5 and 6 of an entry, `used` and `written` (Intel SDM 3A, 4.8) -/
def kept (i : Nat) : UInt8 := if i % 8 = 0 then 0x9F else 0xFF
/-- **around.S comes back**: the memory of `sys` is `m9`, as `ring` says, but for the processor's marks in the page tables; of the base's own memory nothing has changed -/
structure Back [F : Firm] (a b : Nat) (c c' : Cpu) (m9 : Sys.Mem) : Prop where
  ring : F.ring a b (view c.mem) m9
  below : ∀ (x : Nat), x < Code.W → c'.mem x = c.mem x
  rest : ∀ (i : Nat), (i < b ∨ b + 16384 ≤ i) → view c'.mem i = m9 i
  marks : ∀ (i : Nat), i < 16384 → view c'.mem (b + i) &&& kept i = m9 (b + i) &&& kept i
/-- code, and calls of the firmware; only calls of which `Reply` says something -/
inductive Flows [P : Progs] [F : Firm] [S : Scope] (T : Disks → List Ins → Cpu → Prop) : Disks → List Ins → Cpu → Prop
  | now {d l c} : T d l c → Flows T d l c
  | code {U : List Ins → Cpu → Prop} {d l c} : Leads U l c → (∀ (l : List Ins) (c : Cpu), U l c → Flows T d l c) → Flows T d l c
  | call {d l c n} : c.reg 14 = F.gate → c.reg 15 = place n → isPlace n → Asks S.may S.put c → (∀ (d' : Disks) (c' : Cpu), Reply (Z := anything) d c d' c' → Flows T d' (behind n) c') → Flows T d (.jr 14 :: l) c
  /-- 8 bytes go to BOSS, to the context there or the stack of around.S: nothing of our memory changes -/
  | far {d l c b n s} : F.boss.toNat + 0xA000 ≤ c.addr b n → c.addr b n + 8 ≤ F.boss.toNat + 0x21000 → Flows T d l { c with cmp := none } → Flows T d (.st b n s :: l) c
  /-- `enter` of around.S: rcx: the context, in the window; rdx: the page tables, at their real address -/
  | ring {d l c n} (a b : Nat) : c.reg 14 = F.boss → c.reg 15 = place n → isPlace n → c.reg 1 = UInt64.ofNat (Code.W + a) → c.reg 2 = UInt64.ofNat (Code.W + b) + F.add → a + 1024 ≤ Code.OWN → b + 16384 ≤ Code.OWN → S.ring a b (view c.mem) → (∀ (c' : Cpu) (m9 : Sys.Mem), Back a b c c' m9 → Flows T d (behind n) c') → Flows T d (.jr 14 :: l) c
/-- **which question is asked at the four labels of which `Hist` speaks**: is the disk still there (267, 268), what is the name of its kind (236), which key (211) -/
structure Puts [F : Firm] (c : Cpu) : Prop where
  there : (c.reg 15 = place 267 ∨ c.reg 15 = place 268) → (c.reg 0 = F.handle) ∧ (c.reg 8 = UInt64.ofNat (Code.V + 12288) + F.add) ∧ ((ld8 c.mem (Code.V + 184)).toNat < F.disks)
  name : c.reg 15 = place 236 → (c.reg 0 = F.copy) ∧ (c.reg 1 = UInt64.ofNat (Code.V + 12352) + F.add) ∧ (c.reg 8 = UInt64.ofNat 8)
  key : c.reg 15 = place 211 → (c.reg 0 = F.stroke) ∧ (c.reg 1 = F.keys) ∧ (c.reg 2 = UInt64.ofNat (Code.V + 104) + F.add)
theorem puts_no [F : Firm] {c : Cpu} {n : Nat} (h : c.reg 15 = place n) (no : (place n ≠ place 267) ∧ (place n ≠ place 268) ∧ (place n ≠ place 236) ∧ (place n ≠ place 211)) : Puts c :=
  ⟨fun e => by rcases e with e | e; exact (no.1 (h.symm.trans e)).elim; exact (no.2.1 (h.symm.trans e)).elim, fun e => (no.2.2.1 (h.symm.trans e)).elim, fun e => (no.2.2.2 (h.symm.trans e)).elim⟩
/-- the same, with what has gone wrong so far (`Hist`): an answer may add to it, and `T` may speak of it -/
inductive Flow [P : Progs] [F : Firm] [S : Scope] (T : [Hist] → Disks → List Ins → Cpu → Prop) : [Hist] → Disks → List Ins → Cpu → Prop
  | now [Z : Hist] {d l c} : T d l c → Flow T d l c
  | code {U : List Ins → Cpu → Prop} [Z : Hist] {d l c} : Leads U l c → (∀ (l : List Ins) (c : Cpu), U l c → Flow T d l c) → Flow T d l c
  | call [Z : Hist] {d l c n} : c.reg 14 = F.gate → c.reg 15 = place n → isPlace n → Asks S.may S.put c → Puts c → (∀ (Z' : Hist), Z.le Z' → ∀ (d' : Disks) (c' : Cpu), Reply (Z := Z') d c d' c' → @Flow P F S T Z' d' (behind n) c') → Flow T d (.jr 14 :: l) c
  /-- 8 bytes go to BOSS, to the context there or the stack of around.S: nothing of our memory changes -/
  | far [Z : Hist] {d l c b n s} : F.boss.toNat + 0xA000 ≤ c.addr b n → c.addr b n + 8 ≤ F.boss.toNat + 0x21000 → Flow T d l { c with cmp := none } → Flow T d (.st b n s :: l) c
  /-- `enter` of around.S: rcx: the context, in the window; rdx: the page tables, at their real address -/
  | ring [Z : Hist] {d l c n} (a b : Nat) : c.reg 14 = F.boss → c.reg 15 = place n → isPlace n → c.reg 1 = UInt64.ofNat (Code.W + a) → c.reg 2 = UInt64.ofNat (Code.W + b) + F.add → a + 1024 ≤ Code.OWN → b + 16384 ≤ Code.OWN → S.ring a b (view c.mem) → (∀ (c' : Cpu) (m9 : Sys.Mem), Back a b c c' m9 → Flow T d (behind n) c') → Flow T d (.jr 14 :: l) c
/-- if one does not want to know what has gone wrong -/
theorem Flow.flows [P : Progs] [F : Firm] [S : Scope] {T : [Hist] → Disks → List Ins → Cpu → Prop} {T' : Disks → List Ins → Cpu → Prop} {d : Disks} {l : List Ins} {c : Cpu} (w : ∀ [Hist] (d : Disks) (l : List Ins) (c : Cpu), T d l c → T' d l c) [Z : Hist] (h : Flow T d l c) : Flows T' d l c := by
  induction h with
  | now h => exact .now (w _ _ _ h)
  | code L _ ih => exact .code L ih
  | @call Z _ _ _ _ a b c d _ _ ih => exact .call a b c d (ih anything Z.le_any)
  | far a b _ ih => exact .far a b ih
  | ring a b e1 e2 e3 e4 e5 e6 e7 e8 _ ih => exact .ring a b e1 e2 e3 e4 e5 e6 e7 e8 ih
section
variable [P : Progs] [F : Firm] [S : Scope]
theorem Flow.mono {T T' : [Hist] → Disks → List Ins → Cpu → Prop} [Z : Hist] {d : Disks} {l : List Ins} {c : Cpu} (h : Flow T d l c) (w : ∀ [Hist] (d : Disks) (l : List Ins) (c : Cpu), T d l c → T' d l c) : Flow T' d l c := by
  induction h with
  | now h => exact .now (w _ _ _ h)
  | code L _ ih => exact .code L ih
  | call g g' p a q _ ih => exact .call g g' p a q ih
  | far a b _ ih => exact .far a b ih
  | ring a b g g' p r1 r2 s1 s2 s3 _ ih => exact .ring a b g g' p r1 r2 s1 s2 s3 ih
end
variable [P : Progs] [F : Firm] [S : Scope] [Z : Hist]
theorem num_DEV : Code.DEV = 2159149056 := rfl
def loadCode : List Ins := [.st 11 184 8, .st 11 192 1, .st 11 200 2, .st 11 208 9, .num 0 0, .num 3 Code.BUF, .num 9 (Code.BUF + 512), .lab 230]
def code230 : List Ins := [.st 3 0 0, .lea 3 3 8, .cmp 3 9, .jcc below 230]
/-- the firmware is asked once more for the disk, and it must be the same, and a whole one; then the call -/
def thereCode (l : Nat) : List Ins := List.flatten [[.ld 8 11 184], Code.handle, [.ld 1 11 (Code.X + 8)], Code.real 2 Code.BLOCKS, Code.real 8 (Code.V + Code.X), [.ld 0 11 4248, .adr 15 l, .ld 14 11 32]]
def itselfCode (f l : Nat) : List Ins := List.flatten [Code.vars, Code.itself, Code.again, Code.device, [.ld 0 3 f, .adr 15 l, .ld 14 11 32]]
def callCode : List Ins := thereCode 267 ++ (.jr 14 :: (.lab 267 :: behind 267))
def code207 : List Ins := List.flatten [Code.vars, [.st 11 192 0, .cmpi 0 0, .jcc equal 231, .ld 9 11 208, .cmpi 9 4, .jcc equal Code.dead, .num 0 0, .num 3 Code.BUF, .num 2 (Code.BUF + 512), .lab 266]]
def code266 : List Ins := [.st 3 0 0, .st 3 8 0, .st 3 16 0, .st 3 24 0, .lea 3 3 32, .cmp 3 2, .jcc below 266]
def code231 : List Ins := [.num 12 Code.BUF, .num 13 (Code.W + 0x1320000), .num 14 512, .adr 10 232, .jmp Code.move]
def code232 : List Ins := List.flatten [Code.vars, [.ld 9 11 208, .cmpi 9 4, .jcc equal Code.loop, .ld 0 11 192, .cmpi 0 0, .jcc unequal Code.sad, .jmp Code.glad]]
def code233 : List Ins := [.num 3 (Code.W + 0x1200018), .st 3 0 0, .jmp Code.loop]
theorem at_load : behind Code.load = loadCode ++ behind 230 := by decide +kernel
theorem at_230 : behind 230 = code230 ++ callCode := by decide +kernel
theorem at_267 : behind 267 = itselfCode 16 207 ++ (.jr 14 :: (.lab 207 :: behind 207)) := by decide +kernel
theorem at_207 : behind 207 = code207 ++ behind 266 := by decide +kernel
theorem at_266 : behind 266 = code266 ++ (.lab 231 :: behind 231) := by decide +kernel
theorem at_231 : behind 231 = code231 ++ (behind 231).drop code231.length := by decide +kernel
theorem at_232 : behind 232 = code232 ++ (behind 232).drop code232.length := by decide +kernel
theorem at_sad : behind Code.sad = [.num 0 0xFFFFFFFFFFFFFFFB, .jmp 233] ++ (behind Code.sad).drop 2 := by decide +kernel
theorem at_glad : behind Code.glad = [.num 0 0, .lab 233] ++ behind 233 := by decide +kernel
theorem at_233 : behind 233 = code233 ++ (behind 233).drop code233.length := by decide +kernel
variable {T : List Ins → Cpu → Prop}
/-- the buffer is overwritten before each read -/
theorem wipe_ok {n x : Nat} {c : Cpu} (h3 : (c.reg 3).toNat = x) (h9 : (c.reg 9).toNat = x + 8 * (n + 1)) (lo : Code.REC ≤ x) (hi : x + 8 * (n + 1) ≤ LIMIT)
    (q : ∀ (c' : Cpu), (∀ (i : Nat), i ≠ 3 → c'.reg i = c.reg i) → (∀ (a : Nat), (a < x ∨ x + 8 * (n + 1) ≤ a) → c'.mem a = c.mem a) → Leads T callCode c') : Leads T (behind 230) c := by
  induction n generalizing x c with
  | zero =>
    rw [at_230]; apply does; unfold code230; nums at lo hi
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : ¬ c.reg 3 + 8 < c.reg 9 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
    walk [h3, g]
    exact ⟨fun _ _ => q _ (fun i hi => by simp [hi]) (fun a ha => write_off _ _ _ _ (by rw [word_len]; omega)), by omega⟩
  | succ n ih =>
    rw [at_230]; apply does; unfold code230; nums at lo hi
    have p := add_nat h3 8 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : c.reg 3 + 8 < c.reg 9 := UInt64.lt_iff_toNat_lt.2 (by omega)
    walk [h3, g]
    refine ⟨fun _ _ => ⟨by decide +kernel, ih (x := x + 8) (by exact p) (by show (c.reg 9).toNat = _; omega) (by nums; omega) (by nums; omega) fun c' r m => q c' (fun i hi => (r i hi).trans (by simp [hi])) (fun a ha => (m a (by omega)).trans (write_off _ _ _ _ (by rw [word_len]; omega)))⟩, by omega⟩
/-- 32 bytes at a time become 0 -/
theorem zero32 (m : Mem) (x : Nat) : ∀ (a : Nat), write (write (write (write m x (word 0)) (x + 8) (word 0)) (x + 16) (word 0)) (x + 24) (word 0) a = if x ≤ a ∧ a < x + 32 then 0 else m a := by
  intro a; have w : word 0 = [0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have z : ∀ (i : Nat), ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).getD i 0 = 0 := fun i => by
    rcases Nat.lt_or_ge i 8 with h | h
    · have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]; rfl
  unfold write; rw [w]; simp only [z, List.length_cons, List.length_nil]; repeat' split
  all_goals first | rfl | omega
theorem fill32 {n x : Nat} {c : Cpu} (h0 : c.reg 0 = 0) (h3 : (c.reg 3).toNat = x) (h2 : (c.reg 2).toNat = x + 32 * (n + 1)) (lo : Code.REC ≤ x) (hi : x + 32 * (n + 1) ≤ LIMIT)
    (q : ∀ (c' : Cpu), (∀ (a : Nat), c'.mem a = if x ≤ a ∧ a < x + 32 * (n + 1) then 0 else c.mem a) → Leads T (.lab 231 :: behind 231) c') : Leads T (behind 266) c := by
  induction n generalizing x c with
  | zero =>
    rw [at_266]; apply does; unfold code266; nums at lo hi
    have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : ¬ c.reg 3 + 32 < c.reg 2 := fun g => by have := UInt64.lt_iff_toNat_lt.1 g; omega
    have m8 : (x + 8) % 18446744073709551616 = x + 8 := by omega
    have m16 : (x + 16) % 18446744073709551616 = x + 16 := by omega
    have m24 : (x + 24) % 18446744073709551616 = x + 24 := by omega
    walk [h0, h3, g, m8, m16, m24]
    refine ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => q _ fun a => ?_, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    exact zero32 c.mem x a
  | succ n ih =>
    rw [at_266]; apply does; unfold code266; nums at lo hi
    have p := add_nat h3 32 (by simp; omega); simp only [UInt64.reduceToNat] at p
    have g : c.reg 3 + 32 < c.reg 2 := UInt64.lt_iff_toNat_lt.2 (by omega)
    have m8 : (x + 8) % 18446744073709551616 = x + 8 := by omega
    have m16 : (x + 16) % 18446744073709551616 = x + 16 := by omega
    have m24 : (x + 24) % 18446744073709551616 = x + 24 := by omega
    walk [h0, h3, g, m8, m16, m24]
    refine ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨fun _ _ => ⟨by decide +kernel, ih (x := x + 32) (by exact h0) (by exact p) (by show (c.reg 2).toNat = _; omega) (by nums; omega) (by nums; omega) fun c' m => q c' fun a => ?_⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    rw [m a]; dsimp only; rw [zero32 c.mem x a]; repeat' split
    all_goals first | rfl | omega
/-- cell 3: what the disk said -/
theorem tell_ok {c : Cpu} (q : ∀ (c' : Cpu), c'.mem = write c.mem (Code.W + 0x1200018) (word (c.reg 0)) → Leads T (behind Code.loop) c') : Leads T (behind 233) c := by
  rw [at_233]; apply does; unfold code233; walk []; exact ⟨by decide +kernel, q _ rfl⟩
/-- from the return of the firmware on: `k`, the kind of the record, stands in number 23 of the base -/
theorem after_read {c : Cpu} (dead : ∀ (c' : Cpu), c.reg 0 ≠ 0 → ld8 c.mem (Code.V + 208) = 4 → c'.mem = write c.mem 2159018176 (word (c.reg 0)) → Leads T (behind Code.dead) c') (h : ld8 c.mem (Code.V + 208) = 4 ∨ ld8 c.mem (Code.V + 208) = 15)
    (q : ∀ (c' : Cpu), (ld8 c.mem (Code.V + 208) = 4 → c.reg 0 = 0) → (∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 192) ∨ (Code.V + 200 ≤ a ∧ a < Code.W + 0x1200018) ∨ (Code.W + 0x1200020 ≤ a ∧ a < Code.W + 0x1320000) ∨ Code.W + 0x1320200 ≤ a) → c'.mem a = c.mem a) →
      (∀ (j : Nat), j < 512 → c'.mem (Code.W + 0x1320000 + j) = if c.reg 0 = 0 then c.mem (Code.BUF + j) else 0) →
      (∀ (j : Nat), j < 8 → c'.mem (Code.W + 0x1200018 + j) = if ld8 c.mem (Code.V + 208) = 4 then c.mem (Code.W + 0x1200018 + j) else (word (if c.reg 0 = 0 then 0 else 0xFFFFFFFFFFFFFFFB)).getD j 0) → Leads T (behind Code.loop) c') : Leads T (behind 207) c := by
  -- the block goes to the memory of `sys`, then the answer to its cell
  have go : ∀ (c1 : Cpu), (ld8 c.mem (Code.V + 208) = 4 → c.reg 0 = 0) → (∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 192) ∨ Code.V + 200 ≤ a) → c1.mem a = c.mem a) → ld8 c1.mem (Code.V + 192) = c.reg 0 →
      (∀ (j : Nat), j < 512 → c1.mem (Code.BUF + j) = if c.reg 0 = 0 then c.mem (Code.BUF + j) else 0) → Leads T (behind 231) c1 := by
    intro c1 k4 m1 a1 b1
    rw [at_231]; apply does; unfold code231; walk []
    refine ⟨by decide +kernel, move_ok (L := 232) 512 Code.BUF (Code.W + 0x1320000) rfl (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide) fun c2 _ m2 => ?_⟩
    dsimp only at m2; have l2 := slice_len c1.mem Code.BUF 512
    have o2 : ∀ (a : Nat), (a < Code.W + 0x1320000 ∨ Code.W + 0x1320200 ≤ a) → c2.mem a = c1.mem a := fun a ha => by rw [m2]; exact write_off _ _ _ _ (by rw [l2]; omega)
    have i2 : ∀ (j : Nat), j < 512 → c2.mem (Code.W + 0x1320000 + j) = if c.reg 0 = 0 then c.mem (Code.BUF + j) else 0 := fun j hj => by rw [m2, write_in _ _ _ _ (by rw [l2]; exact hj), slice_get _ _ _ _ hj]; exact b1 j hj
    have k2 : ld8 c2.mem 2159018192 = ld8 c.mem (Code.V + 208) := ld_congr fun a h1 h2 => (o2 a (by nums; omega)).trans (m1 a (by nums at h1 h2 ⊢; omega))
    have r2 : ld8 c2.mem 2159018176 = c.reg 0 := by rw [← a1]; exact ld_congr fun a h1 h2 => o2 a (by nums at h1 h2 ⊢; omega)
    rw [at_232]; apply does; unfold code232
    have fin : ∀ (c3 : Cpu) (v : UInt64), ld8 c.mem (Code.V + 208) ≠ 4 → c3.mem = c2.mem → c3.reg 0 = v → v = (if c.reg 0 = 0 then 0 else 0xFFFFFFFFFFFFFFFB) → Leads T (behind 233) c3 := by
      intro c3 v n4 m3 r0 hv; refine tell_ok fun c4 m4 => ?_
      rw [m3, r0, hv] at m4; have wl := word_len (if c.reg 0 = 0 then 0 else 0xFFFFFFFFFFFFFFFB)
      refine q c4 k4 (fun a ha => ?_) (fun j hj => ?_) (fun j hj => ?_)
      · nums at ha; rw [m4, write_off _ _ _ _ (by rw [wl]; nums; omega), o2 a (by nums; omega)]; exact m1 a (by nums; omega)
      · rw [m4, write_off _ _ _ _ (by rw [wl]; omega)]; exact i2 j hj
      · rw [m4, write_in _ _ _ _ (by rw [wl]; exact hj), if_neg n4]
    rcases h with h | h
    · have h9 : ld8 c.mem 2159018192 = 4 := h
      walk [k2, h9]; refine ⟨by decide +kernel, q _ k4 (fun a ha => ?_) i2 (fun j hj => ?_)⟩
      · nums at ha; exact (o2 a (by nums; omega)).trans (m1 a (by nums; omega))
      · rw [if_pos h]; exact (o2 _ (by omega)).trans (m1 _ (by nums; omega))
    · have h9 : ld8 c.mem 2159018192 = 15 := h
      have n4 : ld8 c.mem (Code.V + 208) ≠ 4 := by rw [h]; decide
      by_cases z : c.reg 0 = 0
      · walk [k2, h9, r2, z]; refine ⟨by decide +kernel, ?_⟩
        rw [at_glad]; apply does; walk []; exact fin _ 0 n4 rfl rfl (by rw [if_pos z])
      · walk [k2, h9, r2, z]; refine ⟨by decide +kernel, ?_⟩
        rw [at_sad]; apply does; walk []; exact ⟨by decide +kernel, fin _ 0xFFFFFFFFFFFFFFFB n4 rfl rfl (by rw [if_neg z])⟩
  have h' : ld8 (write c.mem 2159018176 (word (c.reg 0))) 2159018192 = ld8 c.mem (Code.V + 208) := ld_other' _ _ _ _ (by omega)
  rw [at_207]; apply does; unfold code207
  by_cases z : c.reg 0 = 0
  · walk [z]; refine ⟨by decide +kernel, go _ (fun _ => z) (fun a ha => write_off _ _ _ _ (by rw [word_len]; nums at ha; omega)) (by rw [z]; exact ld_same _ _ _) (fun j hj => ?_)⟩
    rw [if_pos z]; exact write_off _ _ _ _ (by rw [word_len]; nums; omega)
  · have fours : ld8 c.mem (Code.V + 208) ≠ 4 → Leads T (behind 266) ⟨fun i => if i = 2 then 2157969920 else if i = 3 then 2157969408 else if i = 0 then 0 else if i = 9 then ld8 c.mem 2159018192 else if i = 11 then 2159017984 else c.reg i, none, write c.mem 2159018176 (word (c.reg 0))⟩ := fun n4 =>
      fill32 (n := 15) (x := Code.BUF) rfl rfl rfl (by decide) (by decide) fun c1 m1 => .through (l := [.lab 231]) rfl (go _ (fun h => absurd h n4) (fun a ha => ?_) ?_ (fun j hj => ?_))
    · rcases h with h | h
      · have h9 : ld8 c.mem 2159018192 = 4 := h
        walk [z, h', h9]; exact ⟨by decide +kernel, dead _ z h rfl⟩
      · have h9 : ld8 c.mem 2159018192 = 15 := h
        have f := fours (by rw [h]; decide)
        rw [h9] at f; walk [z, h', h9]; exact f
    · rw [m1 a, if_neg (by nums; nums at ha; omega)]; exact write_off _ _ _ _ (by rw [word_len]; nums at ha; omega)
    · rw [show c.reg 0 = ld8 (write c.mem 2159018176 (word (c.reg 0))) 2159018176 from (ld_same _ _ _).symm]
      exact ld_congr fun a h1 h2 => by rw [m1 a, if_neg (by nums at h1 h2 ⊢; omega)]
    · rw [if_neg z, m1, if_pos (by omega)]
/-- what a record that calls the firmware leaves alone in the base: all but its buffer, the event and the key (numbers 12 and 13), the numbers 23 to 26, and the place for the firmware's answers -/
def Spared (a : Nat) : Prop := (a < Code.BUF) ∨ (Code.V ≤ a ∧ a < Code.V + 96) ∨ (Code.V + 112 ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 216 ≤ a ∧ a < Code.V + 12288)
theorem Home.keep {m m' : Mem} (h : Home m) (e : ∀ (a : Nat), ((Code.V + 16 ≤ a ∧ a < Code.V + 96) ∨ (Code.V + 112 ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 4096 ≤ a ∧ a < Code.V + 8192) ∨ (Code.DEV ≤ a ∧ a < Code.DEV + 38400)) → m' a = m a) : Home m' := by
  have f := h.few
  have w : ∀ (a : Nat), (Code.V + 16 ≤ a ∧ a + 8 ≤ Code.V + 96 ∨ Code.V + 112 ≤ a ∧ a + 8 ≤ Code.V + 184 ∨ Code.V + 4096 ≤ a ∧ a + 8 ≤ Code.V + 8192 ∨ Code.DEV ≤ a ∧ a + 8 ≤ Code.DEV + 38400) → ld8 m' a = ld8 m a := fun a ha => ld_congr fun i h1 h2 => e i (by omega)
  refine ⟨by rw [w _ (by omega)]; exact h.add, by rw [w _ (by omega)]; exact h.gate, by rw [w _ (by omega)]; exact h.copy, by rw [w _ (by omega)]; exact h.handle, by rw [w _ (by omega)]; exact h.boss, by rw [w _ (by omega)]; exact h.keys, by rw [w _ (by omega)]; exact h.stroke, by rw [w _ (by omega)]; exact h.wait, by rw [w _ (by omega)]; exact h.stall, by rw [w _ (by omega)]; exact h.text, by rw [w _ (by omega)]; exact h.say, by rw [w _ (by omega)]; exact h.colour, by rw [w _ (by omega)]; exact h.many, f, fun i hi => ?_⟩
  rw [w _ (by omega), w _ (by omega), w _ (by omega), w _ (by omega), w _ (by omega)]; exact h.dev i hi
theorem At.spared {r p c c'} (h : At r p c) (e : ∀ (a : Nat), Spared a → c'.mem a = c.mem a) : At r p c' := by
  obtain ⟨p1, p2, lo, hi, R, tb⟩ := h; unfold Spared at e; nums at p1 p2 lo hi e
  exact ⟨by rw [← p1]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega), by rw [← p2]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega), lo, hi, by rw [← R]; simp only [R]; refine (slice_congr fun i h1 h2 => e i (by omega)).trans R, fun k hk => by rw [← tb k hk]; exact ld_congr fun i h1 h2 => e i (by nums at h1 h2 ⊢; omega)⟩
/-- **a record at which the base stops, or the reason that the firmware has for it**: none is there; no such disk, or a partition, or the disk is gone; a place that does not fit -/
def Ill [Z : Hist] (r : List UInt8) : Prop := (r.length < 16) ∨ ((nat4 r 12 = 4 ∨ nat4 r 12 = 15 ∨ nat4 r 12 = 6 ∨ nat4 r 12 = 14) ∧ (F.disks ≤ nat4 r 0 ∨ ¬ F.whole (nat4 r 0) ∨ Z.gone (nat4 r 0))) ∨
  (nat4 r 12 = 13 ∧ Code.SIZE < nat4 r 0 + nat4 r 8) ∨ (nat4 r 12 = 8 ∧ Code.OWN ≤ nat4 r 0) ∨ (nat4 r 12 = 10 ∧ 256 ≤ nat4 r 0)
/-- a cell of zeros -/
theorem ld_zero {m : Mem} {a : Nat} (h : ∀ (j : Nat), j < 8 → m (a + j) = 0) : ld8 m a = 0 := by
  have e : slice m a 8 = List.replicate 8 0 := List.ext_getElem (by rw [slice_len]; rfl) fun j h1 _ => by
    have j8 : j < 8 := by rw [slice_len] at h1; exact h1
    have g := slice_get m a 8 j j8; rw [h j j8, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at g; rw [List.getElem_replicate]; simpa using g
  unfold ld8; rw [e]; rfl
theorem word_zero : ∀ (j : Nat), j < 8 → (word 0).getD j 0 = 0 := by decide
/-- what is to show for one record that asks the disk: the machine stops, with its reason (`Ill`, `sick`), no disk has changed and the base's numbers are there, or it is at the head of the loop again, with the rest of the records, and `Obey` holds, for the disks, too; and of record 6 more than `Obey` says: if its cell says 0, the block on the disk is the 512 bytes that `sys` gave; and a block of 512 bytes stays one, whatever the cell says. And if the cell of 15 or 6 does not say 0, that has a reason; and where 4 has read there is a disk, a whole one; and the cell of 6 and 14 says 0 or -5 -/
def Asked [Z : Hist] (r : List UInt8) (p : Nat) (m : Mem) (d : Disks) (d' : Disks) (l : List Ins) (c : Cpu) : Prop := ((l = behind Code.stop) ∧ (d' = d) ∧ (Home c.mem) ∧ (Ill r)) ∨ ((l = behind Code.dead) ∧ (d' = d) ∧ (Home c.mem) ∧ (Z.sick) ∧ (nat4 r 12 = 4)) ∨
  ((l = behind Code.loop) ∧ (At (r.drop 16) (p + 16) c) ∧ (Home c.mem) ∧ (∀ (x : List UInt8), Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view m, d, x⟩ ⟨view c.mem, d', x⟩) ∧
    (nat4 r 12 = 6 → (ld8 c.mem (Code.W + 0x1200018) = 0 → d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) = slice m (Code.W + 0x1320000) 512) ∧ (∀ (e b : Nat), (d e b).length = 512 → (d' e b).length = 512)) ∧
    ((nat4 r 12 = 15 ∨ nat4 r 12 = 6) → ld8 c.mem (Code.W + 0x1200018) ≠ 0 → Z.sick) ∧ (nat4 r 12 = 4 → (nat4 r 0 < F.disks) ∧ (F.whole (nat4 r 0))) ∧ ((nat4 r 12 = 6 ∨ nat4 r 12 = 14) → ld8 c.mem (Code.W + 0x1200018) = 0 ∨ ld8 c.mem (Code.W + 0x1200018) = 0xFFFFFFFFFFFFFFFB))
theorem lba {b n : UInt64} (hb : b.toNat < 4294967296) (hn : n.toNat < 4294967296) : (n <<< 32 ||| b).toNat = b.toNat + 4294967296 * n.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, show n.toNat * 2 ^ 32 = 2 ^ 32 * n.toNat by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
theorem place64' {i : UInt64} {n : Nat} (a : i.toNat = n) (h : n ≤ 600) : ((2159149056 : UInt64) + i <<< 6).toNat = 2159149056 + 64 * n := by
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
/-- the firmware is asked for the disk; what it says goes to V + 12288 -/
theorem there_ok {T : [Hist] → Disks → List Ins → Cpu → Prop} {d : Disks} {l : Nat} {rest : List Ins} {c1 : Cpu} {i : UInt64} (pl : isPlace l) (g11 : c1.reg 11 = 2159017984) (H1 : Home c1.mem) (hi : ld8 c1.mem (Code.V + 184) = i)
    (ask : l = 267 ∨ l = 268) (stop : ∀ (c : Cpu), F.disks ≤ i.toNat → Home c.mem → T d (behind Code.stop) c) (next : ∀ [Z : Hist] (c3 : Cpu), (¬ Found i.toNat c3 → Z.gone i.toNat) → i.toNat < F.disks → (∀ (a : Nat), (a < Code.V + 12288 ∨ Code.V + 13824 ≤ a) → c3.mem a = c1.mem a) → Flow T d (behind l) c3) : Flow T d (thereCode l ++ (.jr 14 :: rest)) c1 := by
  refine .code (U := fun l' c2 => ((l' = behind Code.stop) ∧ (c2.mem = c1.mem) ∧ (F.disks < i.toNat + 1)) ∨ ((l' = .jr 14 :: rest) ∧ (i.toNat < F.disks) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place l) ∧ (c2.reg 0 = F.handle) ∧ (c2.reg 8 = UInt64.ofNat (Code.V + 12288) + F.add) ∧ (∀ (a : Nat), (a < Code.V + 12288 ∨ Code.V + 13824 ≤ a) → c2.mem a = c1.mem a))) ?_ ?_
  · have many := H1.many; have ad := H1.add; have gt := H1.gate; have hd := H1.handle; have few := H1.few; nums at many ad gt hd hi
    apply does; unfold thereCode Code.handle Code.real Code.X
    have nh : Code.HANDLES = 2159083520 := rfl
    have cm : (UInt64.ofNat F.disks ≤ i) = (F.disks ≤ i.toNat) := by rw [UInt64.le_iff_toNat_le]; simp; omega
    by_cases lt : F.disks ≤ i.toNat
    · walk [g11, hi, many, cm, lt]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, rfl, by omega⟩)⟩
    have e8 : ((2159083520 : UInt64) + i <<< 3).toNat = 2159083520 + 8 * i.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_shiftLeft]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
    generalize hz : (2159083520 : UInt64) + i <<< 3 = z at e8
    walk [g11, nh, hi, many, cm, lt, hz, e8, ad, gt, hd]
    refine ⟨fun _ => .now (.inr ⟨rfl, by omega, rfl, rfl, rfl, rfl, fun a (ha : a < Code.V + 12288 ∨ Code.V + 13824 ≤ a) => write_off _ _ _ _ (by rw [word_len]; nums at ha; omega)⟩), by omega⟩
  · intro l' c2 u; rcases u with ⟨rfl, e, no⟩ | ⟨rfl, lt, g14, g15, g0, g8, h2⟩
    · exact .now (stop _ (by omega) (by rw [e]; exact H1))
    refine .call g14 g15 pl (.handle _ g0 g8 (by unfold Room; omega)) ⟨fun _ => ⟨g0, g8, by rw [(ld_congr fun a x1 x2 => h2 a (by omega)).trans hi]; exact lt⟩, fun e => absurd (g15.symm.trans e) (by rcases ask with rfl | rfl <;> decide +kernel), fun e => absurd (g15.symm.trans e) (by rcases ask with rfl | rfl <;> decide +kernel)⟩ fun _ le d' c3 R => ?_
    have go := R.gone i (by rcases ask with rfl | rfl; exact .inl g15; exact .inr g15) ((ld_congr fun a x1 x2 => h2 a (by omega)).trans hi)
    obtain ⟨rfl, m3⟩ := R.handle _ g0 g8 (by unfold Room; omega)
    exact next c3 go lt fun a ha => (m3 a (by omega)).trans (h2 a ha)
/-- it is the same disk, and a whole one: then the arguments of its function `f` are ready; or the machine stops -/
theorem itself_ok {f l : Nat} {rest : List Ins} {c3 : Cpu} {i b n : UInt64} (hf : f = 16 ∨ f = 24) (H : Home c3.mem) (lt : i.toNat < F.disks) (hi : ld8 c3.mem (Code.V + 184) = i) (hb : ld8 c3.mem (Code.V + 192) = b) (hn : ld8 c3.mem (Code.V + 200) = n) :
    Leads (fun l' c2 => ((l' = behind Code.stop) ∧ (c2.mem = c3.mem) ∧ (¬ F.whole i.toNat ∨ ¬ Found i.toNat c3)) ∨ ((l' = .jr 14 :: rest) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place l) ∧ (Calls i.toNat (n <<< 32 ||| b) c2) ∧ (c2.reg 0 = ld8 c3.mem (Code.DEV + 64 * i.toNat + f)) ∧ (c2.mem = c3.mem))) (itselfCode f l ++ (.jr 14 :: rest)) c3 := by
  have many := H.many; have ad := H.add; have gt := H.gate; have few := H.few; nums at many ad gt hi hb hn
  obtain ⟨d1, d2, _, _, d5⟩ := H.dev i.toNat lt; rw [num_DEV] at d1 d2 d5
  apply does; unfold itselfCode Code.itself Code.good Code.again Code.device Code.real Code.X; simp only [num_DEV]
  have cm : (UInt64.ofNat F.disks ≤ i) = (F.disks ≤ i.toNat) := by rw [UInt64.le_iff_toNat_le]; simp; omega
  have lt' : ¬ F.disks ≤ i.toNat := by omega
  have e8 := place64' (i := i) rfl (by omega)
  generalize hz : (2159149056 : UInt64) + i <<< 6 = z at e8
  have m8 : (2159149056 + 64 * i.toNat + 8) % 18446744073709551616 = 2159149056 + 64 * i.toNat + 8 := by omega
  have m40 : (2159149056 + 64 * i.toNat + 40) % 18446744073709551616 = 2159149056 + 64 * i.toNat + 40 := by omega
  have m16 : (2159149056 + 64 * i.toNat + 16) % 18446744073709551616 = 2159149056 + 64 * i.toNat + 16 := by omega
  have m24 : (2159149056 + 64 * i.toNat + 24) % 18446744073709551616 = 2159149056 + 64 * i.toNat + 24 := by omega
  by_cases z0 : c3.reg 0 = 0
  · by_cases wh : F.about i.toNat <<< 8 >>> 56 = 0
    · by_cases e : F.this i.toNat = ld8 c3.mem 2159030272
      · rcases hf with rfl | rfl <;> walk [z0, hi, hb, hn, many, cm, lt', hz, e8, m8, m40, m16, m24, d1, d2, d5, wh, e, ad, gt] <;>
          repeat' first | exact .now (.inr ⟨rfl, rfl, rfl, ⟨wh, e.symm, lt, e.symm, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩) | apply And.intro | intro _ | omega
      · rcases hf with rfl | rfl <;> walk [z0, hi, hb, hn, many, cm, lt', hz, e8, m8, m40, m16, m24, d1, d2, d5, wh, e, ad, gt] <;>
          repeat' first | exact .now (.inl ⟨rfl, rfl, .inr fun q => e q.2.symm⟩) | apply And.intro | intro _ | omega | (show isPlace _; decide +kernel)
    · walk [z0, hi, hb, hn, many, cm, lt', hz, e8, m8, m40, d1, d2, d5, wh, ad, gt]
      repeat' first | exact .now (.inl ⟨rfl, rfl, .inl wh⟩) | apply And.intro | intro _ | omega | (show isPlace _; decide +kernel)
  · walk [z0]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, rfl, .inr fun q => z0 q.1⟩)⟩
/-- **the records 4 and 15** -/
theorem load_ok {r p m d c} (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 4 ∨ nat4 r 12 = 15) (may : S.may (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) : Flow (Asked r p m d) d (behind Code.load) c := by
  obtain ⟨A, M, O, a, b, n, k9, nx, ba, _⟩ := h
  replace ba : c.reg 11 = 2159017984 := ba
  have la := nat4_lt r 0; have lb := nat4_lt r 4; have ln := nat4_lt r 8
  -- up to the question for the disk
  let q : UInt64 := c.reg 2 <<< 32 ||| c.reg 1
  let U : List Ins → Cpu → Prop := fun l c1 => (l = callCode) ∧ (c1.reg 11 = 2159017984) ∧
    (∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 184) ∨ Code.V + 216 ≤ a) → c1.mem a = c.mem a) ∧ (ld8 c1.mem (Code.V + 184) = c.reg 8) ∧ (ld8 c1.mem (Code.V + 192) = c.reg 1) ∧ (ld8 c1.mem (Code.V + 200) = c.reg 2) ∧ (ld8 c1.mem (Code.V + 208) = c.reg 9)
  refine .code (U := U) ?_ ?_
  · rw [at_load]; apply does; unfold loadCode; walk [ba]
    refine wipe_ok (n := 63) (x := Code.BUF) rfl rfl (by decide) (by decide) fun c1 r1 m1 => .now ⟨rfl, (r1 11 (by decide)).trans (by simp [ba]), fun a ha => ?_, ?_, ?_, ?_, ?_⟩
    · nums at ha; rw [m1 a (by nums; omega)]; dsimp only
      rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    all_goals refine (ld_congr fun a h1 h2 => m1 a (by nums at h1 h2 ⊢; omega)).trans ?_
    · nums; rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same]
    · nums; rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same]
    · nums; rw [ld_other' _ _ _ _ (by omega), ld_same]
    · nums; rw [ld_same]
  rintro l c1 ⟨rfl, g11, m1, i1, b1, n1, k1⟩
  have H1 : Home c1.mem := H.keep fun a ha => m1 a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
  refine there_ok (l := 267) (by decide +kernel) g11 H1 i1 (.inl rfl) (fun _ no H => .inl ⟨rfl, rfl, H, .inr (.inl ⟨by omega, .inl (a ▸ no)⟩)⟩) fun c1' go lt m1' => ?_
  have cell : ∀ (x : Nat), x + 8 ≤ Code.V + 12288 → ld8 c1'.mem x = ld8 c1.mem x := fun x hx => ld_congr fun a h1 h2 => m1' a (by omega)
  have H1' : Home c1'.mem := H1.keep fun a ha => m1' a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
  refine .code (at_267 ▸ itself_ok (.inl rfl) H1' lt ((cell _ (by omega)).trans i1) ((cell _ (by omega)).trans b1) ((cell _ (by omega)).trans n1)) ?_
  · intro l c1'' u; rcases u with ⟨u, e, no⟩ | ⟨u, g14, g15, cl, g0, m0⟩
    · exact .now (.inl ⟨u, rfl, by rw [e]; exact H1', .inr (.inl ⟨by omega, .inr (a ▸ no.imp id go)⟩)⟩)
    rw [(H1'.dev _ lt).2.2.1, a] at g0; rw [a] at cl
    replace m1 : ∀ (a : Nat), (a < Code.BUF ∨ (Code.BUF + 512 ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 216 ≤ a ∧ a < Code.V + 12288) ∨ Code.V + 13824 ≤ a) → c1''.mem a = c.mem a := fun a ha => by rw [m0, m1' a (by nums at ha ⊢; omega)]; exact m1 a (by nums at ha ⊢; omega)
    replace k1 : ld8 c1''.mem (Code.V + 208) = c.reg 9 := by rw [m0, cell _ (by omega)]; exact k1
    subst u; refine .call g14 g15 (by decide +kernel) (.read _ _ cl g0 (by rw [lba (by rw [b]; exact lb) (by rw [n]; exact ln), b, n]; exact may)) (puts_no g15 (by decide +kernel)) fun _ le d' c2 R => ?_
    have si := R.sick (not_flushing g15 (by decide +kernel)) _ _ cl (.inl g0)
    obtain ⟨rfl, m2, ok⟩ := R.read _ _ cl g0
    have k2 : ld8 c2.mem (Code.V + 208) = c.reg 9 := by rw [← k1]; exact ld_congr fun a h1 h2 => m2 a (by nums at h1 h2 ⊢; omega)
    have k4 : (c.reg 9 = 4) = (nat4 r 12 = 4) := propext ⟨fun e => by rw [← k9, e]; rfl, fun e => UInt64.toNat_inj.1 (by rw [k9, e]; rfl)⟩
    have k15 : nat4 r 12 = 15 → c.reg 9 = 15 := fun e => UInt64.toNat_inj.1 (by rw [k9, e]; rfl)
    refine .code (U := Asked r p m d' d') (after_read (fun c3 z z4 m3 => .now (.inr (.inl ⟨rfl, rfl, H.keep fun a ha => (by nums at ha; rw [num_DEV] at ha; rw [m3, write_off _ _ _ _ (by rw [word_len]; omega), m2 a (by nums; omega), m1 a (by nums; omega)]), si z, k4.mp (k2.symm.trans z4)⟩))) ?_ fun c3 a3 m3 b3 w3 => ?_) fun _ _ h => .now h
    · rw [k2]; exact k.imp (fun e => k4.mpr e) k15
    have fr : ∀ (a : Nat), (a < Code.BUF ∨ (Code.V ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 216 ≤ a ∧ a < Code.V + 12288) ∨ (Code.V + 13824 ≤ a ∧ a < Code.W + 0x1200018) ∨ (Code.W + 0x1200020 ≤ a ∧ a < Code.W + 0x1320000) ∨ Code.W + 0x1320200 ≤ a) → c3.mem a = c.mem a := fun a ha => by
      nums at ha; rw [m3 a (by nums; omega), m2 a (by nums; omega), m1 a (by nums; omega)]
    have sp : ∀ (a : Nat), Spared a → c3.mem a = c.mem a := fun a ha => fr a (by unfold Spared at ha; nums at ha ⊢; omega)
    have qn : q.toNat = nat4 r 4 + 4294967296 * nat4 r 8 := by rw [lba (by rw [b]; exact lb) (by rw [n]; exact ln), b, n]
    refine .now (.inr (.inr ⟨rfl, A.spared sp, H.keep fun a ha => fr a (by nums at ha ⊢; rw [num_DEV] at ha; omega), fun x => ?_, fun e => by omega, fun e ne => si fun z => ne ?_, fun _ => ⟨cl.2.2.1, cl.1⟩, fun e => by omega⟩)); all_goals simp only [k2, k4] at a3 w3
    rotate_left
    · have n4 : ¬ nat4 r 12 = 4 := by omega
      refine ld_zero fun j hj => ?_
      rw [w3 j hj, if_neg n4, if_pos z]; exact word_zero j hj
    have good : c2.reg 0 = 0 → ∀ (j : Nat), j < 512 → view c3.mem (Sys.BLK + j) = (d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).getD j 0 := fun z j hj => by
      show c3.mem (Code.W + (0x1320000 + j)) = _; rw [← Nat.add_assoc, b3 j hj, if_pos z, ok z j hj, qn]
    rcases k with k | k
    · refine .inr (.inr (.inr (.inr (.inl ⟨k, rfl, rfl, fun i hi => ?_, good (a3 k)⟩))))
      show c3.mem (Code.W + i) = view m i; rw [← M]; unfold Sys.BLK at hi
      by_cases z : 0x1200018 ≤ i ∧ i < 0x1200020
      · have w := w3 (i - 0x1200018) (by omega); rw [if_pos k, show Code.W + 0x1200018 + (i - 0x1200018) = Code.W + i by omega] at w; rw [w, m2 _ (by nums; omega), m1 _ (by nums; omega)]; rfl
      · exact fr _ (by nums; omega)
    · have n4 : ¬ nat4 r 12 = 4 := by omega
      have cell : ∀ (v : Nat), v < 18446744073709551616 → (if c2.reg 0 = 0 then (0 : UInt64) else 0xFFFFFFFFFFFFFFFB) = UInt64.ofNat v → Sys.n8 (view c3.mem) (Sys.CEL + 24) = v := fun v hv e => Sys.n8_poke (fun j hj => by
        show c3.mem (Code.W + (0x1200018 + j)) = _; rw [← Nat.add_assoc, w3 j hj, if_neg n4, e]; exact word_byte _ _ hv hj) hv
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, rfl, rfl, fun i h1 h2 => ?_, ?_⟩))))))))))
      · show c3.mem (Code.W + i) = view m i; rw [← M]; unfold Sys.BLK at h1; unfold Sys.CEL at h2; exact fr _ (by nums; omega)
      · by_cases z : c2.reg 0 = 0
        · exact .inl ⟨cell 0 (by decide) (by rw [if_pos z]; rfl), good z⟩
        · refine .inr ⟨cell (2 ^ 64 - 5) (by decide) (by rw [if_neg z]; rfl), fun j hj => ?_⟩
          show c3.mem (Code.W + (0x1320000 + j)) = _; rw [← Nat.add_assoc, b3 j hj, if_neg z]
/-! ## 6: a block is written -/
def storeCode : List Ins := [.st 11 184 8, .st 11 192 1, .st 11 200 2, .num 12 (Code.W + 0x1320000), .num 13 Code.BUF, .num 14 512, .adr 10 208, .jmp Code.move]
def code208 : List Ins := List.flatten [Code.vars, [.ld 8 11 184], Code.handle, [.ld 1 11 (Code.X + 8)], Code.real 2 (Code.NAMES + 16), Code.real 8 (Code.V + Code.X), [.ld 0 11 4248, .adr 15 235, .ld 14 11 32]]
def code235 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal 237, .ld 2 11 Code.X], Code.real 1 (Code.V + Code.X + 64), [.num 8 8, .ld 0 11 48, .adr 15 236, .ld 14 11 32]]
def code236 : List Ins := List.flatten [Code.vars, [.ld 0 11 (Code.X + 64), .num 1 Code.OLD, .cmp 0 1, .jcc equal Code.sad, .lab 237]]
def code209 : List Ins := List.flatten [Code.vars, [.cmpi 0 0, .jcc unequal Code.sad, .jmp Code.glad]]
theorem at_store : behind Code.store = storeCode ++ (behind Code.store).drop storeCode.length := by decide +kernel
theorem at_208 : behind 208 = code208 ++ (.jr 14 :: (.lab 235 :: behind 235)) := by decide +kernel
theorem at_235 : behind 235 = code235 ++ (.jr 14 :: (.lab 236 :: behind 236)) := by decide +kernel
theorem at_236 : behind 236 = code236 ++ behind 237 := by decide +kernel
theorem at_237 : behind 237 = thereCode 268 ++ (.jr 14 :: (.lab 268 :: behind 268)) := by decide +kernel
theorem at_268 : behind 268 = itselfCode 24 209 ++ (.jr 14 :: (.lab 209 :: behind 209)) := by decide +kernel
theorem at_209 : behind 209 = code209 ++ (behind 209).drop code209.length := by decide +kernel
/-- between the calls of record 6: what the record said is kept; only the buffer, three numbers of the base and the place for the firmware's answers have changed -/
structure Mid (m : Mem) (i b n : UInt64) (m' : Mem) : Prop where
  same : ∀ (a : Nat), (a < Code.BUF ∨ (Code.V ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 208 ≤ a ∧ a < Code.V + 12288) ∨ Code.V + 13824 ≤ a) → m' a = m a
  i : ld8 m' (Code.V + 184) = i
  b : ld8 m' (Code.V + 192) = b
  n : ld8 m' (Code.V + 200) = n
  data : slice m' Code.BUF 512 = slice m (Code.W + 0x1320000) 512
theorem Mid.home {m m' i b n} (h : Mid m i b n m') (H : Home m) : Home m' := H.keep fun a ha => h.same a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
theorem Mid.more {m m' m'' : Mem} {i b n} (h : Mid m i b n m') (e : ∀ (a : Nat), (a < Code.V + 12288 ∨ Code.V + 13824 ≤ a) → m'' a = m' a) : Mid m i b n m'' :=
  ⟨fun a ha => (e a (by nums at ha ⊢; omega)).trans (h.same a ha), by rw [← h.i]; exact ld_congr fun a h1 h2 => e a (by nums at h1 h2 ⊢; omega), by rw [← h.b]; exact ld_congr fun a h1 h2 => e a (by nums at h1 h2 ⊢; omega), by rw [← h.n]; exact ld_congr fun a h1 h2 => e a (by nums at h1 h2 ⊢; omega), by rw [← h.data]; exact slice_congr fun a h1 h2 => e a (by nums at h1 h2 ⊢; omega)⟩
section
variable {r : List UInt8} {p : Nat} {m : Mem} {d d' : Disks} {c : Cpu}
/-- the end of record 6: the answer goes to cell 3; the disks are as `w` says -/
theorem end_ok {c1 : Cpu} (A : At (r.drop 16) (p + 16) c) (H : Home c.mem) (M : view c.mem = view m) (k : nat4 r 12 = 6) (h : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c1.mem)
    (w : ∀ (e b : Nat), (e ≠ nat4 r 0 ∨ b ≠ nat4 r 4 + 4294967296 * nat4 r 8) → d' e b = d e b) (y : c1.reg 0 = 0 → d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) = slice c.mem (Code.W + 0x1320000) 512) (v : ∀ (e b : Nat), (d e b).length = 512 → (d' e b).length = 512) (si : c1.reg 0 ≠ 0 → Z.sick) (z5 : c1.reg 0 = 0 ∨ c1.reg 0 = 0xFFFFFFFFFFFFFFFB) : Leads (Asked r p m d d') (behind 233) c1 := by
  refine tell_ok fun c2 m2 => ?_
  have fr : ∀ (a : Nat), (a < Code.BUF ∨ (Code.V ≤ a ∧ a < Code.V + 184) ∨ (Code.V + 208 ≤ a ∧ a < Code.V + 12288) ∨ (Code.V + 13824 ≤ a ∧ a < Code.W + 0x1200018) ∨ Code.W + 0x1200020 ≤ a) → c2.mem a = c.mem a := fun a ha => by
    nums at ha; rw [m2, write_off _ _ _ _ (by rw [word_len]; nums; omega)]; exact h.same a (by nums; omega)
  refine .now (.inr (.inr ⟨rfl, ?_, ?_, fun x => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, fun i hi => ?_, rfl, w⟩)))))), fun _ => ⟨fun z => ?_, v⟩, fun _ ne => si fun z => ne (by rw [m2, ld_same]; exact z), fun e => by omega, fun _ => by rw [m2, ld_same]; exact z5⟩))
  · exact A.spared fun a ha => fr a (by unfold Spared at ha; nums at ha ⊢; omega)
  · exact H.keep fun a ha => fr a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
  · show c2.mem (Code.W + i) = view m i; rw [← M]; unfold Sys.CEL at hi; exact fr _ (by nums; omega)
  · rw [m2, ld_same] at z; rw [y z]; exact slice_congr fun a h1 h2 => congrFun M (a - Code.W) |> fun e => by simpa only [view, show Code.W + (a - Code.W) = a by omega] using e
theorem sad_ok {c1 : Cpu} (A : At (r.drop 16) (p + 16) c) (H : Home c.mem) (M : view c.mem = view m) (k : nat4 r 12 = 6) (h : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c1.mem)
    (w : ∀ (e b : Nat), (e ≠ nat4 r 0 ∨ b ≠ nat4 r 4 + 4294967296 * nat4 r 8) → d' e b = d e b) (v : ∀ (e b : Nat), (d e b).length = 512 → (d' e b).length = 512) (si : Z.sick) : Leads (Asked r p m d d') (behind Code.sad) c1 := by
  rw [at_sad]; apply does; walk []; exact ⟨by decide +kernel, end_ok A H M k (by exact h) w (fun e => absurd (show (0xFFFFFFFFFFFFFFFB : UInt64) = 0 from e) (by decide)) v (fun _ => si) (.inr rfl)⟩
theorem glad_ok {c1 : Cpu} (A : At (r.drop 16) (p + 16) c) (H : Home c.mem) (M : view c.mem = view m) (k : nat4 r 12 = 6) (h : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c1.mem)
    (w : ∀ (e b : Nat), (e ≠ nat4 r 0 ∨ b ≠ nat4 r 4 + 4294967296 * nat4 r 8) → d' e b = d e b) (y : d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) = slice c.mem (Code.W + 0x1320000) 512) (v : ∀ (e b : Nat), (d e b).length = 512 → (d' e b).length = 512) : Leads (Asked r p m d d') (behind Code.glad) c1 := by
  rw [at_glad]; apply does; walk []; exact end_ok A H M k (by exact h) w (fun _ => y) v (fun e => absurd rfl e) (.inl rfl)
/-- the last part: the firmware is told to write, and answers -/
theorem order_ok {c1 : Cpu} (A : At (r.drop 16) (p + 16) c) (H : Home c.mem) (M : view c.mem = view m) (k : nat4 r 12 = 6) (a : (c.reg 8).toNat = nat4 r 0) (b : (c.reg 1).toNat = nat4 r 4) (n : (c.reg 2).toNat = nat4 r 8)
    (g11 : c1.reg 11 = 2159017984) (h : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c1.mem) (put : S.put (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) : Flow (Asked r p m d) d (behind 237) c1 := by
  have la := nat4_lt r 0; have lb := nat4_lt r 4; have ln := nat4_lt r 8
  let q : UInt64 := c.reg 2 <<< 32 ||| c.reg 1
  rw [at_237]; refine there_ok (l := 268) (by decide +kernel) g11 (h.home H) h.i (.inr rfl) (fun _ no H => .inl ⟨rfl, rfl, H, .inr (.inl ⟨by omega, .inl (a ▸ no)⟩)⟩) fun c1' go lt m1' => ?_
  replace h : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c1'.mem := h.more m1'
  have H1 := h.home H; have dv := (H1.dev _ lt).2.2.2.1
  refine .code (at_268 ▸ itself_ok (.inr rfl) H1 lt h.i h.b h.n) ?_
  clear g11 m1'; obtain ⟨_, hi, hb, hn, da⟩ := h; nums at hi hb hn
  · intro l c2 u; rcases u with ⟨u, e, no⟩ | ⟨u, g14, g15, cl, g0, m2⟩
    · exact .now (.inl ⟨u, rfl, by rw [e]; exact H1, .inr (.inl ⟨by omega, .inr (a ▸ no.imp id go)⟩)⟩)
    rw [dv, a] at g0; rw [a] at cl
    subst u; refine .call g14 g15 (by decide +kernel) (.write _ _ cl g0 (by rw [lba (by rw [b]; exact lb) (by rw [n]; exact ln), b, n]; exact put)) (puts_no g15 (by decide +kernel)) fun _ le d' c3 R => ?_
    have si := R.sick (not_flushing g15 (by decide +kernel)) _ _ cl (.inr g0)
    obtain ⟨m3, w, y, v⟩ := R.write _ _ cl g0
    have qn : q.toNat = nat4 r 4 + 4294967296 * nat4 r 8 := by rw [lba (by rw [b]; exact lb) (by rw [n]; exact ln), b, n]
    rw [qn] at w y; rw [m2, da] at y; have h3 : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c3.mem := by rw [m3, m2]; exact ⟨‹_›, hi, hb, hn, da⟩
    refine .code (U := Asked r p m d d') ?_ fun _ _ h => .now h
    rw [at_209]; apply does; unfold code209; by_cases z : c3.reg 0 = 0
    · walk [z]; exact ⟨by decide +kernel, glad_ok A H M k (by exact h3) w (y z) v⟩
    · walk [z]; exact ⟨by decide +kernel, sad_ok A H M k (by exact h3) w v (si z)⟩
/-- the disk's kind is here: the old IDE mode, and nothing is written; or on to the order -/
theorem kind_ok {c5 : Cpu} (A : At (r.drop 16) (p + 16) c) (H : Home c.mem) (M : view c.mem = view m) (k : nat4 r 12 = 6) (a : (c.reg 8).toNat = nat4 r 0) (b : (c.reg 1).toNat = nat4 r 4) (n : (c.reg 2).toNat = nat4 r 8)
    (h5 : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c5.mem) (old : ld8 c5.mem (Code.V + 12352) = UInt64.ofNat Code.OLD → Z.sick) (put : S.put (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) : Flow (Asked r p m d) d (behind 236) c5 := by
  refine .code (U := fun l c6 => (Asked r p m d d l c6) ∨ ((l = behind 237) ∧ (c6.reg 11 = 2159017984) ∧ (c6.mem = c5.mem))) ?_ ?_
  · rcases Classical.em (ld8 c5.mem 2159030336 = UInt64.ofNat Code.OLD) with z | z
    · have si := old (by nums; exact z)
      rw [at_236]; apply does; unfold code236 Code.X; generalize Code.OLD = o at z ⊢
      walk [z]; refine ⟨by decide +kernel, ?_⟩
      refine Leads.mono (T := Asked r p m d d) ?_ fun _ _ h => .inl h
      exact sad_ok A H M k (by exact h5) (fun _ _ _ => rfl) (fun _ _ h => h) si
    · rw [at_236]; apply does; unfold code236 Code.X; generalize Code.OLD = o at z ⊢
      walk [z]; exact .now (.inr ⟨rfl, rfl, rfl⟩)
  · intro l c6 u; rcases u with u | ⟨rfl, g11, m6⟩
    · exact .now u
    · exact order_ok A H M k a b n g11 (by rw [m6]; exact h5) put
/-- **record 6** -/
theorem store_ok (h : Got r p m c) (H : Home c.mem) (k : nat4 r 12 = 6) (put : S.put (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) : Flow (Asked r p m d) d (behind Code.store) c := by
  obtain ⟨A, M, O, a, b, n, _, nx, ba, _⟩ := h
  replace ba : c.reg 11 = 2159017984 := ba
  -- the first question: the disk's kind
  refine .code (U := fun l c2 => ((l = behind Code.stop) ∧ (Home c2.mem) ∧ (F.disks < nat4 r 0 + 1)) ∨ ((l = .jr 14 :: (.lab 235 :: behind 235)) ∧ (c2.reg 14 = F.gate) ∧ (c2.reg 15 = place 235) ∧ (c2.reg 0 = F.handle) ∧ (c2.reg 8 = UInt64.ofNat (Code.V + 12288) + F.add) ∧ (Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c2.mem))) ?_ ?_
  · rw [at_store]; apply does; unfold storeCode; walk [ba]
    refine ⟨by decide +kernel, move_ok (L := 208) 512 (Code.W + 0x1320000) Code.BUF rfl (by decide +kernel) rfl rfl rfl (by decide) (by decide) (by decide) fun c1 _ m1 => ?_⟩
    dsimp only at m1
    have h1 : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c1.mem := by
      have e : ∀ (a : Nat), (a < Code.BUF ∨ Code.BUF + 512 ≤ a) → c1.mem a = write (write (write c.mem 2159018168 (word (c.reg 8))) 2159018176 (word (c.reg 1))) 2159018184 (word (c.reg 2)) a := fun a ha => by rw [m1]; exact write_off _ _ _ _ (by rw [slice_len]; omega)
      refine ⟨fun a ha => ?_, ?_, ?_, ?_, ?_⟩
      · nums at ha; rw [e a (by nums; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
      · rw [show ld8 c1.mem (Code.V + 184) = ld8 _ (Code.V + 184) from ld_congr fun a h1 h2 => e a (by nums at h1 h2 ⊢; omega)]; nums; rw [ld_other' _ _ _ _ (by omega), ld_other' _ _ _ _ (by omega), ld_same]
      · rw [show ld8 c1.mem (Code.V + 192) = ld8 _ (Code.V + 192) from ld_congr fun a h1 h2 => e a (by nums at h1 h2 ⊢; omega)]; nums; rw [ld_other' _ _ _ _ (by omega), ld_same]
      · rw [show ld8 c1.mem (Code.V + 200) = ld8 _ (Code.V + 200) from ld_congr fun a h1 h2 => e a (by nums at h1 h2 ⊢; omega)]; nums; rw [ld_same]
      · have all : ∀ (w : Mem) (l : List UInt8), l.length = 512 → slice (write w Code.BUF l) Code.BUF 512 = l := fun w l e => by rw [← e]; exact slice_write w Code.BUF l
        rw [m1, all _ _ (slice_len _ _ _)]; exact slice_congr fun a h1 h2 => by nums at h1 h2; rw [write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega), write_off _ _ _ _ (by rw [word_len]; omega)]
    have H1 := h1.home H; have hi := h1.i; have many := H1.many; have ad := H1.add; have gt := H1.gate; have hd := H1.handle; have few := H1.few; nums at many ad gt hd hi
    rw [at_208]; apply does; unfold code208 Code.handle Code.real Code.X
    have nh : Code.HANDLES = 2159083520 := rfl
    have cm : (UInt64.ofNat F.disks ≤ c.reg 8) = (F.disks ≤ nat4 r 0) := by rw [UInt64.le_iff_toNat_le, a]; simp; omega
    have la := nat4_lt r 0
    by_cases lt : F.disks ≤ nat4 r 0
    · walk [hi, many, cm, lt]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, H1, by omega⟩)⟩
    have e8 : ((2159083520 : UInt64) + c.reg 8 <<< 3).toNat = 2159083520 + 8 * nat4 r 0 := by
      rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, a]; simp only [UInt64.reduceToNat, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]; omega
    generalize hz : (2159083520 : UInt64) + c.reg 8 <<< 3 = z at e8
    walk [nh, hi, many, cm, lt, hz, e8, ad, gt, hd]
    refine ⟨fun _ => .now (.inr ⟨rfl, rfl, rfl, rfl, rfl, h1.more fun a ha => write_off _ _ _ _ (by rw [word_len]; nums at ha; omega)⟩), by omega⟩
  · intro l c2 u; rcases u with ⟨u, e, no⟩ | ⟨u, g14, g15, g0, g8, h2⟩
    · exact .now (.inl ⟨u, rfl, e, .inr (.inl ⟨by omega, .inl (by omega)⟩)⟩)
    subst u; refine .call g14 g15 (by decide +kernel) (.handle _ g0 g8 (by unfold Room; omega)) (puts_no g15 (by decide +kernel)) fun _ le d' c3 R => ?_
    obtain ⟨rfl, m3⟩ := R.handle _ g0 g8 (by unfold Room; omega)
    have h3 : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c3.mem := h2.more fun a ha => m3 a (by omega)
    have H3 := h3.home H; have ad := H3.add; have gt := H3.gate; have cp := H3.copy; nums at ad gt cp
    -- no such thing: go on; else its name is fetched
    refine .code (U := fun l c4 => ((l = behind 237) ∧ (c4.reg 11 = 2159017984) ∧ (c4.mem = c3.mem)) ∨ ((l = .jr 14 :: (.lab 236 :: behind 236)) ∧ (c4.reg 14 = F.gate) ∧ (c4.reg 15 = place 236) ∧ (c4.reg 0 = F.copy) ∧ (c4.reg 1 = UInt64.ofNat (Code.V + 12352) + F.add) ∧ (c4.reg 8 = UInt64.ofNat 8) ∧ (c4.mem = c3.mem))) ?_ ?_
    · rw [at_235]; apply does; unfold code235 Code.X Code.real; by_cases z : c3.reg 0 = 0
      · walk [z, ad, gt, cp]; exact .now (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · walk [z]; exact ⟨by decide +kernel, .now (.inl ⟨rfl, rfl, rfl⟩)⟩
    · intro l c4 u; rcases u with ⟨rfl, g11, m4⟩ | ⟨u, g14, g15, g0, g1, g8, m4⟩
      · exact order_ok A H M k a b n g11 (by rw [m4]; exact h3) put
      subst u; refine .call g14 g15 (by decide +kernel) (.copy _ _ g0 g1 g8 (by unfold Room; omega)) ⟨fun e => absurd e (by rw [g15]; decide +kernel), fun _ => ⟨g0, g1, g8⟩, fun e => absurd (g15.symm.trans e) (by decide +kernel)⟩ fun _ le d'' c5 R => ?_
      have old := R.old g15
      obtain ⟨rfl, m5⟩ := R.copy _ _ g0 g1 g8 (by unfold Room; omega)
      have h5 : Mid c.mem (c.reg 8) (c.reg 1) (c.reg 2) c5.mem := h3.more fun a ha => (m5 a (by omega)).trans (by rw [m4])
      exact kind_ok A H M k a b n h5 old put
end
/-- **from the head of the loop on**: a record of kind 4, 15 or 6 does what `Obey` says, or the machine stops -/
theorem does_disk {r p d c} (h : At r p c) (H : Home c.mem) (k : nat4 r 12 = 4 ∨ nat4 r 12 = 15 ∨ nat4 r 12 = 6) (may : (nat4 r 12 = 4 ∨ nat4 r 12 = 15) → S.may (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) (put : nat4 r 12 = 6 → S.put (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) : Flow (Asked r p c.mem d) d (behind Code.loop) c := by
  refine .code (U := fun l c1 => ((l = behind Code.stop) ∧ (c1.mem = c.mem) ∧ (r.length < 16)) ∨ ((nat4 r 12 = 4 ∨ nat4 r 12 = 15) ∧ (l = behind Code.load) ∧ (Got r p c.mem c1)) ∨ ((nat4 r 12 = 6) ∧ (l = behind Code.store) ∧ (Got r p c.mem c1))) ?_ ?_
  · refine reads h (fun sh _ e => .now (.inl ⟨rfl, e, sh⟩)) fun c1 lr g => ?_
    have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
    have same : ∀ (z : Option (UInt64 × UInt64)), Got r p c.mem { c1 with cmp := z } := fun z => ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩
    rcases k with k | k | k
    · exact picks 4 Code.load (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr (.inl ⟨.inl k, rfl, same z⟩))
    · exact picks 15 Code.load (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr (.inl ⟨.inr k, rfl, same z⟩))
    · exact picks 6 Code.store (g.k.trans k) (by decide +kernel) _ small rfl fun z => .now (.inr (.inr ⟨k, rfl, same z⟩))
  · have hm : ∀ {c1 : Cpu}, Got r p c.mem c1 → Home c1.mem := fun g => H.keep fun a ha => g.keep a (by nums at ha ⊢; rw [num_DEV] at ha; omega)
    intro l c1 u; rcases u with ⟨u, e, sh⟩ | ⟨k, rfl, g⟩ | ⟨k, rfl, g⟩
    · exact .now (.inl ⟨u, rfl, by rw [e]; exact H, .inl sh⟩)
    · exact load_ok g (hm g) k (may k)
    · exact store_ok g (hm g) k (put k)
end Sand
