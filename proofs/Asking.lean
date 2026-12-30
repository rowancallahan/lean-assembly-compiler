-- SPDX-License-Identifier: GPL-2.0-only
import Settled
import Files
/-! # `sys` in the place of `serve`: the statement
`saved` (code/Saved86.lean) is about a process whose requests `serve` answers, in one step. On the machine a request goes through rounds of `sys` (sandbox/sys.lean). Here stands what these rounds have to do, so that the process cannot tell the difference, and the disk gets the same orders. **`Answers` is a statement, not a theorem yet.** -/
namespace Sys
/-! ## The process in the memory of `sys` -/
/-- register `k` of process `j`: 0 to 15 as in Intel's order, 16 the next instruction, 17 the flags, 18 why it left ring 3 -/
def kept (m : Mem) (j k : Nat) : Nat := n8 m (PRC j + 832 + 8 * k)
/-- where byte `a` of its four areas lies: code, typed words, data, data -/
def lay (j a : Nat) : Nat := if a < 0x81000000 then MEM j + (a - 0x80000000) else if a < 0x82000000 then MEM j + 0x200000 + (a - 0x81000000) else if a < 0x83000000 then MEM j + 0x400000 + (a - 0x82000000) else MEM j + 0x1400000 + (a - 0x88000000)
/-- what the registers ask for; `none`: nothing about the disk -/
def request (m : Mem) (j : Nat) : Option Sandbox.Ask :=
  if kept m j 0 = 1 then some (.read (kept m j 7)) else if kept m j 0 = 2 then some (.write (kept m j 7) (slice m (lay j (kept m j 6)) 512)) else if kept m j 0 = 5 then some .flush else none
/-! ## The orders that a disk gets -/
/-- `Obey`, and of record 6 what `does_disk` (Disks.lean) proves besides: if the cell says 0, the block holds the bytes that `sys` gave -/
def Obeys (k a b c : Nat) (s t : State) : Prop := (Obey k a b c s t) ∧ (k = 6 → said t = 0 → t.disk a (b + 4294967296 * c) = slice s.mem BLK 512)
/-- what a record tells disk `d`: 6 a block, 14 a flush -/
def order (d k a b c : Nat) (s : State) : List Files.Order :=
  if (k = 6) ∧ (a = d) then [.write (b + 4294967296 * c) (slice s.mem BLK 512)] else if (k = 14) ∧ (a = d) then [.flush] else []
/-- records, one after the other, and the orders in them -/
inductive Log (d : Nat) : List UInt8 → State → State → List Files.Order → Prop where
  | nil (s) : Log d [] s s []
  | snoc {o c s t u l} : Log d o s t l → c.length = 16 → Obeys (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u → Log d (o ++ c) s u (l ++ order d (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t)
def ordered : Sandbox.Ask → List Files.Order | .write b x => [.write b x] | .flush => [.flush] | _ => []
/-! ## What a round does for the process that runs -/
/-- nothing has changed for process `j`: its registers and its memory; and nothing on the disk -/
structure Quiet (j : Nat) (s t : State) : Prop where
  regs : ∀ (i : Nat), PRC j ≤ i → i < PRC j + 1024 → t.mem i = s.mem i
  mem : ∀ (i : Nat), MEM j ≤ i → i < MEM j + 0x4000000 → t.mem i = s.mem i
  disk : t.disk = s.disk
/-- **the request `q` of process `j` is answered as `serve` answers it**: only rax changes, and for a read the 512 bytes. If rax is 0, `serve` says yes, the bytes are those that it gives, and the disk is as it leaves it. `l`: the orders to the disk; if rax is not 0 it may have got the order or not -/
structure Answered (d j : Nat) (w : Sandbox.World) (q : Sandbox.Ask) (s t : State) (l : List Files.Order) : Prop where
  regs : ∀ (i : Nat), PRC j ≤ i → i < PRC j + 1024 → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → t.mem i = s.mem i
  mem : ∀ (i : Nat), MEM j ≤ i → i < MEM j + 0x4000000 → ((∃ b, q = .read b) → (i < lay j (kept s.mem j 6) ∨ lay j (kept s.mem j 6) + 512 ≤ i)) → t.mem i = s.mem i
  yes : kept t.mem j 0 = 0 → (match (Sandbox.serve w j q).2 with | .data x => slice t.mem (lay j (kept s.mem j 6)) 512 = x | .ok => True | .refused => False) ∧ (t.disk d = (Sandbox.serve w j q).1.disk) ∧ (l = ordered q)
  no : kept t.mem j 0 ≠ 0 → l = [] ∨ l = ordered q
/-- the last record 9 of a round: process `j` goes on; behind it `sys` only asks to be called again -/
def Again (d j : Nat) (s v : State) (l : List Files.Order) : Prop := ∃ (o r : List UInt8), (m s.next = o ++ enc (9, UInt64.ofNat (PRC j), UInt64.ofNat (TAB j), 0) ++ r) ∧ (Log d o s v l)
/-- **The statement.** A command runs with the rights `K` (`Runs`, Blind.lean), and its first process, 0, has left ring 3; it has started no other. Whatever this round does (`Log`), one of five holds:
- it had asked for a block or a flush, and goes on with the answer that `serve` gives;
- it goes on, and nothing has changed for it: an interrupt;
- it waits, nothing has changed for it: `sys` first looks for a key; the next round is one of these five again;
- it does not go on: the command ends (a key, the time, a fault, or it asked for the end), and the disk is told to flush, nothing else;
- it had asked for something else. -/
def Answers : Prop := ∀ (E : Mem → Prop) (L K : Sandbox.Rights) (D : Nat → Nat → List UInt8) (d : Nat) (s t : State) (l : List Files.Order) (w : Sandbox.World),
  Runs E L K D d s → d < 4294967296 → n8 s.mem (CEL + 112) = 0 → (phase s = 8 ∨ phase s = 11 ∨ phase s = 12) → (∀ (b : Nat), (s.disk d b).length = 512) →
  (w.disk = s.disk d) → (w.procs[0]? = some (table s.mem (ROW 0))) → Log d (m s.next) s t l →
  (∃ (q : Sandbox.Ask) (v : State), (request s.mem 0 = some q) ∧ (kept s.mem 0 18 = 128) ∧ (Again d 0 s v l) ∧ (Answered d 0 w q s v l)) ∨
  (∃ (v : State), ((phase s = 11 ∨ kept s.mem 0 18 ≠ 128)) ∧ (Again d 0 s v []) ∧ (Quiet 0 s v) ∧ (l = [])) ∨
  ((phase t = 11 ∨ phase t = 12) ∧ (phase t = 12 → kept s.mem 0 18 = 128) ∧ (Quiet 0 s t) ∧ (l = [])) ∨
  ((phase t = 19) ∧ (l = [.flush]) ∧ (t.disk = s.disk)) ∨
  ((kept s.mem 0 18 = 128) ∧ (request s.mem 0 = none))
end Sys
