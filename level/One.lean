-- SPDX-License-Identifier: GPL-2.0-only
import Joined
import Line86
import Asking
/-! # The sandbox in one statement
`Believed`: everything that is not proved, each line marked. `Promises`: what follows. The machine is Kraken's x86-64 with its disks; `N k` is what step `k` may do, with all that comes from outside in it: a key, the clock, what the firmware answers.
- *proved for our image*: a theorem about the bytes that run.
- *tested*: compared in QEMU, by the script named.
- *believed of the processor*, *believed of the firmware*: from the manual, and seen in QEMU only. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (State Wide Rides)
open Sys (phase n8 CEL PRC TAB MEM ROW lay table)
section
variable [Pr : Progs] [B : Boots] {X : Type _}
/-- **all that is assumed.** `P x`: what instruction `x` of a program does in ring 3, any of the processor's, known to Kraken or not. `s`: the machine where our code begins -/
structure Believed (P : X → State MachineData → State MachineData) (phys : Nat) (src : Nat → List UInt8) (comp : Nat → CompiledA) (N : Nat → Real → Real → Prop) (s : X86KState) : Prop where
  /-- believed of the processor: ring 3 writes only where the page tables let it, and keeps cr3, the tables and its ring. Proved for the instructions that Kraken knows (`kraken_own`) -/
  own : Level.Own P
  /-- believed of the processor: an address and the flags have 64 bits -/
  wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at'
  /-- believed of the processor: our own code runs as Kraken says (compared with sail-x86 and QEMU) -/
  code : ∀ (k : Nat) (r r' : Real), N k r r' → pcOf r.cpu ≠ B.gate → pcOf r.cpu ≠ B.boss → pcOf r.cpu ≠ B.boss + 16 → (x86K.step r.cpu = some r'.cpu) ∧ (r'.disks = r.disks)
  /-- believed of the firmware: a call does what UEFI says of it, and nothing else to our memory and the disks (`Reply`, `Gives`) -/
  gate : ∀ (k : Nat) (r r' : Real), N k r r' → pcOf r.cpu = B.gate → Gate r r'
  /-- tested (obey.py, test.py): around.S takes the process out of the memory of `sys` and puts it back -/
  enter : ∀ (k : Nat) (r r' : Real), N k r r' → pcOf r.cpu = B.boss → (Enter r.cpu r'.cpu) ∧ (r'.disks = r.disks)
  /-- tested (real_assumed.sh, each line): between, around.S hands over to way.S as `Handed` says, and takes back as `Taken` says. What way.S and the program do there is proved (`ride`) -/
  ring : ∀ (a b : Nat) (m m9 : Sys.Mem), B.ring a b m m9 → Rides P phys a b m m9
  /-- tested (every start): `begin` of around.S leaves our memory alone -/
  begun : ∀ (k : Nat) (r r' : Real), N k r r' → pcOf r.cpu = B.boss + 16 → (Begun r.cpu r'.cpu) ∧ (r'.disks = r.disks)
  /-- believed of both: the same machine does the same again, if the firmware is not asked for a block that is different. For the second promise below only -/
  same : ∀ (k : Nat) (r q r' q' : Real), r.cpu = q.cpu → N k r r' → N k q q' → (pcOf r.cpu = B.gate → Asks (fun i b => r.disks i b = q.disks i b) (fun _ _ => True) (cpuOf r.cpu)) → (r'.cpu = q'.cpu) ∧ (∀ (i b : Nat), r.disks i b = q.disks i b → r'.disks i b = q'.disks i b)
  /-- tested (each build compares the bytes): the image. nano's programs are what its compiler makes of their texts: proved for `words`, run for the other five (made.sh). That each text means what sys.lean and the others say is proved for all six -/
  programs : Programs Pr src comp s.code
  /-- tested (every start): how entry.S begins: our memory is there, the registers have the firmware's tables, and our code is not where the firmware and around.S lie -/
  room : Room s
  first : pcOf s = UInt64.ofNat _root_.Code.START
  away : Away s.code
  regs : (rg s.core.data 12 = B.add) ∧ (rg s.core.data 6 = B.boot) ∧ (rg s.core.data 14 = B.gate) ∧ (rg s.core.data 13 = B.system) ∧ (rg s.core.data 7 = B.copy)
  name : Base.slice (memOf s) Code.BLOCKS 16 = BLOCK_GUID
  table : ∀ (k : Nat), k < 6 → ld8 (memOf s) (Code.TABLE + 8 * k) = Pr.at' k
/-- a run of `n` steps from the start; `∀ n`: one without an end -/
def Run (N : Nat → Real → Real → Prop) (s : X86KState) (d : Disks) (n : Nat) (p : Nat → Real) : Prop := (p 0 = ⟨s, d⟩) ∧ (∀ (k : Nat), k < n → N k (p k) (p (k + 1)))
/-- at `r` the base is at the head of its loop, and the memory of `sys` is that of the state `t`, reached from the start `b` -/
def Stands (b t : Sys.State) (r : Real) : Prop := ∃ (c : Cpu), (Turn b t r.disks c) ∧ (Is r.cpu (behind _root_.Code.loop) c)
/-! ## What a program may ask, and what it gets
Process `j` has come back: rax: the request, rdi, rsi: its numbers. `v`: the memory and the disks when a process goes on. -/
def err (n : Nat) : Nat := 2 ^ 64 - n
/-- `n` bytes at `a` lie in one of its areas; `w`: in one that it may write, too -/
def Its (w : Bool) (a n : Nat) : Prop :=
  (0x82000000 ≤ a ∧ a + n ≤ 0x83000000) ∨ (0x88000000 ≤ a ∧ a + n ≤ 0x8AC00000) ∨ (w = false ∧ ((0x80000000 ≤ a ∧ a + n ≤ 0x80200000) ∨ (0x81000000 ≤ a ∧ a + n ≤ 0x81200000)))
instance (w : Bool) (a n : Nat) : Decidable (Its w a n) := by unfold Its; exact inferInstance
/-- **the answer is `x`**; but for rax and the bytes of `but`, nothing of any process has changed: no register, no byte of its memory, no right -/
def Says (j : Nat) (s v : Sys.State) (x : Nat) (but : Nat → Prop) : Prop :=
  (Sys.kept v.mem j 0 = x) ∧ (∀ (i : Nat), Sys.Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → ¬ but i → v.mem i = s.mem i)
def noByte (_ : Nat) : Prop := False
/-- **what is right.** `d`: our disk. `fails`: the disk has failed (`Failed`) -/
structure Right (fails : Prop) (d j : Nat) (s v : Sys.State) : Prop where
  /-- READ a block that it may read, to 512 bytes of its own: there they are, and the answer is 0. Or the disk failed: -5, and 512 bytes 0 -/
  read : Sys.kept s.mem j 0 = 1 → Sandbox.may (table s.mem (ROW j)).read (Sys.kept s.mem j 7) → Its true (Sys.kept s.mem j 6) 512 → (v.disk = s.disk) ∧
    let at' := lay j (Sys.kept s.mem j 6); let but := fun i => at' ≤ i ∧ i < at' + 512
    (Says j s v 0 but ∧ Sys.slice v.mem at' 512 = s.disk d (Sys.kept s.mem j 7)) ∨ (fails ∧ Says j s v (err 5) but ∧ Sys.slice v.mem at' 512 = List.replicate 512 0)
  /-- WRITE a block that it may write, from 512 bytes of its own: no other block changes; the block holds them, and the answer is 0. Or the disk failed: -5, and the block may hold anything -/
  write : Sys.kept s.mem j 0 = 2 → Sandbox.may (table s.mem (ROW j)).write (Sys.kept s.mem j 7) → Its false (Sys.kept s.mem j 6) 512 → (∀ (e b : Nat), (e ≠ d ∨ b ≠ Sys.kept s.mem j 7) → v.disk e b = s.disk e b) ∧
    ((Says j s v 0 noByte ∧ v.disk d (Sys.kept s.mem j 7) = Sys.slice s.mem (lay j (Sys.kept s.mem j 6)) 512) ∨ (fails ∧ Says j s v (err 5) noByte))
  /-- REFUSED: a block that the rights do not give. -13, or -14 if the memory is not its own, either; nothing changes -/
  refused : (Sys.kept s.mem j 0 = 1 ∧ ¬ Sandbox.may (table s.mem (ROW j)).read (Sys.kept s.mem j 7)) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Sandbox.may (table s.mem (ROW j)).write (Sys.kept s.mem j 7)) →
    (v.disk = s.disk) ∧ Says j s v (if Its (Sys.kept s.mem j 0 == 1) (Sys.kept s.mem j 6) 512 then err 13 else err 14) noByte
  /-- PRINT at most 4096 bytes of its own: 0. That they are then on the screen is only tested -/
  print : Sys.kept s.mem j 0 = 3 → Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) → Sys.kept s.mem j 6 ≤ 4096 → (v.disk = s.disk) ∧ Says j s v 0 noByte
  /-- FLUSH: 0 or -5 if it may write anything, else -13. That 0 comes only if the disk did it is tested, not said here -/
  flush : Sys.kept s.mem j 0 = 5 → (v.disk = s.disk) ∧ (if (table s.mem (ROW j)).write = [] then Says j s v (err 13) noByte else Says j s v 0 noByte ∨ Says j s v (err 5) noByte)
  /-- ANYTHING ELSE: memory that is not its own, too much to print, a number that there is not: an error, and nothing changes -/
  other : (Sys.kept s.mem j 0 = 1 ∧ ¬ Its true (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Its false (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 3 ∧ ¬ (Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) ∧ Sys.kept s.mem j 6 ≤ 4096)) ∨ (5 < Sys.kept s.mem j 0) →
    (v.disk = s.disk) ∧ (∃ (e : Nat), (0 < e) ∧ (e < 4096) ∧ Says j s v (err e) noByte)
/-- START: 304 bytes at rdi say where the new program and its input lie, how long they are, and its rights -/
structure Asked (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop where
  its : Its false (Sys.kept m j 7) 304
  numbers : (n8 m (lay j (Sys.kept m j 7)) = code) ∧ (n8 m (lay j (Sys.kept m j 7) + 8) = c) ∧ (n8 m (lay j (Sys.kept m j 7) + 16) = input) ∧ (n8 m (lay j (Sys.kept m j 7) + 24) = n)
  few : Sys.Few m (lay j (Sys.kept m j 7) + 32)
  rights : table m (lay j (Sys.kept m j 7) + 32) = q
/-- it may be started: its bytes are there, they are not too many, and it gets no right that its parent does not have -/
def Fine (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop := (j < 3) ∧ (Its false code c) ∧ (Its false input n) ∧ (c ≤ 0x1FF000) ∧ (n ≤ 0x100000) ∧ (q.within (table m (ROW j)))
/-- process `j` is about to go on, with the memory and the disks of `v` -/
def Enters (j : Nat) (v : Sys.State) (r : Real) : Prop := (pcOf r.cpu = B.boss) ∧ (Question (PRC j) (TAB j) (cpuOf r.cpu)) ∧ (v.mem = view (memOf r.cpu)) ∧ (v.disk = r.disks)
/-- more than 200 units of time have gone since the command began -/
def Late (m : Sys.Mem) (j : Nat) : Prop := let w := fun i => UInt64.ofNat (n8 m (CEL + 8 * i)); (w 15 ≠ 0) ∧ (200 * w 6 < UInt64.ofNat (Sys.kept m j 22) - w 15)
/-! What may go wrong outside of us, each with the step `i` of the run at which one sees it -/
/-- at step `i` the base calls the firmware, which is to come back to the label `l` -/
def Call (p : Nat → Real) (i l : Nat) : Prop := (pcOf (p i).cpu = B.gate) ∧ (rg (p i).cpu.core.data 15 = place l)
/-- the firmware has answered the order to read or write a block with an error; or the disk is in the old IDE mode, where nothing is written, because the firmware's driver may not see its errors -/
def Failed (p : Nat → Real) (m e : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (((pcOf (p i).cpu = B.gate) ∧ (∃ (k : Nat), rg (p i).cpu.core.data 0 = B.firm.read k ∨ rg (p i).cpu.core.data 0 = B.firm.write k) ∧ (rg (p (i + 1)).cpu.core.data 0 ≠ 0)) ∨
  ((Call p i 236) ∧ (ld8 (memOf (p (i + 1)).cpu) (_root_.Code.V + 12352) = 0x42b526d35e948fe3)))
/-- the firmware does not find disk `d` any more, or finds another one in its place -/
def Gone (p : Nat → Real) (d m e : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (Call p i 267 ∨ Call p i 268) ∧ ¬ ((rg (p (i + 1)).cpu.core.data 0 = 0) ∧ (ld8 (memOf (p (i + 1)).cpu) (_root_.Code.V + 12288) = B.firm.this d))
/-- a program of nano has begun, and needs more memory for its input than there is -/
def Full (comp : Nat → CompiledA) (p : Nat → Real) (m e : Nat) : Prop := ∃ (i k : Nat), (m ≤ i) ∧ (i < e) ∧ (k < 6) ∧ (pcOf (p i).cpu = Pr.at' k) ∧ (_root_.Code.TOP - WORK < memoryNeeded (comp k) (Base.slice (memOf (p i).cpu) _root_.Code.W (rg (p i).cpu.core.data 6).toNat))
/-- a fault: the numbers below 32, but for 15 (no fault) and 2, 8, 18 (no program can cause them) -/
def Fault (n : Nat) : Prop := (n < 32) ∧ (n ≠ 15) ∧ (n ≠ 2) ∧ (n ≠ 8) ∧ (n ≠ 18)
/-- **process `j` has come back at `s`; so it goes on**: one of these, at a later step -/
inductive Served (fails gone full : Prop) (b : Sys.State) (d j : Nat) (s : Sys.State) (r : Real) : Prop
  /-- a request: the answer, as `Right` says -/
  | answered (v : Sys.State) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 ≠ 0 → Sys.kept s.mem j 0 ≠ 4 → Enters j v r → Right fails d j s v → Served fails gone full b d j s r
  /-- an interrupt: it goes on as it was -/
  | on (v : Sys.State) : Sys.kept s.mem j 18 ≠ 128 → (32 ≤ Sys.kept s.mem j 18 ∨ Sys.kept s.mem j 18 = 15) → Enters j v r → Sys.Quiet s v → Served fails gone full b d j s r
  /-- the new program runs, with its bytes, its input and its rights -/
  | started (v : Sys.State) (code c input n : Nat) (q : Sandbox.Rights) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 = 4 → Asked j s.mem code c input n q → Fine j s.mem code c input n q → Enters (j + 1) v r → (v.disk = s.disk) → (table v.mem (ROW (j + 1)) = q) →
      (Sys.slice v.mem (MEM (j + 1)) c = Sys.slice s.mem (lay j code) c) → (Sys.slice v.mem (MEM (j + 1) + 0x200000) n = Sys.slice s.mem (lay j input) n) → (Sys.kept v.mem (j + 1) 16 = 0x80000000) → (Sys.kept v.mem (j + 1) 6 = n) → Served fails gone full b d j s r
  /-- it is not started: an error, and nothing changes -/
  | not_started (v : Sys.State) (e : Nat) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 = 4 → (∀ (code c input n : Nat) (q : Sandbox.Rights), Asked j s.mem code c input n q → ¬ Fine j s.mem code c input n q) → Enters j v r → (v.disk = s.disk) → (0 < e) → (e < 4096) → Says j s v (err e) noByte → Served fails gone full b d j s r
  /-- it has ended, or a fault has ended it, and its parent goes on: 0 in rax, in rdx how it ended -/
  | ended (v : Sys.State) : 0 < j → ((Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 0) ∨ Fault (Sys.kept s.mem j 18)) → Enters (j - 1) v r → (v.disk = s.disk) → (Sys.kept v.mem (j - 1) 0 = 0) → (Sys.kept v.mem (j - 1) 2 = if Sys.kept s.mem j 18 = 128 then Sys.kept s.mem j 7 % 256 else 256) → Served fails gone full b d j s r
  /-- the first process has ended, or a fault has ended it: the prompt is back -/
  | finished : j = 0 → ((Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 0) ∨ Fault (Sys.kept s.mem j 18)) → Ended b r → r.disks = s.disk → Served fails gone full b d j s r
  /-- its time is over, and the prompt is back -/
  | late : 32 ≤ Sys.kept s.mem j 18 → Late s.mem j → Ended b r → r.disks = s.disk → Served fails gone full b d j s r
  /-- a key has ended the command: Ctrl+C lay there; the prompt is back -/
  | key (t : Sys.State) : 32 ≤ Sys.kept s.mem j 18 → Sys.Rounds b t → (phase t = 11 ∨ phase t = 12) → n8 t.mem (CEL + 16) = 3 → t.disk = s.disk → Ended b r → r.disks = s.disk → Served fails gone full b d j s r
  /-- the machine has stopped itself: the processor reported an error that cannot come from a program -/
  | broken : Sys.kept s.mem j 21 % 4 ≠ 3 ∨ Sys.kept s.mem j 18 = 2 ∨ Sys.kept s.mem j 18 = 8 ∨ Sys.kept s.mem j 18 = 18 → Bytes.Stopped r → Served fails gone full b d j s r
  /-- the machine has stopped itself: our disk is no longer there -/
  | gone : gone → Bytes.Stopped r → Served fails gone full b d j s r
  /-- the machine has stopped itself: one of nano's programs has too little memory -/
  | full : full → Bytes.Stopped r → Served fails gone full b d j s r
/-! ## The promises -/
/-- a command was typed: at step `m` Enter is pressed, and the line means: run the file `name` with the rights `k` -/
def Typed (p : Nat → Real) (m : Nat) (b s : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) : Prop := (Sys.Entered b s k name ws) ∧ (Stands b s (p m))
structure Promises (comp : Nat → CompiledA) (N : Nat → Real → Real → Prop) (s : X86KState) : Prop where
  /-- NEVER: at each step, whatever is typed and whatever a program does: no block changes that the limits on the disk do not give; and the machine does nothing that is not foreseen -/
  never : ∀ (d : Disks) (n : Nat) (p : Nat → Real), Run N s d n p → (letI S : Scope := allowed d; Alive True (p n)) ∧ (Kept d (p n).disks)
  /-- TYPED: until the prompt is back only blocks change that were typed as `w:` -/
  typed : ∀ (d : Disks) (n : Nat) (p : Nat → Real), Run N s d n p → ∀ (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)), m ≤ n → Typed p m b t k name ws →
    Until (n - m) (fun i => p (m + i)) (fun r => Within b.disk k t.disk r.disks) (fun r => (Ended b r) ∧ (Within b.disk k t.disk r.disks))
  /-- BLIND: two machines that differ only in blocks that were not typed as `r:` (and not in blocks 0 and 1 and partition 1) are in the same state at each step until the prompt is back: a program learns nothing of those blocks -/
  blind : ∀ (d : Disks) (n : Nat) (p : Nat → Real), Run N s d n p → ∀ (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)), m ≤ n → Typed p m b t k name ws →
    ∀ (q : Nat → Real), Alike (Sys.shared t k) (n8 t.mem (CEL + 72)) (p m) (q m) → (∀ (i : Nat), m ≤ i → i < n → N i (q i) (q (i + 1))) →
    ∃ (e : Nat), (m ≤ e) ∧ ((e = n) ∨ ((e ≤ n) ∧ (Ended b (p e)))) ∧ (∀ (i : Nat), m ≤ i → i ≤ e → Alike (Sys.shared t k) (n8 t.mem (CEL + 72)) (p i) (q i))
  /-- SERVES: each time a process comes back to `sys`, it gets its answer, in every run in which the firmware comes back from its calls, and the programs to us (the clock sees to that): a run without an end -/
  serves : ∀ (d : Disks) (p : Nat → Real), (∀ (n : Nat), Run N s d n p) → ∀ (m j : Nat) (b t : Sys.State), Sys.Start b → Stands b t (p m) → phase t = 8 → n8 t.mem (CEL + 112) = j →
    ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; Served (Failed p m e) (Gone p d' m e) (Full comp p m e) b d' j t (p e))
/-! ## Three of the four, from what is proved -/
variable {P : X → State MachineData → State MachineData} {phys : Nat} {src : Nat → List UInt8} {comp : Nat → CompiledA} {N : Nat → Real → Real → Prop} {s : X86KState}
theorem Believed.next (A : Believed P phys src comp N s) {k : Nat} {r r' : Real} (h : N k r r') : Next r r' := by
  obtain ⟨c, d⟩ := r; obtain ⟨c', d'⟩ := r'
  by_cases g : pcOf c = B.gate
  · exact .gate g (A.gate k _ _ h g)
  by_cases b : pcOf c = B.boss
  · obtain ⟨e, x⟩ := A.enter k _ _ h b; dsimp only at e x; subst x; exact .enter b e
  by_cases b' : pcOf c = B.boss + 16
  · obtain ⟨e, x⟩ := A.begun k _ _ h b'; dsimp only at e x; subst x; exact .begun b' e
  · obtain ⟨e, x⟩ := A.code k _ _ h g b b'; dsimp only at e x; subst x; exact .instr e
/-- the box of a process, no longer assumed -/
theorem Believed.box (A : Believed P phys src comp N s) : Boxed (Boots.firm) := Level.boxed_ride A.own A.wide (F := Boots.firm) A.ring
theorem Believed.loaded (A : Believed P phys src comp N s) : Loaded src comp s := ⟨A.room, A.first, A.programs, A.away, A.regs.1, A.regs.2.1, A.regs.2.2.1, A.regs.2.2.2.1, A.regs.2.2.2.2, A.name, A.table, A.box⟩
theorem Believed.twins (A : Believed P phys src comp N s) (m : Nat) : Twins (fun k => N (m + k)) := ⟨fun _ _ _ h => A.next h, fun k => A.same (m + k)⟩
theorem Believed.path (A : Believed P phys src comp N s) {d : Disks} {n : Nat} {p : Nat → Real} (R : Run N s d n p) : Path n p := fun k hk => A.next (R.2 k hk)
theorem Believed.path_from (A : Believed P phys src comp N s) {d : Disks} {n : Nat} {p : Nat → Real} (R : Run N s d n p) (m : Nat) (hm : m ≤ n) : (Path (n - m) (fun i => p (m + i))) ∧ ((p m).cpu.code = s.code) :=
  ⟨fun k hk => A.next (R.2 (m + k) (by omega)), codes (by rw [R.1]) (A.path R) m hm⟩
theorem one_never (A : Believed P phys src comp N s) (d : Disks) (n : Nat) (p : Nat → Real) (R : Run N s d n p) : (letI S : Scope := allowed d; Alive True (p n)) ∧ (Kept d (p n).disks) :=
  letI S : Scope := allowed d; kraken_never A.loaded d n p R.1 (A.path R) n (Nat.le_refl n)
theorem one_typed (A : Believed P phys src comp N s) (d : Disks) (n : Nat) (p : Nat → Real) (R : Run N s d n p) (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) (hm : m ≤ n) (T : Typed p m b t k name ws) :
    Until (n - m) (fun i => p (m + i)) (fun r => Within b.disk k t.disk r.disks) (fun r => (Ended b r) ∧ (Within b.disk k t.disk r.disks)) := by
  obtain ⟨E, c, H, I⟩ := T; obtain ⟨h1, h2⟩ := A.path_from R m hm
  exact kraken_typed_line A.programs A.away A.box E (.inl rfl) (.inl rfl) H I h2 h1
theorem one_blind (A : Believed P phys src comp N s) (d : Disks) (n : Nat) (p : Nat → Real) (R : Run N s d n p) (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) (hm : m ≤ n) (T : Typed p m b t k name ws)
    (q : Nat → Real) (a : Alike (Sys.shared t k) (n8 t.mem (CEL + 72)) (p m) (q m)) (hq : ∀ (i : Nat), m ≤ i → i < n → N i (q i) (q (i + 1))) :
    ∃ (e : Nat), (m ≤ e) ∧ ((e = n) ∨ ((e ≤ n) ∧ (Ended b (p e)))) ∧ (∀ (i : Nat), m ≤ i → i ≤ e → Alike (Sys.shared t k) (n8 t.mem (CEL + 72)) (p i) (q i)) := by
  obtain ⟨E, c, H, I⟩ := T; obtain ⟨_, h2⟩ := A.path_from R m hm
  obtain ⟨e, h3, h4⟩ := kraken_blind_line (p := fun i => p (m + i)) (q := fun i => q (m + i)) A.programs A.away A.box (A.twins m) E (.inl rfl) (.inl rfl) H I h2 (n - m) (fun j hj => R.2 (m + j) (by omega)) (fun j hj => hq (m + j) (by omega) (by omega)) a
  refine ⟨m + e, by omega, by rcases h3 with h | ⟨h, g⟩; exact .inl (by omega); exact .inr ⟨by omega, g⟩, fun i h5 h6 => ?_⟩
  have := h4 (i - m) (by omega); rw [show m + (i - m) = i by omega] at this; exact this
/-! ## Two systems that do not do what they should
Both would keep `never`, `typed` and `blind`; `Served` says no to both: one refuses each request, the other ends each program. -/
/-- the first instruction loads a number: ten bytes -/
def tens (l : List _root_.Code.Ins) : Bool := match l with | .num _ _ :: _ => true | _ => false
theorem heads : (tens (behind Code.loop) = true) ∧ (tens (behind Code.stop) = true) ∧ (tens (behind Code.dead) = true) := by decide +kernel
/-- where our own code stands, no process is about to go on -/
theorem Enters.no_code {j : Nat} {v : Sys.State} {r : Real} {l : List _root_.Code.Ins} {c : Cpu} (h : Enters j v r) (A : Away r.cpu.code) (t : tens l = true) : ¬ Is r.cpu l c := fun I => by
  obtain ⟨pre, p, h1, h2⟩ := I.code
  match l, t with
  | .num x y :: l, _ =>
    have m : (p, .num x y) ∈ all := by rw [h1, _root_.Code.places]; simp
    have b := I.room.base _ m 0 (Nat.zero_lt_succ _)
    have e : pcOf r.cpu = UInt64.ofNat p := by unfold pcOf; rw [h2]; rfl
    rw [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at b; dsimp only at b; rw [← e, h.1, A.boss] at b; cases b
theorem Enters.not_ended {b : Sys.State} {j : Nat} {v : Sys.State} {r : Real} (h : Enters j v r) (A : Away r.cpu.code) : ¬ Ended b r := fun ⟨_, I, _⟩ => h.no_code A heads.1 I
theorem Enters.not_stopped {j : Nat} {v : Sys.State} {r : Real} (h : Enters j v r) (A : Away r.cpu.code) : ¬ Stopped r := fun ⟨_, _, o, I⟩ => by
  rcases o with ⟨rfl | rfl, _⟩
  · exact h.no_code A heads.2.1 I
  · exact h.no_code A heads.2.2 I
/-- process `j` asks for a block that it may read, and wants it in its own memory -/
def Allowed (j : Nat) (s : Sys.State) : Prop := (Sys.kept s.mem j 18 = 128) ∧ (Sys.kept s.mem j 0 = 1) ∧ (Sandbox.may (table s.mem (ROW j)).read (Sys.kept s.mem j 7)) ∧ (Its true (Sys.kept s.mem j 6) 512)
/-- **a system that refuses**: a process goes on, whatever process it is, and has not got 0 and the block -/
theorem refuses_bad {gone full : Prop} {b : Sys.State} {d j : Nat} {s v : Sys.State} {r : Real} (q : Allowed j s) (A : Away r.cpu.code) (E : Enters j v r) (no : Sys.kept v.mem j 0 ≠ 0) : ¬ Served False gone full b d j s r := by
  obtain ⟨q1, q2, q3, q4⟩ := q; intro h
  cases h with
  | answered v' _ _ _ e h =>
    obtain ⟨_, x | ⟨f, _⟩⟩ := h.read q2 q3 q4
    · have := x.1.1; rw [e.2.2.1, ← E.2.2.1] at this; exact no this
    · exact f
  | on _ n => exact n q1
  | started _ _ _ _ _ _ _ n => rw [q2] at n; cases n
  | not_started _ _ _ n => rw [q2] at n; cases n
  | ended _ _ n => rcases n with ⟨_, n⟩ | n; rw [q2] at n; cases n; unfold Fault at n; omega
  | finished _ _ e => exact E.not_ended A e
  | late _ _ e => exact E.not_ended A e
  | key _ _ _ _ _ _ e => exact E.not_ended A e
  | broken _ e => exact E.not_stopped A e
  | gone _ e => exact E.not_stopped A e
  | full _ e => exact E.not_stopped A e
/-- **a system that ends the program**: the prompt is back, and it was neither the time nor a key -/
theorem ends_bad {fails gone full : Prop} {b : Sys.State} {d j : Nat} {s : Sys.State} {r : Real} (q : Allowed j s) (A : Away r.cpu.code) (E : Ended b r) (time : ¬ Late s.mem j) (key : ∀ (t : Sys.State), Sys.Rounds b t → n8 t.mem (CEL + 16) ≠ 3) (there : ¬ gone) (room : ¬ full)
    (ring3 : Sys.kept s.mem j 21 % 4 = 3) : ¬ Served fails gone full b d j s r := by
  obtain ⟨q1, q2, _, _⟩ := q; intro h
  cases h with
  | answered _ _ _ _ e => exact e.not_ended A E
  | on _ n => exact n q1
  | started _ _ _ _ _ _ _ n => rw [q2] at n; cases n
  | not_started _ _ _ n => rw [q2] at n; cases n
  | ended _ _ n => rcases n with ⟨_, n⟩ | n; rw [q2] at n; cases n; unfold Fault at n; omega
  | finished _ n => rcases n with ⟨_, n⟩ | n; rw [q2] at n; cases n; unfold Fault at n; omega
  | late _ n => exact time n
  | key t _ h _ n => exact key t h n
  | broken n => omega
  | gone n => exact there n
  | full n => exact room n
end
end Sand.Bytes
