-- SPDX-License-Identifier: GPL-2.0-only
import Joined
import Hits
import Deals
import Rounded
/-! # The sandbox in one statement
`Believed`: everything that is not proved, each line marked. `Promises`: what follows. The machine is Kraken's x86-64 with its disks; `N k` is what step `k` may do, with all that comes from outside in it: a key, the clock, what the firmware answers.
- *proved for our image*: a theorem about the bytes that run.
- *tested*: compared in QEMU, by the script named.
- *believed of the processor*, *believed of the firmware*: from the manual, and seen in QEMU only. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (State Wide Rides)
open Deal (Its Says Fresh Older Fine Late Fault Given)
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
  /-- nothing about the world, only what the word `poor` is to mean: program `k` gives up on `x` -/
  poor : ∀ (k : Nat), k < 6 → ∀ (x : List UInt8), x.length ≤ 1048576 → Pr.poor k x → semOf (src k) (comp k) x = none
  /-- tested (every start): how entry.S begins: our memory is there, the registers have the firmware's tables, and our code is not where the firmware and around.S lie -/
  room : Room s
  first : pcOf s = UInt64.ofNat _root_.Code.START
  away : Away s.code
  regs : (rg s.core.data 12 = B.add) ∧ (rg s.core.data 6 = B.boot) ∧ (rg s.core.data 14 = B.gate) ∧ (rg s.core.data 13 = B.system) ∧ (rg s.core.data 7 = B.copy)
  name : Base.slice (memOf s) Code.BLOCKS 16 = BLOCK_GUID
  table : ∀ (k : Nat), k < 6 → ld8 (memOf s) (Code.TABLE + 8 * k) = Pr.at' k
/-- a run of `n` steps from the start; `∀ n`: one without an end -/
def Run (N : Nat → Real → Real → Prop) (s : X86KState) (d : Disks) (n : Nat) (p : Nat → Real) : Prop := (p 0 = ⟨s, d⟩) ∧ (∀ (k : Nat), k < n → N k (p k) (p (k + 1)))
/-- **assumed for `serves` and `starts` only; believed of both**: the run goes on and on: the firmware comes back from each call, and each process comes back to us, by a request, a fault, or an interrupt, at the latest that of the clock. That our own code always has a next step is no part of it: it is proved (`never`) -/
def Unending (N : Nat → Real → Real → Prop) (s : X86KState) (d : Disks) (p : Nat → Real) : Prop := ∀ (n : Nat), Run N s d n p
/-- at `r` the base is at the head of its loop, and the memory of `sys` is that of the state `t`, reached from the start `b` -/
def Stands (b t : Sys.State) (r : Real) : Prop := ∃ (c : Cpu), (Turn b t r.disks c) ∧ (Is r.cpu (behind Code.loop) c)
/-- process `j` is about to go on, with the memory and the disks of `v` -/
def Enters (j : Nat) (v : Sys.State) (r : Real) : Prop := (pcOf r.cpu = B.boss) ∧ (Question (PRC j) (TAB j) (cpuOf r.cpu)) ∧ (v.mem = view (memOf r.cpu)) ∧ (v.disk = r.disks)
/-! What may go wrong outside of us, each with the step `i` of the run at which one sees it -/
/-- `Failed`, `Gone`: see Hits.lean. Here: the machine has stopped, and its last order was: run program `k` of nano on these `n` bytes (`Order`, proofs/Called.lean); and the program gives up on them: it needs more memory than there is, or a list in it gets too long (`semOf`, nano's) -/
def Full (src : Nat → List UInt8) (comp : Nat → CompiledA) (r : Real) : Prop := ∃ (k n : Nat), (k < 6) ∧ (n ≤ 1048576) ∧ (Order (memOf r.cpu) k n) ∧ (semOf (src k) (comp k) (Base.slice (view (memOf r.cpu)) 0 n) = none)
/-- **the way to the file `name` is too long**: the program `fat` asks for 1938 sectors of partition 1 (`D`), one after the other, and has not seen all it needs (`Sys.Way`, proofs/Found.lean). This is a matter of the disk alone: no system can bring it about, and one can look before one starts -/
def Long (D : Nat → List UInt8) (name : List UInt8) : Prop := ∃ (read : List Nat), (Sys.Way D (Sandbox.entry name) read) ∧ (1938 ≤ read.length)
/-- **the key `k` was found** between the steps `m` and `e`: the firmware has reported it, and it is not Ctrl+C (number and letter: `strokeOf`, proofs/Disks.lean) -/
def Reported (p : Nat → Real) (m e k : Nat) : Prop := (Struck p m e k) ∧ (k / 65536 ≠ 3)
/-- `n` times 50 ms have passed between the steps `m` and `e`, one after the other (`Rested`, Hits.lean) -/
inductive Paused (p : Nat → Real) (m : Nat) : Nat → Nat → Prop
  | none (e : Nat) : m ≤ e → Paused p m e 0
  | more (i e n : Nat) : Paused p m i n → Rested p i e → Paused p m e (n + 1)
/-- **nobody has pressed a key for `w` ms**: 50 ms have passed `n` times, `w` ≤ 50 · `n`, and then, at step `i`, `sys` has looked, and the firmware has reported 0: no key -/
def Silent (p : Nat → Real) (b : Sys.State) (m e w : Nat) : Prop := ∃ (i n : Nat) (t : Sys.State), (i < e) ∧ (Paused p m i n) ∧ (w ≤ 50 * n) ∧ (Stands b t (p i)) ∧ (phase t = 12) ∧ (n8 t.mem (CEL + 16) = 0) ∧ (Struck p m i 0)
/-- **process `j` has come back at `s`; so it goes on**: one of these, at a later step -/
inductive Served (fails : Prop) (found : Nat → Prop) (silent gone full : Prop) (b : Sys.State) (d j : Nat) (s : Sys.State) (r : Real) : Prop
  /-- a request: the answer, as `Right` says; and one that waits for a key gets none before the firmware was asked in this round or a later one, and what it said was not Ctrl+C (`Reported`; 0: no key) -/
  | answered (v : Sys.State) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 ≠ 0 → Sys.kept s.mem j 0 ≠ 4 → Enters j v r → Deal.Right fails found silent d j s v → (Sys.kept s.mem j 0 = 6 → Deal.MayWait s.mem j → ∃ (k : Nat), found k) → Served fails found silent gone full b d j s r
  /-- an interrupt: it goes on as it was -/
  | on (v : Sys.State) : Sys.kept s.mem j 18 ≠ 128 → (32 ≤ Sys.kept s.mem j 18 ∨ Sys.kept s.mem j 18 = 15) → Enters j v r → Sys.Quiet s v → Served fails found silent gone full b d j s r
  /-- the new program begins: `Fresh`, with the bytes, the input and the rights that were asked for; for those before it nothing has changed -/
  | started (v : Sys.State) (code c input n : Nat) (q : Sandbox.Rights) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 = 4 → Deal.Asked j s.mem code c input n q → Fine j s.mem code c input n q → Enters (j + 1) v r → (v.disk = s.disk) →
      Fresh (j + 1) (Sys.slice s.mem (lay j code) c) (Sys.slice s.mem (lay j input) n) q v → Older j s v → Served fails found silent gone full b d j s r
  /-- it is not started: an error, and nothing changes -/
  | not_started (v : Sys.State) (e : Nat) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 = 4 → (∀ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j s.mem code c input n q → ¬ Fine j s.mem code c input n q) → Enters j v r → (v.disk = s.disk) → (0 < e) → (e < 4096) → Says j s v (Deal.err e) (Deal.note j) → Served fails found silent gone full b d j s r
  /-- it has ended, or a fault has ended it, and its parent goes on: 0 in rax, in rdx how it ended -/
  | ended (v : Sys.State) : 0 < j → ((Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 0) ∨ Fault (Sys.kept s.mem j 18)) → Enters (j - 1) v r → (v.disk = s.disk) → (Sys.kept v.mem (j - 1) 0 = 0) → (Sys.kept v.mem (j - 1) 2 = if Sys.kept s.mem j 18 = 128 then Sys.kept s.mem j 7 % 256 else 256) →
      (∀ (i : Nat), (PRC 0 ≤ i ∧ i < PRC j) ∨ (MEM 0 ≤ i ∧ i < MEM j) → (i < PRC (j - 1) + 832 ∨ PRC (j - 1) + 840 ≤ i) → (i < PRC (j - 1) + 848 ∨ PRC (j - 1) + 856 ≤ i) → v.mem i = s.mem i) → Served fails found silent gone full b d j s r
  /-- the first process has ended, or a fault has ended it: the prompt is back -/
  | finished : j = 0 → ((Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 0) ∨ Fault (Sys.kept s.mem j 18)) → Ended b r → r.disks = s.disk → Served fails found silent gone full b d j s r
  /-- its time is over, and the prompt is back -/
  | late : 32 ≤ Sys.kept s.mem j 18 → Late s.mem j → Ended b r → r.disks = s.disk → Served fails found silent gone full b d j s r
  /-- a key has ended the command: Ctrl+C lay there; the prompt is back -/
  | key (t : Sys.State) : 32 ≤ Sys.kept s.mem j 18 → Sys.Rounds b t → (phase t = 11 ∨ phase t = 12) → n8 t.mem (CEL + 16) / 65536 = 3 → t.disk = s.disk → Ended b r → r.disks = s.disk → Served fails found silent gone full b d j s r
  /-- the machine has stopped itself: our disk is no longer there -/
  | gone : gone → Bytes.Stopped r → Served fails found silent gone full b d j s r
  /-- the machine has stopped itself: one of nano's programs has too little memory -/
  | full : full → Bytes.Stopped r → Served fails found silent gone full b d j s r
/-- **what comes of a process that goes on at step `e`**: `sys` gets to it again. At a later step a round begins with this process, which has come back: the memory of all processes, their contexts and rights are as `ring` has left them, which began with what was there at step `e`; no disk has changed; and what `sys` has noted of the clock stays (`Home9`, proofs/Returns.lean). Or the machine has stopped itself, as above -/
def Later (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (d : Nat) (b : Sys.State) (e : Nat) : Prop := ∀ (j : Nat) (v : Sys.State), Enters j v (p e) →
  ∃ (e' : Nat), (e < e') ∧ ((∃ (t : Sys.State), (Stands b t (p e')) ∧ (Home9 j v.mem v.disk t)) ∨ ((Bytes.Stopped (p e')) ∧ (Gone p d e e' ∨ Full src comp (p e'))))
/-- **when the time of the command begins**: process `j` has come back at `s`, and one goes on with `v`. Cell 15 is where `sys` notes this; 0: not yet. At the first request or interrupt it notes the clock that came with it (place 22 of the context); what is noted then stays; but behind a wait for a key it is 0 again, so the time begins anew; and the unit of time (cell 6) stays. `Late` asks for these two cells: so nobody hears "the time is over" before 200 units have gone since the first request -/
def Counted (j : Nat) (s v : Sys.State) : Prop := (n8 v.mem (CEL + 120) = if Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 6 ∧ Deal.MayWait s.mem j then 0 else if 32 ≤ Sys.kept s.mem j 18 ∧ n8 s.mem (CEL + 120) = 0 then Sys.kept s.mem j 22 else n8 s.mem (CEL + 120)) ∧ (n8 v.mem (CEL + 48) = n8 s.mem (CEL + 48))
/-- **what becomes of `keys:`** where a process goes on: the right (cell 28) is as it was; and each key that `sys` keeps then it has kept before, or it was found now -/
def KeysStay (found : Nat → Prop) (s v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = n8 s.mem (CEL + 224)) ∧ (∀ (k : Nat), (k ≠ 0) → Deal.Lay v.mem k → (Deal.Lay s.mem k) ∨ (found k))
/-- at the start of a command: the right is there only if `keys:` was typed, and no key is kept: none that was pressed before -/
def KeysBegin (k : Sandbox.Rights) (v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = if k.keys = true then 1 else 0) ∧ (∀ (i : Nat), (i < 8) → n8 v.mem (CEL + 256 + 8 * i) = 0)
/-! ## The promises -/
/-- a command was typed: at step `m` Enter is pressed, and the line means: run the file `name` with the rights `k` -/
def Typed (p : Nat → Real) (m : Nat) (b s : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) : Prop := (Sys.Entered b s k name ws) ∧ (Stands b s (p m))
/-- what comes of a typed line, at a later step: the program `f` begins, with the words of the line and the rights `k`, and its time has not begun yet (`Unmarked`: `sys` notes it at the first request or interrupt), and the unit of time (cell 6) is the one that stood there when Enter was pressed; or it could not be read, and why -/
inductive Started (fails gone full long : Prop) (b : Sys.State) (f : List UInt8) (k : Sandbox.Rights) (ws : List (List UInt8)) (t : Sys.State) (r : Real) : Prop
  | begins (v : Sys.State) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → (KeysBegin k v) → Started fails gone full long b f k ws t r
  | long : long → Ended b r → r.disks = t.disk → Started fails gone full long b f k ws t r
  | stopped : (fails ∨ gone ∨ full) → Bytes.Stopped r → r.disks = t.disk → Started fails gone full long b f k ws t r
/-- why the machine has stopped in the round `t`, which began at step `m`: the disk has failed or is gone; a program of nano has given up; one of the two that check the page tables and the gates at the start says no to them (it gives nothing); or `sys` itself gave up or asked for what there is not (`Refuses`, proofs/Rounded.lean) -/
def Reason (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (m e : Nat) (t : Sys.State) : Prop := (Failed p m e) ∨ (∃ (i : Nat), Gone p i m e) ∨ (Full src comp (p e)) ∨
  (∃ (k n : Nat), (k = 4 ∨ k = 5) ∧ (n ≤ 1048576) ∧ (Order (memOf (p e).cpu) k n) ∧ (Pr.sem k (Base.slice (view (memOf (p e).cpu)) 0 n) = [])) ∨ (Refuses t)
/-- **one unit of time for ever**: in each round but the first, cell 6 is the number that the base has left at 0x1300008 before the first (`b`): how many ticks of the clock it has counted in 50 ms of the firmware. So no round changes it. That this number is right is not said -/
def OneUnit (b t : Sys.State) : Prop := phase t ≠ 0 → n8 t.mem (CEL + 48) = n8 b.mem 0x1300008
/-- a round of `sys` stands at step `m`; so at a later step the next one does, which comes from it by the records of `sys` (`Round`). If `sys` stands there in state 3, where it looks at a key (cell 2, `keyOf`), then the firmware has reported this key since the round before. That the letters of the line are these keys, one after the other, is `keys_line` (proofs/Keyed.lean). Or the machine has stopped, and why -/
def Follows (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (m : Nat) (b t : Sys.State) : Prop := ∃ (e : Nat), (m < e) ∧ ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e)) ∧ (phase t' = 3 → Pressed p m e (Sys.Keyed.keyOf t'))) ∨ ((Bytes.Stopped (p e)) ∧ (Reason src comp p m e t)))
/-- **the machine stands right behind one of six calls at the start, and what came back is an answer with which it does not go on** (`Bad`, proofs/Began.lean): the firmware gives no memory, no list of the disks or more than 600, does not say what a disk can do, or does not wait; or `begin` of around.S says that the processor lacks something -/
def Denied (r : Real) : Prop := ∃ (n : Nat) (c : Cpu), (Is r.cpu (behind n) c) ∧ (Bad n c)
/-- the first round stands, with the disks as they were; or the machine has stopped before it, because of such an answer, or because the program for `sys` gave up on its first input -/
def Opens (src : Nat → List UInt8) (comp : Nat → CompiledA) (d : Disks) (p : Nat → Real) : Prop := (∃ (e : Nat) (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Stands b b (p e))) ∨ (∃ (e : Nat), (Bytes.Stopped (p e)) ∧ ((∃ (i : Nat), (i ≤ e) ∧ (Denied (p i))) ∨ (Full src comp (p e))))
structure Promises (src : Nat → List UInt8) (comp : Nat → CompiledA) (N : Nat → Real → Real → Prop) (s : X86KState) : Prop where
  /-- NEVER: at each step, whatever is typed and whatever a program does: no block changes that the limits on the disk do not give; and the machine does nothing that is not foreseen -/
  never : ∀ (d : Disks) (n : Nat) (p : Nat → Real), Run N s d n p → (letI S : Scope := allowed d; Alive True (p n)) ∧ (Kept d (p n).disks)
  /-- STANDS: what the lines below ask for (`Stands`) is there, in every run without an end: the first round of `sys` stands, and behind each round that stands the next one, for ever, or the machine has stopped, and why; and a key at which `sys` looks is one that the firmware has reported; and the unit of time is the same in all of them -/
  stands : ∀ (d : Disks) (p : Nat → Real), Unending N s d p → (Opens src comp d p) ∧ (∀ (m : Nat) (b t : Sys.State), Sys.Start b → Stands b t (p m) → (OneUnit b t) ∧ (Follows src comp p m b t))
  /-- TYPED: until the prompt is back only blocks change that were typed as `w:` -/
  typed : ∀ (d : Disks) (n : Nat) (p : Nat → Real), Run N s d n p → ∀ (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)), m ≤ n → Typed p m b t k name ws →
    Until (n - m) (fun i => p (m + i)) (fun r => Within b.disk k t.disk r.disks) (fun r => (Ended b r) ∧ (Within b.disk k t.disk r.disks))
  /-- BLIND: two machines that differ only in blocks that were not typed as `r:` (and not in blocks 0 and 1 and partition 1) are in the same state at each step until the prompt is back: a program learns nothing of those blocks -/
  blind : ∀ (d : Disks) (n : Nat) (p : Nat → Real), Run N s d n p → ∀ (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)), m ≤ n → Typed p m b t k name ws →
    ∀ (q : Nat → Real), Alike (Sys.shared t k) (n8 t.mem (CEL + 72)) (p m) (q m) → (∀ (i : Nat), m ≤ i → i < n → N i (q i) (q (i + 1))) →
    ∃ (e : Nat), (m ≤ e) ∧ ((e = n) ∨ ((e ≤ n) ∧ (Ended b (p e)))) ∧ (∀ (i : Nat), m ≤ i → i ≤ e → Alike (Sys.shared t k) (n8 t.mem (CEL + 72)) (p i) (q i))
  /-- SERVES: each time a process comes back to `sys`, it gets its answer, its time counts from its first request on, and anew from each wait for a key (`Counted`), no key comes from elsewhere (`KeysStay`), and whatever process then goes on comes back, too: in every run in which the firmware comes back from its calls, and the programs to us (the clock sees to that): a run without an end. At the start each block has 512 bytes; that it keeps them is proved -/
  serves : ∀ (d : Disks) (p : Nat → Real), (∀ (i q : Nat), (d i q).length = 512) → Unending N s d p → ∀ (m j : Nat) (b t : Sys.State), Sys.Start b → Stands b t (p m) → phase t = 8 → n8 t.mem (CEL + 112) = j →
    ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; (Served (Failed p m e) (Reported p m e) (Silent p b m e (Sys.kept t.mem j 7)) (Gone p d' m e) (Full src comp (p e)) b d' j t (p e)) ∧ (Later src comp p d' b e) ∧ (∀ (i : Nat) (v : Sys.State), Enters i v (p e) → (Counted j t v) ∧ (KeysStay (Reported p m e) t v)))
  /-- STARTS: if partition 1 has the program that was typed (`Sandbox.program`, spec/Program.lean: a file in its first directory, 1 byte to 1 MiB) and the rights may be given, then it begins -/
  starts : ∀ (d : Disks) (p : Nat → Real), (∀ (i q : Nat), (d i q).length = 512) → Unending N s d p → ∀ (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) (f : List UInt8), Typed p m b t k name ws → Given t k → Sandbox.program (Sys.blocks1 t) (Sys.part1 t) name = some f →
    ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; (Started (Failed p m e) (Gone p d' m e) (Full src comp (p e)) (Long (Sys.part1 t) name) b f k ws t (p e)) ∧ (Later src comp p d' b e))
/-! ## Three of the six, from what is proved. `stands` is in Stood.lean, `serves` in Serves.lean, `starts` in Begins.lean -/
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
/-! ## Four systems that do not do what they should
All of them would keep `never`, `typed` and `blind`. One refuses each request, one ends each program: `Served` says no to both. One never starts a program: `Started` says no. One leaves something of an earlier program: `Fresh` says no, for the first process of a command as for a child. -/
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
theorem refuses_bad {silent gone full : Prop} {found : Nat → Prop} {b : Sys.State} {d j : Nat} {s v : Sys.State} {r : Real} (q : Allowed j s) (A : Away r.cpu.code) (E : Enters j v r) (no : Sys.kept v.mem j 0 ≠ 0) : ¬ Served False found silent gone full b d j s r := by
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
  | gone _ e => exact E.not_stopped A e
  | full _ e => exact E.not_stopped A e
/-- **a system that ends the program**: the prompt is back, and it was neither the time nor a key -/
theorem ends_bad {fails silent gone full : Prop} {found : Nat → Prop} {b : Sys.State} {d j : Nat} {s : Sys.State} {r : Real} (q : Allowed j s) (A : Away r.cpu.code) (E : Ended b r) (time : ¬ Late s.mem j) (key : ∀ (t : Sys.State), Sys.Rounds b t → n8 t.mem (CEL + 16) / 65536 ≠ 3) (there : ¬ gone) (room : ¬ full) : ¬ Served fails found silent gone full b d j s r := by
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
  | gone n => exact there n
  | full n => exact room n
/-- **a system that never starts anything**: the prompt is back, and nothing was too long -/
theorem idle_bad {fails gone full long : Prop} {b t : Sys.State} {f : List UInt8} {k : Sandbox.Rights} {ws : List (List UInt8)} {r : Real} (A : Away r.cpu.code) (E : Ended b r) (short : ¬ long) (well : ¬ (fails ∨ gone ∨ full)) : ¬ Started fails gone full long b f k ws t r := fun h => by
  cases h with
  | begins v e => exact e.not_ended A E
  | long l => exact short l
  | stopped w => exact well w
/-- **a system that leaves something in memory**, behind the program's bytes and not in the input or the last page of the code -/
theorem left_bad {j : Nat} {f w : List UInt8} {q : Sandbox.Rights} {v : Sys.State} {i : Nat} (hi : i < 0x4000000) (h1 : f.length ≤ i) (h2 : i < 0x1FF000 ∨ 0x1FF210 ≤ i) (h3 : i < 0x200000 ∨ 0x200000 + w.length ≤ i) (left : v.mem (MEM j + i) ≠ 0) : ¬ Fresh j f w q v := fun F => left (by
  rw [F.mem i hi]; unfold Sys.image; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
/-- **or in a register**: any but the eight that say where its memory lies -/
theorem left_reg_bad {j : Nat} {f w : List UInt8} {q : Sandbox.Rights} {v : Sys.State} {k : Nat} (hk : k < 24) (h : k ∉ [0, 2, 4, 6, 7, 8, 15, 16]) (left : Sys.kept v.mem j k ≠ 0) : ¬ Fresh j f w q v := fun F => left (by
  rw [F.regs k hk]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; unfold Sys.first; simp [h])
end
end Sand.Bytes
