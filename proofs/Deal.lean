-- SPDX-License-Identifier: GPL-2.0-only
import Heeds
import Starts
import Emptied
/-! # What a program may ask, and what it gets
The words of the promises `serves` and `starts` (level/One.lean) that speak of `sys` alone: its memory and the disks, no machine. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay table rightsIn rightsOf)
/-! Process `j` has come back: rax: the request, rdi, rsi: its numbers. `v`: the memory and the disks when a process goes on. -/
def err (n : Nat) : Nat := 2 ^ 64 - n
/-- `n` bytes at `a` lie in one of its areas; `w`: in one that it may write, too -/
def Its (w : Bool) (a n : Nat) : Prop :=
  (0x82000000 ≤ a ∧ a + n ≤ 0x83000000) ∨ (0x88000000 ≤ a ∧ a + n ≤ 0x8AC00000) ∨ (w = false ∧ ((0x80000000 ≤ a ∧ a + n ≤ 0x80200000) ∨ (0x81000000 ≤ a ∧ a + n ≤ 0x81200000)))
instance (w : Bool) (a n : Nat) : Decidable (Its w a n) := by unfold Its; exact inferInstance
/-- **the answer is `x`**; but for rax and the bytes of `but`, nothing of any process has changed: no register, no byte of its memory, no right -/
def Says (j : Nat) (s v : Sys.State) (x : Nat) (but : Nat → Prop) : Prop :=
  (Sys.kept v.mem j 0 = x) ∧ (∀ (i : Nat), Sys.Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → ¬ but i → v.mem i = s.mem i)
def noByte (_ : Nat) : Prop := False
/-- one of the up to 8 keys that were kept while it computed (cells 32 to 39; 0: none) -/
def Lay (m : Sys.Mem) (k : Nat) : Prop := ∃ (i : Nat), (i < 8) ∧ (n8 m (CEL + 256 + 8 * i) = k)
/-- such a key, and behind the answer it is no longer in its place: so it is handed over once -/
def Taken (m m' : Sys.Mem) (k : Nat) : Prop := ∃ (i : Nat), (i < 8) ∧ (n8 m (CEL + 256 + 8 * i) = k) ∧ (n8 m' (CEL + 256 + 8 * i) = 0)
/-- process `j` may wait for a key: it has `keys:`, typed or given to it, and it asks for at most 10 seconds -/
def MayWait (m : Sys.Mem) (j : Nat) : Prop := ((rightsOf m j).keys = true) ∧ (Sys.kept m j 7 ≤ 10000)
instance (m : Sys.Mem) (j : Nat) : Decidable (MayWait m j) := by unfold MayWait; exact inferInstance
/-- **the answer is the key `k`**: 1 in rax and the key in rdx: its number, and 65536 times its letter. Nothing else has changed -/
def Hands (j : Nat) (s v : Sys.State) (k : Nat) : Prop :=
  (Sys.kept v.mem j 0 = 1) ∧ (Sys.kept v.mem j 2 = k) ∧ (∀ (i : Nat), Sys.Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → (i < PRC j + 848 ∨ PRC j + 856 ≤ i) → v.mem i = s.mem i)
/-- **what is right.** `d`: our disk. `fails`: the disk has failed (`Failed`). `found k`: since the request the firmware has reported the key `k`, and it is not Ctrl+C. `silent`: `sys` has just looked, there was no key, and it has waited as often for 50 ms as the request asked -/
structure Right (fails : Prop) (found : Nat → Prop) (silent : Prop) (d j : Nat) (s v : Sys.State) : Prop where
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
  /-- FLUSH: 0 or -5 if it may write anything, else -13. That 0 comes only if the disk did it, and -5 only if something went wrong, is tested (test.py), not said here: 22 calls of the firmware, and some of them tell it in a byte of what comes back -/
  flush : Sys.kept s.mem j 0 = 5 → (v.disk = s.disk) ∧ (if (table s.mem (ROW j)).write = [] then Says j s v (err 13) noByte else Says j s v 0 noByte ∨ Says j s v (err 5) noByte)
  /-- WAIT for a key: a key that was kept, or one that was found now; or 0: the time has passed. Without the right -13, for more than 10 seconds -22 -/
  wait : Sys.kept s.mem j 0 = 6 → (v.disk = s.disk) ∧ (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Taken s.mem v.mem k ∨ found k) ∧ Hands j s v k) ∨ (silent ∧ Says j s v 0 noByte)) ∧
    (¬ MayWait s.mem j → Says j s v (if (rightsOf s.mem j).keys = true then err 22 else err 13) noByte)
  /-- ANYTHING ELSE: memory that is not its own, too much to print, a number that there is not: an error, and nothing changes -/
  other : (Sys.kept s.mem j 0 = 1 ∧ ¬ Its true (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Its false (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 3 ∧ ¬ (Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) ∧ Sys.kept s.mem j 6 ≤ 4096)) ∨ (6 < Sys.kept s.mem j 0) →
    (v.disk = s.disk) ∧ (∃ (e : Nat), (0 < e) ∧ (e < 4096) ∧ Says j s v (err e) noByte)
/-- **a new process finds nothing of any program before it**: `f`: its bytes, `w`: its input, `q`: its rights. All 64 MiB of its memory: these bytes from 2 GiB on, the input from 0x81000000 on, in the last page of the code 64 bytes of ours, with which a program of nano ends, and its rights; **0 everywhere else**. All its registers: where its memory lies and how long the input is (`first`, proofs/Image0.lean); **0 in all others**, also in those of x87, SSE and AVX -/
structure Fresh (j : Nat) (f w : List UInt8) (q : Sandbox.Rights) (v : Sys.State) : Prop where
  mem : ∀ (i : Nat), i < 0x4000000 → v.mem (MEM j + i) = Sys.image f w (fun i => v.mem (0x1370000 + i)) (fun i => v.mem (ROW j + i)) i
  regs : ∀ (k : Nat), k < 24 → Sys.kept v.mem j k = Sys.first w.length k
  wide : (n8 v.mem (PRC j + 24) = 0x1F80) ∧ (∀ (i : Nat), i < 832 → ¬ (24 ≤ i ∧ i < 32) → v.mem (PRC j + i) = 0)
  rights : rightsOf v.mem j = q
/-- the 312 bytes of a START, which `sys` notes for itself behind the rights of the parent: no register, and no program sees them -/
def note (j i : Nat) : Prop := PRC j + 1304 ≤ i ∧ i < PRC j + 1616
/-- nothing has changed for the processes 0 to `j` -/
def Older (j : Nat) (s v : Sys.State) : Prop := ∀ (i : Nat), ¬ note j i → (PRC 0 ≤ i ∧ i < PRC (j + 1)) ∨ (TAB 0 ≤ i ∧ i < TAB (j + 1)) ∨ (MEM 0 ≤ i ∧ i < MEM (j + 1)) → v.mem i = s.mem i
/-- START: 312 bytes at rdi say where the new program and its input lie, how long they are, and its rights: the table, and in the last 8 bytes the word, 0 to 3. With more in it, it is no START at all (`NotStarted`): so nobody asks for `screen:`, and no bit that means something later is passed on today -/
structure Asked (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop where
  its : Its false (Sys.kept m j 7) 312
  numbers : (n8 m (lay j (Sys.kept m j 7)) = code) ∧ (n8 m (lay j (Sys.kept m j 7) + 8) = c) ∧ (n8 m (lay j (Sys.kept m j 7) + 16) = input) ∧ (n8 m (lay j (Sys.kept m j 7) + 24) = n)
  few : Sys.Few m (lay j (Sys.kept m j 7) + 32)
  word : n8 m (lay j (Sys.kept m j 7) + 304) ≤ 3
  rights : rightsIn m (lay j (Sys.kept m j 7) + 32) (lay j (Sys.kept m j 7) + 304) = q
/-- it may be started: its bytes are there, they are not too many; and a parent with `share:` gives it nothing that it does not have itself, one without `share:` gives it no right at all -/
def Fine (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop := (j < 3) ∧ (Its false code c) ∧ (Its false input n) ∧ (c ≤ 0x1FF000) ∧ (n ≤ 0x100000) ∧ ((((rightsOf m j).share = true) ∧ (q.partOf (rightsOf m j))) ∨ (q.nothing))
/-- more than 200 units of time have gone since the command began -/
def Late (m : Sys.Mem) (j : Nat) : Prop := let w := fun i => UInt64.ofNat (n8 m (CEL + 8 * i)); (w 15 ≠ 0) ∧ (200 * w 6 < UInt64.ofNat (Sys.kept m j 22) - w 15)
/-- a fault: the numbers below 32, but for 15, which is none, and 2, 8, 18: after those the machine halts for good (`rides_why`, Joined.lean) -/
def Fault (n : Nat) : Prop := (n < 32) ∧ (n ≠ 15) ∧ (n ≠ 2) ∧ (n ≠ 8) ∧ (n ≠ 18)
/-- the rights `k` may be given: they lie within the limits, and what is to be written are whole physical sectors of the disk (cell 27: how many blocks one has, 26: the first that begins one) -/
def Given (t : Sys.State) (k : Sandbox.Rights) : Prop := (k.within (table t.mem Sys.LIM)) ∧ (∀ x ∈ k.write, (n8 t.mem (CEL + 216) ≠ 0) ∧ (n8 t.mem (CEL + 208) ≤ x.first) ∧ ((x.first - n8 t.mem (CEL + 208)) % n8 t.mem (CEL + 216) = 0) ∧ (x.count % n8 t.mem (CEL + 216) = 0))
/-! ## One round of `sys` for each case
Statements only; they are proved in Deals.lean (`Deal.rounds`). `s`: process `j` has come back. Each says which process goes on in this round, and what then lies in memory (`v`), whatever the disk did. The machine is not in them. -/
/-- it asks for a key, or more than one unit of time has gone since `sys` last looked for one: it looks first, and the answer comes in the next round -/
def Due (m : Sys.Mem) (j : Nat) : Prop := let w := fun i => UInt64.ofNat (n8 m (CEL + 8 * i)); (Sys.kept m j 0 = 6) ∨ ((w 15 ≠ 0) ∧ (w 6 < UInt64.ofNat (Sys.kept m j 22) - w 16))
/-- process `j` has asked for something (`int 0x80`), but not for a key (`WaitRound`), and the answer comes in this round: `sys` stands behind record 9 (8), or behind the look for a key, and it was not Ctrl+C (12) -/
structure Asks (b s : Sys.State) (j : Nat) : Prop where
  start : Sys.Start b
  rounds : Sys.Rounds b s
  who : n8 s.mem (CEL + 112) = j
  why : Sys.kept s.mem j 18 = 128
  ring : Sys.kept s.mem j 21 % 4 = 3
  full : ∀ (e : Nat), (s.disk (n8 s.mem (CEL + 72) % 4294967296) e).length = 512
  now : (phase s = 8 ∧ ¬ Late s.mem j ∧ ¬ Due s.mem j) ∨ (phase s = 12 ∧ n8 s.mem (CEL + 16) / 65536 ≠ 3 ∧ Sys.kept s.mem j 0 ≠ 6)
/-- **in this round process `i` goes on**: the records of the round are `o`, then record 9 for `i`; and `post` holds of each state that `o` can lead to, whatever the disk says to it. `bad`: the reason why it said -5 to a read or a write (`Heeds`) -/
def GoesOn (s : Sys.State) (i : Nat) (post : Prop → Sys.State → Prop) : Prop :=
  ∃ (o c : List UInt8), (Sys.m s.next = o ++ Sys.enc (9, UInt64.ofNat (PRC i), UInt64.ofNat (TAB i), 0) ++ c) ∧ (o.length % 16 = 0) ∧ (∀ (bad : Prop) (v : Sys.State) (l : List Files.Order), Sys.Heeds bad (n8 s.mem (CEL + 72) % 4294967296) o s v l → post bad v)
/-- in this round no process goes on -/
def NoRing (s : Sys.State) : Prop := ∃ (l : List Sys.Rec), (Sys.m s.next = l.flatMap Sys.enc) ∧ (∀ x ∈ l, x.1.toNat % 4294967296 ≠ 9)
/-! What a program asks for: each of these is a line of `Right` -/
def ReadRound : Prop := ∀ (b s : Sys.State) (j : Nat), Asks b s j → Sys.kept s.mem j 0 = 1 → Sandbox.may (table s.mem (ROW j)).read (Sys.kept s.mem j 7) → Its true (Sys.kept s.mem j 6) 512 →
  GoesOn s j fun bad v => (v.disk = s.disk) ∧ let at' := lay j (Sys.kept s.mem j 6); let but := fun i => at' ≤ i ∧ i < at' + 512
    (Says j s v 0 but ∧ Sys.slice v.mem at' 512 = s.disk (n8 s.mem (CEL + 72) % 4294967296) (Sys.kept s.mem j 7)) ∨ (bad ∧ Says j s v (err 5) but ∧ Sys.slice v.mem at' 512 = List.replicate 512 0)
def WriteRound : Prop := ∀ (b s : Sys.State) (j : Nat), Asks b s j → Sys.kept s.mem j 0 = 2 → Sandbox.may (table s.mem (ROW j)).write (Sys.kept s.mem j 7) → Its false (Sys.kept s.mem j 6) 512 →
  GoesOn s j fun bad v => let d := n8 s.mem (CEL + 72) % 4294967296; (∀ (e q : Nat), (e ≠ d ∨ q ≠ Sys.kept s.mem j 7) → v.disk e q = s.disk e q) ∧
    ((Says j s v 0 noByte ∧ v.disk d (Sys.kept s.mem j 7) = Sys.slice s.mem (lay j (Sys.kept s.mem j 6)) 512) ∨ (bad ∧ Says j s v (err 5) noByte))
def RefusedRound : Prop := ∀ (b s : Sys.State) (j : Nat), Asks b s j → (Sys.kept s.mem j 0 = 1 ∧ ¬ Sandbox.may (table s.mem (ROW j)).read (Sys.kept s.mem j 7)) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Sandbox.may (table s.mem (ROW j)).write (Sys.kept s.mem j 7)) →
  GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (if Its (Sys.kept s.mem j 0 == 1) (Sys.kept s.mem j 6) 512 then err 13 else err 14) noByte
def PrintRound : Prop := ∀ (b s : Sys.State) (j : Nat), Asks b s j → Sys.kept s.mem j 0 = 3 → Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) → Sys.kept s.mem j 6 ≤ 4096 → GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v 0 noByte
def FlushRound : Prop := ∀ (b s : Sys.State) (j : Nat), Asks b s j → Sys.kept s.mem j 0 = 5 → GoesOn s j fun _ v => (v.disk = s.disk) ∧ (if (table s.mem (ROW j)).write = [] then Says j s v (err 13) noByte else Says j s v 0 noByte ∨ Says j s v (err 5) noByte)
def OtherRound : Prop := ∀ (b s : Sys.State) (j : Nat), Asks b s j →
  (Sys.kept s.mem j 0 = 1 ∧ ¬ Its true (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Its false (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 3 ∧ ¬ (Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) ∧ Sys.kept s.mem j 6 ≤ 4096)) ∨ (6 < Sys.kept s.mem j 0) →
  GoesOn s j fun _ v => (v.disk = s.disk) ∧ (∃ (e : Nat), (0 < e) ∧ (e < 4096) ∧ Says j s v (err e) noByte)
/-! What is not a request for the disk or the screen -/
/-- START goes through two rounds: in the first one `sys` takes the 312 bytes out of the parent's memory (phase 10) -/
def StartRounds : Prop := ∀ (b s : Sys.State) (j code c input n : Nat) (q : Sandbox.Rights), Asks b s j → Sys.kept s.mem j 0 = 4 → Asked j s.mem code c input n q → Fine j s.mem code c input n q →
  (NoRing s) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = 10) ∧ GoesOn t (j + 1) fun _ v => (v.disk = s.disk) ∧ Fresh (j + 1) (Sys.slice s.mem (lay j code) c) (Sys.slice s.mem (lay j input) n) q v ∧ Older j s v)
/-- refused at once, or in the second round -/
def NotStarted : Prop := ∀ (b s : Sys.State) (j : Nat), Asks b s j → Sys.kept s.mem j 0 = 4 → (∀ (code c input n : Nat) (q : Sandbox.Rights), Asked j s.mem code c input n q → ¬ Fine j s.mem code c input n q) →
  let post := fun (_ : Prop) (v : Sys.State) => (v.disk = s.disk) ∧ (∃ (e : Nat), (0 < e) ∧ (e < 4096) ∧ Says j s v (err e) (note j))
  (GoesOn s j post) ∨ ((NoRing s) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = 10) ∧ GoesOn t j post))
/-- process `j`, not the first one, asks for the end, or a fault ends it: its parent goes on -/
def EndedRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → n8 s.mem (CEL + 112) = j → 0 < j → Sys.kept s.mem j 21 % 4 = 3 → ((Asks b s j ∧ Sys.kept s.mem j 0 = 0) ∨ (phase s = 8 ∧ Fault (Sys.kept s.mem j 18))) →
  GoesOn s (j - 1) fun _ v => (v.disk = s.disk) ∧ (Sys.kept v.mem (j - 1) 0 = 0) ∧ (Sys.kept v.mem (j - 1) 2 = if Sys.kept s.mem j 18 = 128 then Sys.kept s.mem j 7 % 256 else 256) ∧
    (∀ (i : Nat), (PRC 0 ≤ i ∧ i < PRC j) ∨ (MEM 0 ≤ i ∧ i < MEM j) → (i < PRC (j - 1) + 832 ∨ PRC (j - 1) + 840 ≤ i) → (i < PRC (j - 1) + 848 ∨ PRC (j - 1) + 856 ≤ i) → v.mem i = s.mem i)
/-- an interrupt: it goes on as it was; at once if the number is 15, else when `sys` has looked for a key (11), and it was not Ctrl+C -/
def OnRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → n8 s.mem (CEL + 112) = j → ((phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ Sys.kept s.mem j 18 = 15) ∨ (phase s = 11 ∧ n8 s.mem (CEL + 16) / 65536 ≠ 3)) → GoesOn s j fun _ v => Sys.Quiet s v
/-- before the next round begins, there is a look for a key (record 12); `b` = 1: after 50 ms -/
def Looks (s : Sys.State) (b : UInt64) : Prop := ∃ (f a n : UInt64) (o : List UInt8), (n.toNat ≤ 4096) ∧ (Sys.m s.next = Sys.nxt s.next f a n (Sys.rcd s.next 12 b 0 0 o))
/-- the cells of `keys:`, 28 to 39, are as they were -/
def Same28 (s t : Sys.State) : Prop := ∀ (i : Nat), (CEL + 224 ≤ i) → (i < CEL + 320) → t.mem i = s.mem i
/-- `sys` looks for a key first: after an interrupt (11), or if it has not looked for one unit of time (12) -/
def LookRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → phase s = 8 → n8 s.mem (CEL + 112) = j → Sys.kept s.mem j 21 % 4 = 3 → 32 ≤ Sys.kept s.mem j 18 → ¬ Late s.mem j → (Sys.kept s.mem j 18 = 128 → Due s.mem j) →
  (NoRing s) ∧ (Looks s 0) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = if Sys.kept s.mem j 18 = 128 then 12 else 11) ∧ Sys.Quiet s t ∧ (Same28 s t) ∧ (Sys.kept s.mem j 18 = 128 → n8 t.mem (CEL + 320) = 0))
/-- **behind the look, for one that asks for a key.** It gets an answer in this round; or `sys` waits 50 ms and looks again. Cell 40 counts these waits. `u`: the last state with its question -/
def WaitRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → phase s = 12 → n8 s.mem (CEL + 112) = j → Sys.kept s.mem j 0 = 6 → n8 s.mem (CEL + 16) / 65536 ≠ 3 → n8 s.mem (CEL + 320) ≤ 1000 →
  (¬ MayWait s.mem j → GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (if (rightsOf s.mem j).keys = true then err 22 else err 13) noByte) ∧
  (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ (Taken s.mem v.mem k ∨ k = n8 s.mem (CEL + 16)) ∧ Hands j s v k)) ∨
    ((n8 s.mem (CEL + 16) = 0) ∧ (Sys.kept s.mem j 7 ≤ 50 * n8 s.mem (CEL + 320)) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v 0 noByte)) ∨
    ((50 * n8 s.mem (CEL + 320) < Sys.kept s.mem j 7) ∧ (NoRing s) ∧ (Looks s 1) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = 12) ∧ Sys.Quiet s t ∧ (Same28 s t) ∧ (n8 t.mem (CEL + 320) = n8 s.mem (CEL + 320) + 1))))
/-- the command is over: the first process has ended, or its time is over, or Ctrl+C was there. In the next round the prompt is back -/
def OverRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → n8 s.mem (CEL + 112) = j →
  ((j = 0 ∧ ((Asks b s j ∧ Sys.kept s.mem j 0 = 0) ∨ (phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ Fault (Sys.kept s.mem j 18)))) ∨ (phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ 32 ≤ Sys.kept s.mem j 18 ∧ Late s.mem j) ∨ ((phase s = 11 ∨ phase s = 12) ∧ n8 s.mem (CEL + 16) / 65536 = 3)) →
  (NoRing s) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = 19) ∧ (t.disk = s.disk))
/-- .. and there it is -/
def PromptRound : Prop := ∀ (b s : Sys.State), Sys.Start b → Sys.Rounds b s → phase s = 19 → (NoRing s) ∧ (∀ (t : Sys.State), Sys.Round s t → (Sys.Waits t) ∧ (t.disk = s.disk))
/-- all of them -/
structure Rounds : Prop where
  read : ReadRound
  write : WriteRound
  refused : RefusedRound
  other : OtherRound
  print : PrintRound
  flush : FlushRound
  start : StartRounds
  not_start : NotStarted
  ended : EndedRound
  on : OnRound
  look : LookRound
  wait : WaitRound
  over : OverRound
  prompt : PromptRound
end Deal
