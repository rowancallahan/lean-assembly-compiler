# The recorded lines that changed
`pins/` records the main statements as text (`*.says`) and a hash of each definition below them (`*.defs`). Old: the pins committed in befcf0b7a, which were made from the source of 7a849c72d; the old texts are from there. New: as recorded at 548854dba. The pins were renewed in 548854dba BEFORE this list was asked for; the list is made afterwards from git.

**No recorded statement (`*.says`) changed.** Three were added: `Believed.serves`, `Believed.starts`, `promises`, and with them the three refused systems (`hangs_bad`, `stops_bad`, `stops_bad_start`) and about 100 definitions below them. Of the definitions recorded before, seven changed:

## 1. `Sand.Ends`: why the machine stops
Says more: after a program that gave up, the last order still stands in memory (`Order`); an error of the disk stops the machine only at a record of kind 4.

Old:
```
def Ends [Z : Hist] (r : List UInt8) (m m' : Mem) : Prop := (Odd r) ∨ ((Fails r m) ∧ (view m' = view m)) ∨ (Ill r) ∨ (Z.sick) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12)
```
New:
```
def Ends [Z : Hist] (r : List UInt8) (m m' : Mem) : Prop := (Odd r) ∨ ((Fails r m) ∧ (view m' = view m) ∧ (Order m' (nat4 r 0) (nat4 r 4))) ∨ (Ill r) ∨ ((Z.sick) ∧ (nat4 r 12 = 4)) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12)
```
## 2. `Sand.Tells`: what a record says of the disk
Says more: what a write or a flush answers is 0 or -5, nothing else.

Old:
```
def Tells [Z : Hist] (r : List UInt8) (m : Mem) (d d' : Disks) (m' : Mem) : Prop := ((nat4 r 12 = 15 ∨ nat4 r 12 = 6) → ld8 m' (Code.W + 0x1200018) ≠ 0 → Z.sick) ∧
  (nat4 r 12 = 6 → ld8 m' (Code.W + 0x1200018) = 0 → d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) = slice m (Code.W + 0x1320000) 512) ∧
  (nat4 r 12 = 6 → (d (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).length = 512 → (d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).length = 512)
```
New:
```
def Tells [Z : Hist] (r : List UInt8) (m : Mem) (d d' : Disks) (m' : Mem) : Prop := ((nat4 r 12 = 15 ∨ nat4 r 12 = 6) → ld8 m' (Code.W + 0x1200018) ≠ 0 → Z.sick) ∧ ((nat4 r 12 = 6 ∨ nat4 r 12 = 14) → ld8 m' (Code.W + 0x1200018) = 0 ∨ ld8 m' (Code.W + 0x1200018) = 0xFFFFFFFFFFFFFFFB) ∧
  (nat4 r 12 = 6 → ld8 m' (Code.W + 0x1200018) = 0 → d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) = slice m (Code.W + 0x1320000) 512) ∧
  (nat4 r 12 = 6 → (d (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).length = 512 → (d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).length = 512)
```
## 3. `Sand.Head`: the base stands at the head of its loop
Three more lines. They are proved at each turn of the loop. But `Head` also stands on the left side, in `Stands`, and so in `typed`, `blind`, `serves` and `starts`: there these promises now speak of fewer states than before. That a run comes to such a state is not a promise; the example run is to show it once.

Added:
```
  tale : Sys.Sprung.Tale Known o t ⟨view c.mem, d, t.next⟩
  back : Sys.phase t = 8 → Sys.Sprung.Sprung Known t
  ours : Sys.Sprung.Settled t → (Sys.n8 t.mem (Sys.CEL + 72) < F.disks) ∧ (F.whole (Sys.n8 t.mem (Sys.CEL + 72)))
```

## 4. `Sys.Inv`, line `last`
The lasting facts `E` may now also speak of the 272 bytes of the limits. Internal to the proofs; no promise shows it.

Old:
```
  last : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → E m → E m'
```
New:
```
def Lasting (i : Nat) : Prop := (Extra i) ∨ (LIM ≤ i ∧ i < LIM + 272)
  last : ∀ (m m' : Mem), (∀ (i : Nat), Lasting i → m' i = m i) → E m → E m'
```

## 5. `Sand.Bytes.Believed`
One more line. It assumes nothing about the world: it ties the word `poor` in `Progs` to `semOf`, nano's own.

Added:
```
  poor : ∀ (k : Nat), k < 6 → ∀ (x : List UInt8), x.length ≤ 1048576 → Pr.poor k x → semOf (src k) (comp k) x = none
```
## 6. `Sand.Bytes.Stands`
The same, but for the name `Code.loop` (7).

Old:
```
def Stands (b t : Sys.State) (r : Real) : Prop := ∃ (c : Cpu), (Turn b t r.disks c) ∧ (Is r.cpu (behind _root_.Code.loop) c)
```
New:
```
def Stands (b t : Sys.State) (r : Real) : Prop := ∃ (c : Cpu), (Turn b t r.disks c) ∧ (Is r.cpu (behind Code.loop) c)
```
## 7. `Code.loop` is now recorded as `Sand.Code.loop`
The hash is the same (3261173997812710836): another name for the same value.

## Not recorded before, and changed
`Promises`, `Served`, `Started`, `Full`, `Long` were not recorded at befcf0b7a, because no recorded theorem spoke of them. Their old and new texts: `git diff 7a849c72d 548854dba -- level/One.lean`. In short: `serves` and `starts` also ask that each block has 512 bytes at the start, and also promise `Later`; `Full` and `Long` no longer speak of steps of the run, but of what lies in memory and on the disk.

# After that: `stands`, and the thirteen gone as a hypothesis
Old: 548854dba. New: the commit with which this part came. Listed before the pins were renewed.

**Two recorded statements lost a hypothesis**, and nothing else in them changed: `Believed.serves` and `promises` no longer ask for `Deal.Rounds`; it is proved (`Deal.rounds`, proofs/Deals.lean). So 31 definitions below it are no longer recorded: no statement speaks of them any more.

**One recorded definition changed:** `Sand.Bytes.Promises` has one more line. Added:
```
  stands : ∀ (d : Disks) (p : Nat → Real), Unending N s d p → (Opens d p) ∧ (∀ (m : Nat) (b t : Sys.State), Sys.Start b → Stands b t (p m) → Follows src comp p m b t)
```
with these new definitions:
```
def Reason (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (m e : Nat) (t : Sys.State) : Prop := (Failed p m e) ∨ (∃ (i : Nat), Gone p i m e) ∨ (Full src comp (p e)) ∨
  (∃ (k n : Nat), (k = 4 ∨ k = 5) ∧ (n ≤ 1048576) ∧ (Order (memOf (p e).cpu) k n) ∧ (Pr.sem k (Base.slice (view (memOf (p e).cpu)) 0 n) = [])) ∨ (Refuses t)
def Follows (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (m : Nat) (b t : Sys.State) : Prop := ∃ (e : Nat), (m < e) ∧ ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e))) ∨ ((Bytes.Stopped (p e)) ∧ (Reason src comp p m e t)))
def Opens (d : Disks) (p : Nat → Real) : Prop := (∃ (e : Nat) (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Stands b b (p e))) ∨ (∃ (e : Nat), Bytes.Stopped (p e))
def Refuses (t : Sys.State) : Prop := ∃ (o r : List UInt8), (Sys.m t.next = o ++ r) ∧ (o.length % 16 = 0) ∧ (r ≠ []) ∧ ((Odd r) ∨ (Ill (Z := ⟨False, fun _ => False⟩) r) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12))
```
(`Odd` and `Ill`, now recorded too, are as they were.)

**Two statements are new:** `Believed.stands`, and the refused system `skips_bad`: a loop that runs on, where what stands there is never what the records of `sys` make of the round before.
