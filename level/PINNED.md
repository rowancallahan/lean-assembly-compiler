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
