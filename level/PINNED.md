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

# After that: why it stops before the first round, and the key
Old: 85aee9369. New: the commit with which this part came. Listed before the pins were renewed. **`Believed` is as it was**: the same hash, no line more is assumed of the firmware or the processor.

**One recorded statement changed**, `Believed.stands`, and only in that `Opens` is now given `src comp`, for the cause "a program gave up". Two are new, both refused systems: `halts_bad` (halts at its first instruction) and `invents_bad` (looks at keys that the firmware has not reported).

## 1. `Sand.Bytes.Opens`: a stop before the first round has a cause
Old:
```
def Opens (d : Disks) (p : Nat → Real) : Prop := (∃ (e : Nat) (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Stands b b (p e))) ∨ (∃ (e : Nat), Bytes.Stopped (p e))
```
New:
```
def Opens (src : Nat → List UInt8) (comp : Nat → CompiledA) (d : Disks) (p : Nat → Real) : Prop := (∃ (e : Nat) (b : Sys.State), (Sys.Start b) ∧ (b.disk = d) ∧ (Stands b b (p e))) ∨ (∃ (e : Nat), (Bytes.Stopped (p e)) ∧ ((∃ (i : Nat), (i ≤ e) ∧ (Denied (p i))) ∨ (Full src comp (p e))))
```
with these new definitions (`n`: the label behind the call; 120 AllocatePages, 123 Stall, 105 LocateHandleBuffer, 108 HandleProtocol, 122 and 124 `begin` of around.S):
```
def Bad (n : Nat) (c : Cpu) : Prop := ((n = 120 ∨ n = 123 ∨ n = 105 ∨ n = 108) ∧ (c.reg 0 ≠ 0)) ∨ ((n = 122 ∨ n = 124) ∧ (c.reg 0 = 0)) ∨ ((n = 105) ∧ (600 < B.devs))
def Denied (r : Real) : Prop := ∃ (n : Nat) (c : Cpu), (Is r.cpu (behind n) c) ∧ (Bad n c)
```
## 2. `Sand.Bytes.Follows`: a key at which `sys` looks was reported by the firmware since the round before
Old:
```
def Follows (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (m : Nat) (b t : Sys.State) : Prop := ∃ (e : Nat), (m < e) ∧ ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e))) ∨ ((Bytes.Stopped (p e)) ∧ (Reason src comp p m e t)))
```
New:
```
def Follows (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (m : Nat) (b t : Sys.State) : Prop := ∃ (e : Nat), (m < e) ∧ ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e)) ∧ (phase t' = 3 → Pressed p m e (Sys.Keyed.keyOf t'))) ∨ ((Bytes.Stopped (p e)) ∧ (Reason src comp p m e t)))
```
with these new definitions:
```
def letterOf (c : Cpu) : Nat := if c.reg 0 = 0 then (c.mem (Code.V + 106)).toNat + 256 * (c.mem (Code.V + 107)).toNat else 0
def Pressed (p : Nat → Real) (m e k : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (Call p i 211) ∧ (letterOf (cpuOf (p (i + 1)).cpu) = k)
```
## 3. `Sand.Bytes.Promises`
The line `stands` has `Opens src comp d p` for `Opens d p`. Nothing else.
## 4. What happened so far (`Hist`) has a third part: the keys that came back
`Hist.press` is new, and these follow it. In `Reply` it is a name for what came back, not a condition on the firmware: `Believed` uses it with `anything`, where it is `True`.
Old:
```
def Hist.le (Z Z' : Hist) : Prop := (Z.sick → Z'.sick) ∧ (∀ (i : Nat), Z.gone i → Z'.gone i)
```
New:
```
def Hist.le (Z Z' : Hist) : Prop := (Z.sick → Z'.sick) ∧ (∀ (i : Nat), Z.gone i → Z'.gone i) ∧ (∀ (k : Nat), Z.press k → Z'.press k)
```
Old:
```
@[reducible] def anything : Hist := ⟨True, fun _ => True⟩
```
New:
```
@[reducible] def anything : Hist := ⟨True, fun _ => True, fun _ => True⟩
```
`Reply`, one line more:
```
  press : c.reg 15 = place 211 → Z.press (letterOf c')
```
`Tells`, one line more (kind 5 looks at the keyboard; `git diff 85aee9369 -- proofs/March.lean`). `Refuses`: the empty history in it is written with three parts, `⟨False, fun _ => False, fun _ => False⟩`.
## 5. `pins/ring3.defs` was out of date since 31 December
My full run did not include `code/ring3.sh`, so nobody noticed that `ring3.defs` still had the hashes of 5d6513b6f: every run of `ring3.sh` since the later changes of `sys` and the base would have said FAIL. All four modules are proved, and **none of its 15 statements changed** (`ring3.says`). Renewed now; about 70 definitions below them differ or are new. They are those of `sys`, `show` and the base, which changed in the meantime, and those of this list. `ring3.sh` and `level/check.sh` are in the full run from now on.

# After that: what around.S is called with (`Scope.ring`)
Old: 2c4011dde. New: the commit with which this part came. Listed before the pins were renewed. Needed for the example of one whole run: there must be a next step each time a process goes on, so one must know that its page tables are right at that moment. `Believed` and `Promises` are as they were (same hash).

**`Sand.Scope`** (which blocks the firmware may be asked for) has a third part: with which context, page tables and memory around.S may be called. In each scope that was there before it is `True`.
```
  ring : Nat → Nat → Sys.Mem → Prop
```
**`Flow.ring`, `Flows.ring`** ask for it, one condition more: `S.ring a b (view c.mem)`.

**Two recorded statements have one condition more:**
* `tread` (one record, to the letter): `(nine : ∀ (j : Nat), j < 4 → nat4 r 12 = 9 → Sys.Right (view c.mem) j → S.ring (Sys.PRC j) (Sys.TAB j) (view c.mem))`. In the scopes used so far it is `True`, so nothing is lost; for a scope that says more, it says with what record 9 calls.
* `does_ring9` (code/Crossing.lean): `(fit : S.ring (Sys.PRC j) (Sys.TAB j) (view c.mem))`, the same.

Changed with them, only because `Scope` has one part more: `Scope.mk`, `everything`, `allowed`.

# After that: what the example must know of the answers (`Answers`, `Puts`)
Old: 69dc7a393. New: the two commits with which this part came. Needed for the example of one whole run. **No recorded statement changed** (`*.says` are the same in `check`, `ring3`, `sand86`, `runs`); definitions below them changed in `check.defs` and `ring3.defs` only.

**`Sand.Begins.call`** (the start of the base: a call of the firmware). The proof after the call may use one more fact about the answer:
```
old:  (∀ (c' : Cpu), Gives c c' → Begins T (behind n) c')
new:  (∀ (c' : Cpu), Gives c c' → A.says n c' → Begins T (behind n) c')
```
**`Sand.Begins.clock`** (`begin` of around.S), the same: `c'.mem = c.mem → A.says n c' → ..`.

New: `class Answers where says : Nat → Cpu → Prop`. Where nobody names one, it is `whatever : Answers := ⟨fun _ _ => True⟩`: then the line says what it said before. The theorems about the machine use `whatever`. The other constructors of `Begins` have another hash only because of the parameter.

**`Sand.Flow.call`** (the base later: a call of the firmware) has one condition more, which our base meets at each of its calls: `Puts c`. So this line says more about the base than before.
```
structure Puts [F : Firm] (c : Cpu) : Prop where
  there : (c.reg 15 = place 267 ∨ c.reg 15 = place 268) → (c.reg 0 = F.handle) ∧ (c.reg 8 = UInt64.ofNat (Code.V + 12288) + F.add) ∧ ((ld8 c.mem (Code.V + 184)).toNat < F.disks)
  name : c.reg 15 = place 236 → (c.reg 0 = F.copy) ∧ (c.reg 1 = UInt64.ofNat (Code.V + 12352) + F.add) ∧ (c.reg 8 = UInt64.ofNat 8)
  key : c.reg 15 = place 211 → (c.reg 0 = F.stroke) ∧ (c.reg 1 = F.keys) ∧ (c.reg 2 = UInt64.ofNat (Code.V + 104) + F.add)
```

Not recorded, changed: `Ready` (after the start) also says what is written down for each disk, and that the rest of the memory of `sys` is 0.

# After that: an error of a flush is no excuse (`Failed`)
Old: 116b18926. New: the commit with which this part came. **No recorded statement changed.** `Believed` has the same hash. `Promises` says more than before: one excuse is narrower. (`Scope.sync`, which 116b18926 had added, is gone again: it is not needed with this.)

**`Sand.Bytes.Failed`** ("the disk has reported an error", an excuse in `stands`, `serves` and `starts`), first half. Before, a call of record 14 (flush) that happened to go to the function for reading, and was answered with an error, would have counted. Now it does not:
```
old:  (pcOf (p i).cpu = B.gate) ∧ (∃ (k : Nat), rg .. 0 = B.firm.read k ∨ rg .. 0 = B.firm.write k) ∧ (rg (p (i + 1)).cpu.core.data 0 ≠ 0)
new:  (pcOf (p i).cpu = B.gate) ∧ (¬ Flushing (cpuOf (p i).cpu)) ∧ (∃ (k : Nat), .. the same ..) ∧ (rg (p (i + 1)).cpu.core.data 0 ≠ 0)
```
`Flushing c`: register 15 holds one of the 20 labels of record 14 (`Sites`, proofs/Disks.lean).

**`Sand.Reply`**, line `sick`: the same condition.
```
old:  sick : ∀ (i : Nat) (q : UInt64), Calls i q c → ..
new:  sick : ¬ Flushing c → ∀ (i : Nat) (q : UInt64), Calls i q c → ..
```
`Believed` contains `Reply` by way of `Gate`, but there with `Z := anything`, where this line says `True`, before and now. So nothing else is assumed.

# After that: when the time of a command begins (`Unmarked`, `Mark`)
Old: eaece18eb. New: the commits with which this part came. Needed for the example: from the promises alone one could not exclude that a program is "late" at its first request. `Believed` is as it was. `Promises` says more in two places:

**`Sand.Bytes.Started.begins`** (in `starts`): the program begins, and `sys` has not noted a time yet.
```
old:  begins (v) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → ..
new:  begins (v) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → ..
```
`Unmarked m := n8 m 0x1200078 = 0`: cell 15, where `sys` notes the clock at the first request or interrupt.

**`Sand.Home9`** (in `Later`, so in `starts` and `serves`): when a process has come back, one thing more is known.
```
old:  .. ∧ (∃ m9, (F.ring .. m m9) ∧ (∀ i, Sys.Fixed i → t'.mem i = m9 i))
new:  .. ∧ (∃ m9, (F.ring .. m m9) ∧ (∀ i, Sys.Fixed i → t'.mem i = m9 i)) ∧ (∀ i, Sys.Mark i → t'.mem i = m i)
```
`Mark i`: the 16 bytes of cells 15 and 16: the clock at the start of the command, and at the last look for a key.

New in the lists: `Whole1 whole_run`, `Story Believed.story` (runs).

# After that: the time counts from the first request on, for every request (`Counted`)
Old: 2840f00f8. Before this, nothing in `Promises` said what `sys` notes at the first request. A system that answers the first request well and notes 1 as the begin, and not the clock, could say "the time is over" to everybody at the second. `Believed` is as it was. `Promises` says more:

**`Promises.serves`**, at the end:
```
old:  (Served ..) ∧ (Later src comp p d' b e)
new:  (Served ..) ∧ (Later src comp p d' b e) ∧ (∀ i v, Enters i v (p e) → Counted j t v)
```
`Counted j t v`: process `j` came back at `t`, one goes on with `v`. Cell 15 of `v` is the clock that came with this request or interrupt, if cell 15 was 0; else it is as it was. And cell 6, the unit of time, is as it was.

**`Sys.Mark`** (in `Home9`, so in `Later`): the 8 bytes of cell 6, too.
```
old:  CEL + 120 ≤ i ∧ i < CEL + 136
new:  (CEL + 120 ≤ i ∧ i < CEL + 136) ∨ (CEL + 48 ≤ i ∧ i < CEL + 56)
```
Cell 6 was not in the order. But `Late` asks for it, too: a system that makes the unit 0 says "late" to everybody as well.

New in the lists (runs): `at_once_bad`, `early_note_bad`, `no_unit_bad`, `since_first`. Planted (Serves.lean), each refused: `at_once_bad` ("late" at the first request), `early_note_bad` (notes 1), `no_unit_bad` (makes the unit 0). What it gives: `since_first`: who is late at the next request has used more than 200 units since the first.

# After that: one unit of time for ever (`OneUnit`)
Old: b85a54dbd. `Believed` is as it was. `Promises` says more in two places:

**`Promises.stands`**:
```
old:  (Opens src comp d p) ∧ (∀ m b t, Sys.Start b → Stands b t (p m) → Follows src comp p m b t)
new:  (Opens src comp d p) ∧ (∀ m b t, Sys.Start b → Stands b t (p m) → (OneUnit b t) ∧ (Follows src comp p m b t))
```
`OneUnit b t := phase t ≠ 0 → n8 t.mem (CEL + 48) = n8 b.mem 0x1300008`: in each round but the first, cell 6 is the number that the base has left at 0x1300008 before the first. So no round changes it.

**`Started.begins`** (in `starts`): the unit at the first step of a program is the one at the prompt.
```
old:  .. → (Sys.Unmarked v.mem) → Started ..
new:  .. → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → Started ..
```
New in the lists (runs): `unit_bad`, a system that makes the unit 0 in some round is refused.

**`Sys.Extra`**, in every list, by way of `Sys.Start`: the places that stay as they are between two rounds have cell 6 in them, too.
```
old:  .. ∨ (0x1200038 ≤ i ∧ i < 0x1200048) ∨ ..
new:  .. ∨ (0x1200030 ≤ i ∧ i < 0x1200048) ∨ ..
```
`Start` asks for 0 at the places `Kept i ∧ ¬ Extra i`, and `Kept` is a list of other places or `Extra`; cell 6 was in neither. So `Start` asks for the same as before.

Not said, and a matter of the firmware (its Stall against the clock): that this unit is the right one, 50 ms.

# Keys and screen, first step: the rights have two fields more
Old: 1a66427f8. The text of spec/Sandbox.lean is that of libc/VI.spec.diff (keep_round1_musl, 22400b227), approved by the owner as the coordinator passed it on. **The system has none of it yet**: `keys:` and `screen:` are still refused as bad names.
```
old:  structure Rights: read, write
new:  structure Rights: read, write, keys : Bool, screen : Bool
```
So each written-out value has `false, false` behind it. New: `Sys.flat k := ⟨k.read, k.write, false, false⟩`. The tables in memory hold spaces only, so what is said of them has `flat`:
```
old:  table v.mem NEW = k        typed v.next = k        Fresh.rights : table v.mem (ROW j) = q
new:  table v.mem NEW = flat k   typed v.next = flat k   Fresh.rights : table v.mem (ROW j) = flat q
```
With lines that one can type today `k` has `false` in both, so nothing is lost; where the two bits lie comes with the next step. `Sandbox.Ask`, `Answer`, `World`, `serve`, `command`, `Safe`: as in the approved text. No line of `Believed` or of `Promises` has other words.

New theorems about the rules alone (proofs/Confined.lean): `claim` for the new `Claim`; `key_asked`: a key is the answer to a wait only, and only with `keys:`; `child_has_none`: what a process starts has neither right.

# Record 12: wait at most 50 ms, then look for a key, all 4 bytes.
`Believed.gate` says that the firmware answers as `Reply` says (proofs/Disks.lean). Its own line has the same words; `Reply` has two lines more, and nothing is taken away:
```
new:  stall : c.reg 0 = F.stall -> c.reg 1 = 50000 -> (d' = d) and (c'.mem = c.mem)
new:  key   : c.reg 15 = place 270 -> Z.key (strokeOf c')
```
* `stall`, **believed**, accepted by the owner on 1 January: "If we call the firmware's pause for 50 milliseconds, it writes to no disk and doesn't write into our memory". How much time passes is not said. The same was assumed already for the same call at the start (`Gives.stall`, proofs/Began.lean, and `Gate.still`, code/Sand86.lean).
* `key`, a name, nothing is assumed by it: `Z.key k` means "the firmware was asked for a key at record 12, and its 4 bytes were `k`". As `press` for the keys at the prompt, but with all 4 bytes: `strokeOf` = number of the key + 65536 * its letter, 0 if the firmware did not say 0.
* `Firm` has `stall`, the address of that function, which the base has copied from the firmware's table at the start.
* `Tells`: what record 12 leaves in cell 2 is a key that the firmware has reported (`Z.key`). Ctrl+C is a key whose letter is 3: `n8 m (CEL + 16) / 65536 = 3`, before: `n8 m (CEL + 16) = 3`.

# Keys and waiting: request 6 and the word `keys:`
Approved by the owner on 1 January (points 1 to 6: "yes these are all fine"). The words are those of 8c9ff93e8 and stand unchanged at 76e0d23ad; the lists were made from a fresh copy of 76e0d23ad. `old` is 1a66427f8. Each changed line of a definition, comments left out:
**spec/Typing.lean**
```
old:          if (w.head? = some 114) ∧ (k.read.length < 8) then rights l ws ⟨k.read ++ [s], k.write⟩ else      -- 114: `r`
new:          if (w.head? = some 114) ∧ (k.read.length < 8) then rights l ws { k with read := k.read ++ [s] } else      -- 114: `r`
old:          if (w.head? = some 119) ∧ (k.write.length < 8) then rights l ws ⟨k.read, k.write ++ [s]⟩ else none      -- 119: `w`
new:          if (w.head? = some 119) ∧ (k.write.length < 8) then rights l ws { k with write := k.write ++ [s] } else none      -- 119: `w`
old:    match rights l ws ⟨[], []⟩ with
new:    match allRights l ws with
new:  def keysWord : Word := [107, 101, 121, 115, 58]
new:  def allRights (l : Layout) (ws : List Word) : Option (Rights × List Word) := if ws.head? = some keysWord then rights l ws.tail ⟨[], [], true, false⟩ else rights l ws ⟨[], [], false, false⟩
```
**level/Hits.lean**
```
old:  @[reducible] def so (p : Nat → Real) (m i : Nat) : Hist := ⟨Failed p m i, fun d => Gone p d m i, fun k => Pressed p m i k⟩
new:  @[reducible] def so (p : Nat → Real) (m i : Nat) : Hist := ⟨Failed p m i, fun d => Gone p d m i, fun k => Pressed p m i k, fun k => Struck p m i k, Rested p m i⟩
new:  def Struck (p : Nat → Real) (m e k : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (Call p i 270) ∧ (strokeOf (cpuOf (p (i + 1)).cpu) = k)
new:  def Rested (p : Nat → Real) (m e : Nat) : Prop := ∃ (i : Nat), (m ≤ i) ∧ (i < e) ∧ (pcOf (p i).cpu = B.gate) ∧ (rg (p i).cpu.core.data 0 = B.firm.stall) ∧ (rg (p i).cpu.core.data 1 = 50000)
```
**level/One.lean**
```
old:  inductive Served (fails gone full : Prop) (b : Sys.State) (d j : Nat) (s : Sys.State) (r : Real) : Prop
new:  inductive Served (fails : Prop) (found : Nat → Prop) (silent gone full : Prop) (b : Sys.State) (d j : Nat) (s : Sys.State) (r : Real) : Prop
old:    | answered (v : Sys.State) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 ≠ 0 → Sys.kept s.mem j 0 ≠ 4 → Enters j v r → Deal.Right fails d j s v → Served fails gone full b d j s r
new:    | answered (v : Sys.State) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 ≠ 0 → Sys.kept s.mem j 0 ≠ 4 → Enters j v r → Deal.Right fails found silent d j s v → (Sys.kept s.mem j 0 = 6 → Deal.MayWait s.mem j → ∃ (k : Nat), found k) → Served fails found silent gone full b d j s r
old:    | on (v : Sys.State) : Sys.kept s.mem j 18 ≠ 128 → (32 ≤ Sys.kept s.mem j 18 ∨ Sys.kept s.mem j 18 = 15) → Enters j v r → Sys.Quiet s v → Served fails gone full b d j s r
new:    | on (v : Sys.State) : Sys.kept s.mem j 18 ≠ 128 → (32 ≤ Sys.kept s.mem j 18 ∨ Sys.kept s.mem j 18 = 15) → Enters j v r → Sys.Quiet s v → Served fails found silent gone full b d j s r
old:        Fresh (j + 1) (Sys.slice s.mem (lay j code) c) (Sys.slice s.mem (lay j input) n) q v → Older j s v → Served fails gone full b d j s r
new:        Fresh (j + 1) (Sys.slice s.mem (lay j code) c) (Sys.slice s.mem (lay j input) n) q v → Older j s v → Served fails found silent gone full b d j s r
old:    | not_started (v : Sys.State) (e : Nat) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 = 4 → (∀ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j s.mem code c input n q → ¬ Fine j s.mem code c input n q) → Enters j v r → (v.disk = s.disk) → (0 < e) → (e < 4096) → Says j s v (Deal.err e) (Deal.note j) → Served fails gone full b d j s r
new:    | not_started (v : Sys.State) (e : Nat) : Sys.kept s.mem j 18 = 128 → Sys.kept s.mem j 0 = 4 → (∀ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j s.mem code c input n q → ¬ Fine j s.mem code c input n q) → Enters j v r → (v.disk = s.disk) → (0 < e) → (e < 4096) → Says j s v (Deal.err e) (Deal.note j) → Served fails found silent gone full b d j s r
old:        (∀ (i : Nat), (PRC 0 ≤ i ∧ i < PRC j) ∨ (MEM 0 ≤ i ∧ i < MEM j) → (i < PRC (j - 1) + 832 ∨ PRC (j - 1) + 840 ≤ i) → (i < PRC (j - 1) + 848 ∨ PRC (j - 1) + 856 ≤ i) → v.mem i = s.mem i) → Served fails gone full b d j s r
new:        (∀ (i : Nat), (PRC 0 ≤ i ∧ i < PRC j) ∨ (MEM 0 ≤ i ∧ i < MEM j) → (i < PRC (j - 1) + 832 ∨ PRC (j - 1) + 840 ≤ i) → (i < PRC (j - 1) + 848 ∨ PRC (j - 1) + 856 ≤ i) → v.mem i = s.mem i) → Served fails found silent gone full b d j s r
old:    | finished : j = 0 → ((Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 0) ∨ Fault (Sys.kept s.mem j 18)) → Ended b r → r.disks = s.disk → Served fails gone full b d j s r
new:    | finished : j = 0 → ((Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 0) ∨ Fault (Sys.kept s.mem j 18)) → Ended b r → r.disks = s.disk → Served fails found silent gone full b d j s r
old:    | late : 32 ≤ Sys.kept s.mem j 18 → Late s.mem j → Ended b r → r.disks = s.disk → Served fails gone full b d j s r
new:    | late : 32 ≤ Sys.kept s.mem j 18 → Late s.mem j → Ended b r → r.disks = s.disk → Served fails found silent gone full b d j s r
old:    | key (t : Sys.State) : 32 ≤ Sys.kept s.mem j 18 → Sys.Rounds b t → (phase t = 11 ∨ phase t = 12) → n8 t.mem (CEL + 16) = 3 → t.disk = s.disk → Ended b r → r.disks = s.disk → Served fails gone full b d j s r
new:    | key (t : Sys.State) : 32 ≤ Sys.kept s.mem j 18 → Sys.Rounds b t → (phase t = 11 ∨ phase t = 12) → n8 t.mem (CEL + 16) / 65536 = 3 → t.disk = s.disk → Ended b r → r.disks = s.disk → Served fails found silent gone full b d j s r
old:    | gone : gone → Bytes.Stopped r → Served fails gone full b d j s r
new:    | gone : gone → Bytes.Stopped r → Served fails found silent gone full b d j s r
old:    | full : full → Bytes.Stopped r → Served fails gone full b d j s r
new:    | full : full → Bytes.Stopped r → Served fails found silent gone full b d j s r
old:  def Counted (j : Nat) (s v : Sys.State) : Prop := (n8 v.mem (CEL + 120) = if 32 ≤ Sys.kept s.mem j 18 ∧ n8 s.mem (CEL + 120) = 0 then Sys.kept s.mem j 22 else n8 s.mem (CEL + 120)) ∧ (n8 v.mem (CEL + 48) = n8 s.mem (CEL + 48))
new:  def Counted (j : Nat) (s v : Sys.State) : Prop := (n8 v.mem (CEL + 120) = if Sys.kept s.mem j 18 = 128 ∧ Sys.kept s.mem j 0 = 6 ∧ Deal.MayWait s.mem j then 0 else if 32 ≤ Sys.kept s.mem j 18 ∧ n8 s.mem (CEL + 120) = 0 then Sys.kept s.mem j 22 else n8 s.mem (CEL + 120)) ∧ (n8 v.mem (CEL + 48) = n8 s.mem (CEL + 48))
old:    | begins (v : Sys.State) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → Started fails gone full long b f k ws t r
new:    | begins (v : Sys.State) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → (KeysBegin k v) → Started fails gone full long b f k ws t r
old:      ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; (Served (Failed p m e) (Gone p d' m e) (Full src comp (p e)) b d' j t (p e)) ∧ (Later src comp p d' b e) ∧ (∀ (i : Nat) (v : Sys.State), Enters i v (p e) → Counted j t v))
new:      ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; (Served (Failed p m e) (Reported p m e) (Silent p b m e (Sys.kept t.mem j 7)) (Gone p d' m e) (Full src comp (p e)) b d' j t (p e)) ∧ (Later src comp p d' b e) ∧ (∀ (i : Nat) (v : Sys.State), Enters i v (p e) → (Counted j t v) ∧ (KeysStay (Reported p m e) t v)))
new:  def Reported (p : Nat → Real) (m e k : Nat) : Prop := (Struck p m e k) ∧ (k / 65536 ≠ 3)
new:  inductive Paused (p : Nat → Real) (m : Nat) : Nat → Nat → Prop
new:    | none (e : Nat) : m ≤ e → Paused p m e 0
new:    | more (i e n : Nat) : Paused p m i n → Rested p i e → Paused p m e (n + 1)
new:  def Silent (p : Nat → Real) (b : Sys.State) (m e w : Nat) : Prop := ∃ (i n : Nat) (t : Sys.State), (i < e) ∧ (Paused p m i n) ∧ (w ≤ 50 * n) ∧ (Stands b t (p i)) ∧ (phase t = 12) ∧ (n8 t.mem (CEL + 16) = 0) ∧ (Struck p m i 0)
new:  def KeysStay (found : Nat → Prop) (s v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = n8 s.mem (CEL + 224)) ∧ (∀ (k : Nat), (k ≠ 0) → Deal.Lay v.mem k → (Deal.Lay s.mem k) ∨ (found k))
new:  def KeysBegin (k : Sandbox.Rights) (v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = if k.keys = true then 1 else 0) ∧ (∀ (i : Nat), (i < 8) → n8 v.mem (CEL + 256 + 8 * i) = 0)
```
**proofs/Deal.lean**
```
old:  structure Right (fails : Prop) (d j : Nat) (s v : Sys.State) : Prop where
new:  structure Right (fails : Prop) (found : Nat → Prop) (silent : Prop) (d j : Nat) (s v : Sys.State) : Prop where
new:    wait : Sys.kept s.mem j 0 = 6 → (v.disk = s.disk) ∧ (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Lay s.mem k ∨ found k) ∧ Hands j s v k) ∨ (silent ∧ Says j s v 0 noByte)) ∧
new:      (¬ MayWait s.mem j → Says j s v (if n8 s.mem (CEL + 224) ≠ 0 ∧ j = 0 then err 22 else err 13) noByte)
old:    other : (Sys.kept s.mem j 0 = 1 ∧ ¬ Its true (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Its false (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 3 ∧ ¬ (Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) ∧ Sys.kept s.mem j 6 ≤ 4096)) ∨ (5 < Sys.kept s.mem j 0) →
new:    other : (Sys.kept s.mem j 0 = 1 ∧ ¬ Its true (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Its false (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 3 ∧ ¬ (Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) ∧ Sys.kept s.mem j 6 ≤ 4096)) ∨ (6 < Sys.kept s.mem j 0) →
old:    rights : table v.mem (ROW j) = q
new:    rights : table v.mem (ROW j) = Sys.flat q
old:  def Due (m : Sys.Mem) (j : Nat) : Prop := let w := fun i => UInt64.ofNat (n8 m (CEL + 8 * i)); (w 15 ≠ 0) ∧ (w 6 < UInt64.ofNat (Sys.kept m j 22) - w 16)
new:  def Due (m : Sys.Mem) (j : Nat) : Prop := let w := fun i => UInt64.ofNat (n8 m (CEL + 8 * i)); (Sys.kept m j 0 = 6) ∨ ((w 15 ≠ 0) ∧ (w 6 < UInt64.ofNat (Sys.kept m j 22) - w 16))
old:    now : (phase s = 8 ∧ ¬ Late s.mem j ∧ ¬ Due s.mem j) ∨ (phase s = 12 ∧ n8 s.mem (CEL + 16) ≠ 3)
new:    now : (phase s = 8 ∧ ¬ Late s.mem j ∧ ¬ Due s.mem j) ∨ (phase s = 12 ∧ n8 s.mem (CEL + 16) / 65536 ≠ 3 ∧ Sys.kept s.mem j 0 ≠ 6)
old:    (Sys.kept s.mem j 0 = 1 ∧ ¬ Its true (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Its false (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 3 ∧ ¬ (Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) ∧ Sys.kept s.mem j 6 ≤ 4096)) ∨ (5 < Sys.kept s.mem j 0) →
new:    (Sys.kept s.mem j 0 = 1 ∧ ¬ Its true (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 2 ∧ ¬ Its false (Sys.kept s.mem j 6) 512) ∨ (Sys.kept s.mem j 0 = 3 ∧ ¬ (Its false (Sys.kept s.mem j 7) (Sys.kept s.mem j 6) ∧ Sys.kept s.mem j 6 ≤ 4096)) ∨ (6 < Sys.kept s.mem j 0) →
old:  def OnRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → n8 s.mem (CEL + 112) = j → ((phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ Sys.kept s.mem j 18 = 15) ∨ (phase s = 11 ∧ n8 s.mem (CEL + 16) ≠ 3)) → GoesOn s j fun _ v => Sys.Quiet s v
new:  def OnRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → n8 s.mem (CEL + 112) = j → ((phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ Sys.kept s.mem j 18 = 15) ∨ (phase s = 11 ∧ n8 s.mem (CEL + 16) / 65536 ≠ 3)) → GoesOn s j fun _ v => Sys.Quiet s v
old:    (NoRing s) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = if Sys.kept s.mem j 18 = 128 then 12 else 11) ∧ Sys.Quiet s t)
new:    (NoRing s) ∧ (Looks s 0) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = if Sys.kept s.mem j 18 = 128 then 12 else 11) ∧ Sys.Quiet s t ∧ (Same28 s t) ∧ (Sys.kept s.mem j 18 = 128 → n8 t.mem (CEL + 320) = 0))
old:    ((j = 0 ∧ ((Asks b s j ∧ Sys.kept s.mem j 0 = 0) ∨ (phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ Fault (Sys.kept s.mem j 18)))) ∨ (phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ 32 ≤ Sys.kept s.mem j 18 ∧ Late s.mem j) ∨ ((phase s = 11 ∨ phase s = 12) ∧ n8 s.mem (CEL + 16) = 3)) →
new:    ((j = 0 ∧ ((Asks b s j ∧ Sys.kept s.mem j 0 = 0) ∨ (phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ Fault (Sys.kept s.mem j 18)))) ∨ (phase s = 8 ∧ Sys.kept s.mem j 21 % 4 = 3 ∧ 32 ≤ Sys.kept s.mem j 18 ∧ Late s.mem j) ∨ ((phase s = 11 ∨ phase s = 12) ∧ n8 s.mem (CEL + 16) / 65536 = 3)) →
new:    wait : WaitRound
new:  def Lay (m : Sys.Mem) (k : Nat) : Prop := ∃ (i : Nat), (i < 8) ∧ (n8 m (CEL + 256 + 8 * i) = k)
new:  def MayWait (m : Sys.Mem) (j : Nat) : Prop := (n8 m (CEL + 224) ≠ 0) ∧ (j = 0) ∧ (Sys.kept m j 7 ≤ 10000)
new:  def Hands (j : Nat) (s v : Sys.State) (k : Nat) : Prop :=
new:    (Sys.kept v.mem j 0 = 1) ∧ (Sys.kept v.mem j 2 = k) ∧ (∀ (i : Nat), Sys.Fixed i → (i < PRC j + 832 ∨ PRC j + 840 ≤ i) → (i < PRC j + 848 ∨ PRC j + 856 ≤ i) → v.mem i = s.mem i)
new:  def Looks (s : Sys.State) (b : UInt64) : Prop := ∃ (f a n : UInt64) (o : List UInt8), (n.toNat ≤ 4096) ∧ (Sys.m s.next = Sys.nxt s.next f a n (Sys.rcd s.next 12 b 0 0 o))
new:  def Same28 (s t : Sys.State) : Prop := ∀ (i : Nat), (CEL + 224 ≤ i) → (i < CEL + 320) → t.mem i = s.mem i
new:  def WaitRound : Prop := ∀ (b s : Sys.State) (j : Nat), Sys.Start b → Sys.Rounds b s → phase s = 12 → n8 s.mem (CEL + 112) = j → Sys.kept s.mem j 0 = 6 → n8 s.mem (CEL + 16) / 65536 ≠ 3 → n8 s.mem (CEL + 320) ≤ 1000 →
new:    (¬ MayWait s.mem j → GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (if n8 s.mem (CEL + 224) ≠ 0 ∧ j = 0 then err 22 else err 13) noByte) ∧
new:    (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Lay s.mem k ∨ k = n8 s.mem (CEL + 16)) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ Hands j s v k)) ∨
new:      ((n8 s.mem (CEL + 16) = 0) ∧ (Sys.kept s.mem j 7 ≤ 50 * n8 s.mem (CEL + 320)) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v 0 noByte)) ∨
new:      ((50 * n8 s.mem (CEL + 320) < Sys.kept s.mem j 7) ∧ (NoRing s) ∧ (Looks s 1) ∧ (∀ (t : Sys.State), Sys.Round s t → (phase t = 12) ∧ Sys.Quiet s t ∧ (Same28 s t) ∧ (n8 t.mem (CEL + 320) = n8 s.mem (CEL + 320) + 1))))
```
**proofs/Rounded.lean**
```
old:  def Refuses (t : Sys.State) : Prop := ∃ (o r : List UInt8), (Sys.m t.next = o ++ r) ∧ (o.length % 16 = 0) ∧ (r ≠ []) ∧ ((Odd r) ∨ (Ill (Z := ⟨False, fun _ => False, fun _ => False⟩) r) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12))
new:  def Refuses (t : Sys.State) : Prop := ∃ (o r : List UInt8), (Sys.m t.next = o ++ r) ∧ (o.length % 16 = 0) ∧ (r ≠ []) ∧ ((Odd r) ∨ (Ill (Z := ⟨False, fun _ => False, fun _ => False, fun _ => False, False⟩) r) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12))
old:  def Rounds9 [Z : Hist] (s t : Sys.State) (d' : Disks) (l' : List Ins) (c' : Cpu) : Prop := ((l' = behind Code.loop) ∧ (∃ (t' : Sys.State), (Sys.Round t t') ∧ (Turn s t' d' c') ∧ (Sys.phase t' = 3 → Z.press (Sys.Keyed.keyOf t')))) ∨ ((Over l' c') ∧ (Because t c'.mem))
new:  def Rounds9 [Z : Hist] (s t : Sys.State) (d' : Disks) (l' : List Ins) (c' : Cpu) : Prop := ((l' = behind Code.loop) ∧ (∃ (t' : Sys.State), (Sys.Round t t') ∧ (Turn s t' d' c') ∧ (Sys.phase t' = 3 → Z.press (Sys.Keyed.keyOf t')) ∧ (Sys.phase t' = 11 ∨ Sys.phase t' = 12 → Z.key (Sys.Keyed.keyOf t')))) ∨ ((Over l' c') ∧ (Because t c'.mem))
```

Three planted theorems and `since_first` got the same new parameters (`found`, `silent`), and `early_note_bad` and `since_first` the condition that the request was no wait for a key. The line `gate` of `Believed` has the same words; what `Reply` says in addition stands above, under "Record 12".

# Passing on rights: `share:`, and a word of rights for each process
Read whole by the owner on 1 January (level/SHARE_WORDS.md at d77f04c64) and answered with "this is good". `old` is a76a4a90a, comments left out. In plain words:
1. With `share:` a program may give its rights, all or a part, to programs that it starts; without it what it starts has no right at all.
2. The typed order is `keys: share: r: w:`.
3. Each process has its own word for `keys:` and `share:` behind its table. A START asks for what it gets, and gets exactly that.
4. Who has `keys:` itself may wait for a key, no longer only the first process.
5. A kept key that was handed over is gone from its place.
6. Cell 28 is no longer in the promises: point 3 says it.

No line of `Believed` or `Promises` has other words. New in the list: thirteen planted theorems about keys and about passing on rights (level/Serves.lean).
**spec/Sandbox.lean**
```
new:    share : Bool                -- may it give its rights, all or a part of them, to the programs that it starts
old:      | .start q => if (q.within r) ∧ (q.keys = false) ∧ (q.screen = false) then ({ w with procs := w.procs ++ [q] }, .ok) else (w, .refused)
new:      | .start q => if ((r.share = true) ∧ (q.partOf r)) ∨ (q.nothing) then ({ w with procs := w.procs ++ [q] }, .ok) else (w, .refused)
new:    -- without `share`, whatever the program starts has no rights
new:    (r.share = false → ∀ q ∈ (play p n { w with procs := [r] } []).1.procs.drop 1, q.nothing) ∧
new:  def Rights.partOf (q r : Rights) : Prop := (q.within r) ∧ (q.keys = true → r.keys = true) ∧ (q.screen = true → r.screen = true)
new:  def Rights.nothing (q : Rights) : Prop := (q.read = []) ∧ (q.write = []) ∧ (q.keys = false) ∧ (q.screen = false) ∧ (q.share = false)
```
**spec/Typing.lean**
```
old:  def allRights (l : Layout) (ws : List Word) : Option (Rights × List Word) := if ws.head? = some keysWord then rights l ws.tail ⟨[], [], true, false⟩ else rights l ws ⟨[], [], false, false⟩
new:  def allRights (l : Layout) (ws : List Word) : Option (Rights × List Word) :=
new:    let (k, ws) := front keysWord ws; let (s, ws) := front shareWord ws; rights l ws ⟨[], [], k, false, s⟩
new:  def shareWord : Word := [115, 104, 97, 114, 101, 58]
new:  def front (w : Word) (ws : List Word) : Bool × List Word := if ws.head? = some w then (true, ws.tail) else (false, ws)
```
**level/One.lean**
```
old:  def KeysStay (found : Nat → Prop) (s v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = n8 s.mem (CEL + 224)) ∧ (∀ (k : Nat), (k ≠ 0) → Deal.Lay v.mem k → (Deal.Lay s.mem k) ∨ (found k))
new:  def KeysStay (found : Nat → Prop) (s v : Sys.State) : Prop := ∀ (k : Nat), (k ≠ 0) → Deal.Lay v.mem k → (Deal.Lay s.mem k) ∨ (found k)
old:  def KeysBegin (k : Sandbox.Rights) (v : Sys.State) : Prop := (n8 v.mem (CEL + 224) = if k.keys = true then 1 else 0) ∧ (∀ (i : Nat), (i < 8) → n8 v.mem (CEL + 256 + 8 * i) = 0)
new:  def KeysBegin (v : Sys.State) : Prop := ∀ (i : Nat), (i < 8) → n8 v.mem (CEL + 256 + 8 * i) = 0
old:    | begins (v : Sys.State) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → (KeysBegin k v) → Started fails gone full long b f k ws t r
new:    | begins (v : Sys.State) : Enters 0 v r → (v.disk = t.disk) → Fresh 0 f (Sandbox.input ws) k v → (Sys.Unmarked v.mem) → (n8 v.mem (CEL + 48) = n8 t.mem (CEL + 48)) → (KeysBegin v) → Started fails gone full long b f k ws t r
```
**proofs/Rounds.lean**
```
old:  def table (m : Mem) (a : Nat) : Rights := ⟨sp (n8 m a) m (a + 16), sp (n8 m (a + 8)) m (a + 144), false, false⟩
new:  def table (m : Mem) (a : Nat) : Rights := ⟨sp (n8 m a) m (a + 16), sp (n8 m (a + 8)) m (a + 144), false, false, false⟩
old:  def flat (k : Rights) : Rights := ⟨k.read, k.write, false, false⟩
new:  def flat (k : Rights) : Rights := ⟨k.read, k.write, false, false, false⟩
old:  def shows (f i : Nat) : Nat × Nat := if f = 8 ∨ f = 12 then (PRC i + 832, 464) else if f = 10 then (PRC i + 832, 768) else if f = 17 then (NEW, 544) else if f = 18 then (BLK, 560) else if f = 14 then (BLK, 512) else (0, 0)
new:  def shows (f i : Nat) : Nat × Nat := if f = 8 ∨ f = 12 then (PRC i + 832, 472) else if f = 10 then (PRC i + 832, 784) else if f = 17 then (NEW, 544) else if f = 18 then (BLK, 560) else if f = 14 then (BLK, 512) else (0, 0)
new:  def wordOf (k : Rights) : Nat := (if k.keys = true then 1 else 0) + (if k.share = true then 2 else 0)
new:  def WORD (j : Nat) : Nat := PRC j + 1296
new:  def rightsIn (m : Mem) (a w : Nat) : Rights := ⟨(table m a).read, (table m a).write, decide (n8 m w % 2 = 1), false, decide (n8 m w / 2 % 2 = 1)⟩
new:  def rightsOf (m : Mem) (j : Nat) : Rights := rightsIn m (ROW j) (WORD j)
```
**proofs/Deal.lean**
```
old:  def MayWait (m : Sys.Mem) (j : Nat) : Prop := (n8 m (CEL + 224) ≠ 0) ∧ (j = 0) ∧ (Sys.kept m j 7 ≤ 10000)
new:  def MayWait (m : Sys.Mem) (j : Nat) : Prop := ((rightsOf m j).keys = true) ∧ (Sys.kept m j 7 ≤ 10000)
old:    wait : Sys.kept s.mem j 0 = 6 → (v.disk = s.disk) ∧ (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Lay s.mem k ∨ found k) ∧ Hands j s v k) ∨ (silent ∧ Says j s v 0 noByte)) ∧
new:    wait : Sys.kept s.mem j 0 = 6 → (v.disk = s.disk) ∧ (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Taken s.mem v.mem k ∨ found k) ∧ Hands j s v k) ∨ (silent ∧ Says j s v 0 noByte)) ∧
old:      (¬ MayWait s.mem j → Says j s v (if n8 s.mem (CEL + 224) ≠ 0 ∧ j = 0 then err 22 else err 13) noByte)
new:      (¬ MayWait s.mem j → Says j s v (if (rightsOf s.mem j).keys = true then err 22 else err 13) noByte)
old:    rights : table v.mem (ROW j) = Sys.flat q
new:    rights : rightsOf v.mem j = q
old:  def note (j i : Nat) : Prop := PRC j + 1296 ≤ i ∧ i < PRC j + 1600
new:  def note (j i : Nat) : Prop := PRC j + 1304 ≤ i ∧ i < PRC j + 1616
old:    its : Its false (Sys.kept m j 7) 304
new:    its : Its false (Sys.kept m j 7) 312
old:    rights : table m (lay j (Sys.kept m j 7) + 32) = q
new:    word : n8 m (lay j (Sys.kept m j 7) + 304) ≤ 3
new:    rights : rightsIn m (lay j (Sys.kept m j 7) + 32) (lay j (Sys.kept m j 7) + 304) = q
old:  def Fine (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop := (j < 3) ∧ (Its false code c) ∧ (Its false input n) ∧ (c ≤ 0x1FF000) ∧ (n ≤ 0x100000) ∧ (q.within (table m (ROW j)))
new:  def Fine (j : Nat) (m : Sys.Mem) (code c input n : Nat) (q : Sandbox.Rights) : Prop := (j < 3) ∧ (Its false code c) ∧ (Its false input n) ∧ (c ≤ 0x1FF000) ∧ (n ≤ 0x100000) ∧ ((((rightsOf m j).share = true) ∧ (q.partOf (rightsOf m j))) ∨ (q.nothing))
old:    (¬ MayWait s.mem j → GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (if n8 s.mem (CEL + 224) ≠ 0 ∧ j = 0 then err 22 else err 13) noByte) ∧
new:    (¬ MayWait s.mem j → GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v (if (rightsOf s.mem j).keys = true then err 22 else err 13) noByte) ∧
old:    (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Lay s.mem k ∨ k = n8 s.mem (CEL + 16)) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ Hands j s v k)) ∨
new:    (MayWait s.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (GoesOn s j fun _ v => (v.disk = s.disk) ∧ (Taken s.mem v.mem k ∨ k = n8 s.mem (CEL + 16)) ∧ Hands j s v k)) ∨
new:  def Taken (m m' : Sys.Mem) (k : Nat) : Prop := ∃ (i : Nat), (i < 8) ∧ (n8 m (CEL + 256 + 8 * i) = k) ∧ (n8 m' (CEL + 256 + 8 * i) = 0)
```

# The lists of `change.sh` and `carry.sh`
`change.names` and `carry.names` named 2 and 31 theorems, but no script compared them, and nothing was recorded for them. Now both scripts do. The two lists are recorded for the first time, so there is no old text. `all.sh` runs every script and fails if a list in `pins/` was not compared exactly once.
