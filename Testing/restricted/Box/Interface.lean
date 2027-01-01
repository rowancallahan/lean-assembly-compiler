/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE BOX, for its owner to read: the interface and the promise. No processor is in here. -/
namespace Box

structure Range where (first count : UInt64)           -- `count` blocks from `first` on
/-- built in: the program's rights, the size of the disk, where its memory begins and how long -/
structure Setup where
  (read write : List Range) (blocks start length : UInt64)
def may (l : List Range) (b : UInt64) : Prop := ∃ r ∈ l, r.first ≤ b ∧ b - r.first < r.count
abbrev Block := Vector UInt8 512                       -- exactly 512 bytes
abbrev Disk := UInt64 → Block
/-- a request, as the program leaves it in its registers -/
structure Call where (number a0 a1 a2 : UInt64)
/-- what the shared part decides -/
inductive Act where
  | answer (x : UInt64) | print (offset length : UInt64)
  | read (block offset : UInt64) | write (block offset : UInt64) | stop
abbrev Decide := Setup → Call → Act
inductive Reason where | call | timer | fault

/-- ONE FOR EACH INSTRUCTION SET. `enter` runs the program until it comes back. `R`: its
registers. `S`: all of the system that it must not see. The `Nat`: which time this is; it stands
for whatever chance and time decide. That it changes no memory but the window it returns is
not said here (there is no other memory here): each adapter's own theorem has to say it. -/
structure Adapter (R S : Type) where
  enter : S → Nat → R → List UInt8 → Reason × R × List UInt8
  call : R → Call
  answer : R → UInt64 → R
/-- ASSUMED, to be proved for each adapter: the program depends on nothing of the system. -/
structure Adapter.Good {R S} (a : Adapter R S) : Prop where
  alike : ∀ s s' t r m, a.enter s t r m = a.enter s' t r m
  /-- the window it hands back is as long as the one it got -/
  sized : ∀ s t r m, (a.enter s t r m).2.2.length = m.length

/-- ONE FOR EACH MACHINE: the disk and its driver. `write` also says whether it went well. -/
structure Driver where
  read : Nat → Disk → UInt64 → Option Block
  write : Nat → Disk → UInt64 → Block → Disk × Bool
/-- ASSUMED of the driver and the disk -/
structure Driver.Good (v : Driver) : Prop where
  read_true : ∀ t d n x, v.read t d n = some x → x = d n
  read_fails_alike : ∀ t d d' n, v.read t d n = none → v.read t d' n = none
  write_only : ∀ t d n x c, c ≠ n → (v.write t d n x).1 c = d c
  write_fails_alike : ∀ t d d' n x, (v.write t d n x).2 = (v.write t d' n x).2
  write_alike : ∀ t d d' n x, d n = d' n → (v.write t d n x).1 n = (v.write t d' n x).1 n
  write_done : ∀ t d n x, (v.write t d n x).2 = true → (v.write t d n x).1 n = x

structure World (R : Type) where                       -- all that changes but the system's memory
  (regs : R) (memory : List UInt8) (disk : Disk) (out : List UInt8) (stopped : Bool)
def errno (n : UInt64) : UInt64 := 0 - n
def bytes (m : List UInt8) (o n : UInt64) : List UInt8 := (m.drop o.toNat).take n.toNat
def store (m : List UInt8) (o : UInt64) (x : List UInt8) : List UInt8 :=
  m.take o.toNat ++ x ++ m.drop (o.toNat + x.length)
/- `bytes`, `store` and `blockAt` answer for any offset (they cut off, lengthen, fill with 0). The
real code does not: it would reach the system's memory. So `Promise.stays_inside` forbids it. -/
def blockAt (m : List UInt8) (o : UInt64) : Block := Vector.ofFn fun i => m.getD (o.toNat + i.val) 0
/-- the `n` bytes at offset `o` are inside the window (no overflow) -/
def Within (u : Setup) (o n : UInt64) : Prop := n ≤ u.length ∧ o ≤ u.length - n
def InWindow (u : Setup) : Act → Prop
  | .print o n => Within u o n
  | .read _ o => Within u o 512
  | .write _ o => Within u o 512
  | _ => True
def perform {R S} (a : Adapter R S) (v : Driver) (t : Nat) (w : World R) : Act → World R
  | .answer x => { w with regs := a.answer w.regs x }
  | .print o n => { w with out := w.out ++ bytes w.memory o n, regs := a.answer w.regs n }
  | .read b o => match v.read t w.disk b with
    | some x => { w with memory := store w.memory o x.toList, regs := a.answer w.regs 0 }
    | none => { w with regs := a.answer w.regs (errno 5) }
  | .write b o =>
    let done := v.write t w.disk b (blockAt w.memory o)
    { w with disk := done.1, regs := a.answer w.regs (if done.2 then 0 else errno 5) }
  | .stop => { w with stopped := true }
/-- `n` rounds: run the program; if it asked, decide and do; the system's memory may be anything -/
def play {R S} (a : Adapter R S) (v : Driver) (dec : Decide) (u : Setup) (sys : Nat → S)
    (w : World R) : Nat → World R
  | 0 => w
  | n + 1 =>
    let x := play a v dec u sys w n
    if x.stopped then x else match a.enter (sys n) n x.regs x.memory with
      | (.call, r, m) => perform a v n { x with regs := r, memory := m } (dec u (a.call r))
      | (_, r, m) => { x with regs := r, memory := m, stopped := true }

/-- THE PROMISE, whatever the program is (it is inside `a`), after any number of rounds `n`. -/
structure Promise (dec : Decide) : Prop where
  /-- whatever it is told to print, read or write lies inside the window -/
  stays_inside : ∀ u c, InWindow u (dec u c)
  /-- the window never grows or shrinks -/
  nothing_grows : ∀ {R S} (a : Adapter R S) (v : Driver), a.Good → ∀ u sys (w : World R) n,
    w.memory.length = u.length.toNat → (play a v dec u sys w n).memory.length = u.length.toNat
  /-- it changes nothing: a block that it may not write is as it was -/
  changes_nothing : ∀ {R S} (a : Adapter R S) (v : Driver), v.Good → ∀ u sys (w : World R) n b,
    ¬ may u.write b → (play a v dec u sys w n).disk b = w.disk b
  /-- it learns nothing: change the blocks that it may not read, and the system's memory, and it
  runs the same, byte for byte. Nothing is said about how long things take. -/
  learns_nothing : ∀ {R S} (a : Adapter R S) (v : Driver), a.Good → v.Good →
    ∀ u sys sys' (w : World R) (d : Disk) n, (∀ b, may u.read b → d b = w.disk b) →
    let x := play a v dec u sys w n
    let y := play a v dec u sys' { w with disk := d } n
    y.regs = x.regs ∧ y.memory = x.memory ∧ y.out = x.out ∧ y.stopped = x.stopped
/-- the `n` bytes at `a` lie in the program's memory -/
def Inside (u : Setup) (a n : UInt64) : Prop := u.start ≤ a ∧ n ≤ u.length ∧ a - u.start ≤ u.length - n
/-- IT SERVES: what a request does to the world `w`. (0x10000: read a block; 0x10001: write one.) -/
structure Serves (dec : Decide) : Prop where
  reads : ∀ {R S} (a : Adapter R S) (v : Driver) u c t (w : World R) x, c.number = 0x10000 →
    c.a0 < u.blocks → may u.read c.a0 → Inside u c.a1 512 → v.read t w.disk c.a0 = some x →
    perform a v t w (dec u c) =
      { w with memory := store w.memory (c.a1 - u.start) x.toList, regs := a.answer w.regs 0 }
  writes : ∀ {R S} (a : Adapter R S) (v : Driver), v.Good → ∀ u c t (w : World R), c.number = 0x10001 →
    c.a0 < u.blocks → may u.write c.a0 → Inside u c.a1 512 →
    let x := blockAt w.memory (c.a1 - u.start)
    (v.write t w.disk c.a0 x).2 = true →
    let y := perform a v t w (dec u c)
    y.disk c.a0 = x ∧ (∀ b, b ≠ c.a0 → y.disk b = w.disk b) ∧ y.regs = a.answer w.regs 0 ∧
      y.memory = w.memory ∧ y.out = w.out ∧ y.stopped = w.stopped
  /-- without the right: the answer is EACCES, and nothing else changes -/
  refuses : ∀ {R S} (a : Adapter R S) (v : Driver) u c t (w : World R), c.a0 < u.blocks →
    (c.number = 0x10000 ∧ ¬ may u.read c.a0) ∨ (c.number = 0x10001 ∧ ¬ may u.write c.a0) →
    perform a v t w (dec u c) = { w with regs := a.answer w.regs (errno 13) }
  prints : ∀ {R S} (a : Adapter R S) (v : Driver) u c t (w : World R), c.number = 64 → c.a0 = 1 →
    c.a2 ≤ 512 → Inside u c.a1 c.a2 →
    perform a v t w (dec u c) =
      { w with out := w.out ++ bytes w.memory (c.a1 - u.start) c.a2, regs := a.answer w.regs c.a2 }
end Box
