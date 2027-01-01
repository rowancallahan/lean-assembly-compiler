/- THE BOX, for its owner to read: the interface and the promise. No processor is in here. -/
namespace Box

structure Range where (first count : UInt64)           -- `count` blocks from `first` on
/-- built in: the program's rights, the size of the disk, where its memory begins and how long -/
structure Setup where
  (read write : List Range) (blocks start length : UInt64)
def may (l : List Range) (b : UInt64) : Prop := ∃ r ∈ l, r.first ≤ b ∧ b - r.first < r.count
abbrev Block := List UInt8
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
for whatever chance and time decide. -/
structure Adapter (R S : Type) where
  enter : S → Nat → R → List UInt8 → Reason × R × List UInt8
  call : R → Call
  answer : R → UInt64 → R
/-- ASSUMED, to be proved for each adapter: the program depends on nothing of the system. -/
def Adapter.Good {R S} (a : Adapter R S) : Prop := ∀ s s' t r m, a.enter s t r m = a.enter s' t r m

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

structure World (R : Type) where                       -- all that changes but the system's memory
  (regs : R) (memory : List UInt8) (disk : Disk) (out : List UInt8) (stopped : Bool)
def errno (n : UInt64) : UInt64 := 0 - n
def bytes (m : List UInt8) (o n : UInt64) : List UInt8 := (m.drop o.toNat).take n.toNat
def store (m : List UInt8) (o : UInt64) (x : List UInt8) : List UInt8 :=
  m.take o.toNat ++ x ++ m.drop (o.toNat + x.length)
def perform {R S} (a : Adapter R S) (v : Driver) (t : Nat) (w : World R) : Act → World R
  | .answer x => { w with regs := a.answer w.regs x }
  | .print o n => { w with out := w.out ++ bytes w.memory o n, regs := a.answer w.regs n }
  | .read b o => match v.read t w.disk b with
    | some x => { w with memory := store w.memory o x, regs := a.answer w.regs 0 }
    | none => { w with regs := a.answer w.regs (errno 5) }
  | .write b o =>
    let done := v.write t w.disk b (bytes w.memory o 512)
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
end Box
