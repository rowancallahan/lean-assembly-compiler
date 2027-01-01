/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE MAIN STATEMENTS. Two promises about the linked system `image`.
Both have `NanoDoes` (Kernel.lean) as a premise here. It is PROVED: `Link.nanoDoes`
(Link/NanoDoes.lean). The statements without it are in Link/Proved.lean.

SAFETY, at every moment: no block outside the write rights changes, and the kernel never gives up.
Proved: `theorem safety` (KernelSafe.lean).

SERVES, whenever the program comes back: an allowed request is carried out, a refused or meaningless
one gets an error (the seven cases of `Right`). NOT promised: that the disk ever succeeds, or how
long anything takes. Proved: `theorem serves` (KernelServes.lean).

The words used (drivers, `Step`, `Boot`, `Fits`) are in Kernel.lean; rights and requests in
Box/Interface.lean. `headline_pin.sh` notices any change of this text. -/
import Restricted.Kernel
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/- 1. SAFETY. -/

/-- nothing bad happens, at any moment -/
structure Safety [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (I : Image) : Prop where
  /-- whatever the program does, at every moment: no block outside its rights is changed -/
  changes_nothing : ∀ (v : Driver), v.Good → ∀ u program x y, Fits I u → NanoDoes I →
    Boot I u program x → Reach I v u.blocks x y → ∀ b, ¬ may u.write b → y.disk b = x.disk b
  /-- our own code never gives up -/
  no_panic : ∀ (v : Driver), v.Good → ∀ u program x y, Fits I u → NanoDoes I →
    Boot I u program x → Reach I v u.blocks x y → ¬ atM y.s I.panic
  /-- the claims above are not true only because the machine stops in the model: in Machine mode
  (our code, and the calls of the drivers and of nano's code) there is always a next step -/
  not_stuck : ∀ (v : Driver), v.Good → ∀ u program x y, Fits I u → NanoDoes I →
    Boot I u program x → Reach I v u.blocks x y →
    y.s.regs.get? .cur_privilege = some .Machine → ∃ z, Step I v u.blocks y z
  /-- the claims above are not about nothing: there is a start -/
  boot_meetable : ∃ u program x, Fits I u ∧ Boot I u program x

/- 2. SERVES. -/

/-- every run from `x` gets to where a round ends (`Arrived`), never stuck on the way, and at the
first such state `post` holds -/
inductive First (I : Image) (v : Driver) (blocks : UInt64) (post : Mc → Prop) : Mc → Prop where
  | here (x : Mc) : Arrived I x.s → post x → First I v blocks post x
  | step (x : Mc) : ¬ Arrived I x.s → (∃ y, Step I v blocks x y) →
      (∀ y, Step I v blocks x y → First I v blocks post y) → First I v blocks post x

/-- the machine holds the world `R`, after round `n`: at the top of the loop, or at `halt` where the
run ends -/
def Shows (I : Image) (halt : BitVec 64) (n : Nat) (R : World (List UInt64)) (z : Mc) : Prop :=
  R.regs.length = 50 ∧ Holds z.s I.P.toNat (words R.regs) ∧ R.memory.length = winSize ∧
    Holds z.s window R.memory ∧ z.disk = R.disk ∧ z.out = R.out ∧
    (R.stopped = false ∧ atM z.s I.run ∨
      R.stopped = true ∧ atM z.s halt) ∧ z.round = n

/-- the answer `x` is in `a0` and the program goes on after the call; no other register changed -/
def Says (a b : World (List UInt64)) (x : UInt64) : Prop :=
  b.stopped = false ∧ b.regs = answerP a.regs x

/-- disk, program memory and screen are as before -/
def Untouched (a b : World (List UInt64)) : Prop :=
  b.disk = a.disk ∧ b.memory = a.memory ∧ b.out = a.out

/-- WHAT IS RIGHT. `a` is the world when the program comes back, `b` when the system is done.
`call`: it came back by a system call. `c`: the call's number and arguments. `t`: the round (the disk
may fail in one round and not in another). -/
structure Right (v : Driver) (u : Setup) (t : Nat) (call : Bool) (c : Call)
    (a b : World (List UInt64)) : Prop where
  /-- No system call (a fault, a breakpoint, an illegal instruction, the time limit: any other
  trap): the run ends, and nothing is changed. -/
  trap : call = false → b.stopped = true ∧ Untouched a b
  /-- EXIT. The run ends, and nothing is changed. -/
  exit : call = true → c.number = 93 → b.stopped = true ∧ Untouched a b
  /-- ALLOWED READ of a block on the disk into 512 bytes of the program's memory: the bytes are the
  block and the answer is 0. If the disk fails: the answer is EIO and nothing is changed. -/
  read : call = true → c.number = 0x10000 → c.a0 < u.blocks → may u.read c.a0 →
    Box.Inside u c.a1 512 → b.disk = a.disk ∧ b.out = a.out ∧
    match v.read t a.disk c.a0 with
    | some _ => Says a b 0 ∧ b.memory = store a.memory (c.a1 - u.start) (a.disk c.a0).toList
    | none => Says a b (errno 5) ∧ b.memory = a.memory
  /-- ALLOWED WRITE from 512 bytes of the program's memory: the block holds them, no other block is
  changed, the answer is 0. If the disk fails: the answer is EIO, and that one block may then hold
  anything. -/
  write : call = true → c.number = 0x10001 → c.a0 < u.blocks → may u.write c.a0 →
    Box.Inside u c.a1 512 → b.memory = a.memory ∧ b.out = a.out ∧
    (∀ n, n ≠ c.a0 → b.disk n = a.disk n) ∧
    if (v.write t a.disk c.a0 (blockAt a.memory (c.a1 - u.start))).2 = true
    then Says a b 0 ∧ b.disk c.a0 = blockAt a.memory (c.a1 - u.start)
    else Says a b (errno 5)
  /-- REFUSED: a block on the disk that the rights do not give. The answer is EACCES, and nothing
  is changed. -/
  refused : call = true → c.a0 < u.blocks →
    (c.number = 0x10000 ∧ ¬ may u.read c.a0) ∨ (c.number = 0x10001 ∧ ¬ may u.write c.a0) →
    Says a b (errno 13) ∧ Untouched a b
  /-- PRINT of at most 512 bytes of the program's memory: exactly those bytes are added to the
  screen, and the answer is how many. -/
  print : call = true → c.number = 64 → c.a0 = 1 → c.a2 ≤ 512 → Box.Inside u c.a1 c.a2 →
    Says a b c.a2 ∧ b.disk = a.disk ∧ b.memory = a.memory ∧
    b.out = a.out ++ bytes a.memory (c.a1 - u.start) c.a2
  /-- ANYTHING ELSE (an unknown number, a block that is not on the disk, bytes outside the
  program's memory, more than 512 to print): an error number, and nothing is changed. -/
  other : call = true → c.number ≠ 93 →
    ¬ ((c.number = 0x10000 ∨ c.number = 0x10001) ∧ c.a0 < u.blocks ∧
      (Box.Inside u c.a1 512 ∨ (c.number = 0x10000 ∧ ¬ may u.read c.a0) ∨
        (c.number = 0x10001 ∧ ¬ may u.write c.a0))) →
    ¬ (c.number = 64 ∧ c.a0 = 1 ∧ c.a2 ≤ 512 ∧ Box.Inside u c.a1 c.a2) →
    (∃ e, 0 < e ∧ e < 4096 ∧ Says a b (errno e)) ∧ Untouched a b

/-- SERVES. From any moment at which the program has just given the processor back (`y`, at the
instruction after `call down`), with its saved registers `q` and memory `w`: every run gets to a
state that holds a world `b` that is right. If the run goes on, it is back at the top of the loop;
if not, it is at `stop` after a call and at `killed` after anything else. -/
structure Serves [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (I : Image) : Prop where
  serves : ∀ (v : Driver), v.Good → ∀ (u : Setup) program x y, Fits I u → NanoDoes I →
    Boot I u program x → Reach I v u.blocks x y → atM y.s 0x8000006c →
    ∀ q : List UInt64, q.length = 50 → Holds y.s I.P.toNat (words q) →
    ∀ w : List UInt8, w.length = winSize → Holds y.s window w →
    First I v u.blocks (fun z => ∃ b,
      Shows I (if reg y.s 10 = 8 then I.stop else I.killed) y.round b z ∧
      Right v u (y.round - 1) (decide (reg y.s 10 = 8)) (callIn q)
        ⟨q, w, y.disk, y.out, false⟩ b) y

end Restricted.Kernel
