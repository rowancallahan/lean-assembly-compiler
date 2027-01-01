/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The machine with a moving clock (`StepReal`) and what is to be shown of it. The three contracts
are today's with `mtime`, `mcycle`, `mip` left out of `csr`; real/Claim2.lean shows them true of real
driver runs. The statements at the end are STATEMENTS ONLY: none is proved yet. -/
import Restricted.Headline
import Clock.Tick
import Restricted.WayOps

namespace ClockReal
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc)

/-- the registers that a driver call may change besides those of the calling convention -/
def timed : List Register := [.mtime, .mcycle, .mip]

def Kept (s s' : St) : Prop := ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
  r ≠ .minstret_increment → r ∉ timed → s'.regs.get? r = s.regs.get? r

structure Returns2 (s s' : St) : Prop where
  back : pc s' = some (reg s 1)
  saved : ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], reg s' j = reg s j
  csr : Kept s s'
  there : ∀ r, s.regs.contains r = true → s'.regs.contains r = true
  bytes : ∀ a : Nat, (s.mem[a]?).isSome = true → (s'.mem[a]?).isSome = true

structure InitDoes2 (I : Image) (blocks : UInt64) (x y : Mc) : Prop where
  ret : ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26], reg y.s j = reg x.s j
  back : pc y.s = some (reg x.s 1)
  csr : Kept x.s y.s
  there : ∀ r, x.s.regs.contains r = true → y.s.regs.contains r = true
  bytes : ∀ a : Nat, (x.s.mem[a]?).isSome = true → (y.s.mem[a]?).isSome = true
  blocks : (reg y.s 27).toNat = blocks.toNat
  mem : SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat)]
  rest : y.disk = x.disk ∧ y.out = x.out ∧ y.round = x.round

structure IoGives2 (I : Image) (v : Driver) (x y : Mc) : Prop where
  ret : Returns2 x.s y.s
  read : reg x.s 10 = 0 →
    y.disk = x.disk ∧
    SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat),
      (I.blockbuf.toNat, I.blockbuf.toNat + 512)] ∧
    match v.read (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 with
    | some b => reg y.s 10 = 0 ∧ Holds y.s I.blockbuf.toNat b.toList
    | none => reg y.s 10 ≠ 0
  write : reg x.s 10 ≠ 0 →
    SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat)] ∧
    ∀ b : Block, Holds x.s I.blockbuf.toNat b.toList →
      let r := v.write (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 b
      y.disk = r.1 ∧ (reg y.s 10 = 0 ↔ r.2 = true)
  rest : y.out = x.out ∧ y.round = x.round

structure PutDoes2 (x y : Mc) : Prop where
  ret : Returns2 x.s y.s
  mem : y.s.mem = x.s.mem
  out : ∃ l : List UInt8, l.length = (reg x.s 11).toNat ∧ Holds x.s (reg x.s 10).toNat l ∧
    y.out = x.out ++ l
  rest : y.disk = x.disk ∧ y.round = x.round

def IoDoes2 (I : Image) (v : Driver) (blocks : UInt64) (x y : Mc) : Prop :=
  Asked blocks x → IoGives2 I v x y

/-! ## the machine -/

/-- `Step`, but: before every instruction `mtime`, `mcycle`, `mip` take ANY values, in either mode
(so there is no separate `time` step), and the drivers may move them -/
inductive StepReal (I : Image) (v : Driver) (blocks : UInt64) : Mc → Mc → Prop where
  | cpu (x : Mc) (mtime mcycle mip : BitVec 64) (s' : St) (h : StepTo (ticked x.s mtime mcycle mip) s')
      (not_driver : ∀ d ∈ [I.blkInit, I.blkIo, I.putn], ¬ atM x.s d)
      (round : Nat) (counts : atM x.s I.run → round = x.round + 1)
      (keeps : ¬ atM x.s I.run → round = x.round) :
      StepReal I v blocks x { x with s := s', round := round }
  | init (x y : Mc) (at_ : atM x.s I.blkInit) (h : InitDoes2 I blocks x y) : StepReal I v blocks x y
  | io (x y : Mc) (at_ : atM x.s I.blkIo) (h : IoDoes2 I v blocks x y) : StepReal I v blocks x y
  | put (x y : Mc) (at_ : atM x.s I.putn) (h : PutDoes2 x y) : StepReal I v blocks x y

inductive Runs (R : Mc → Mc → Prop) (x : Mc) : Mc → Prop where
  | here : Runs R x x
  | more (y z : Mc) : Runs R x y → R y z → Runs R x z

/-! ## how a state of `StepReal` and one of `Step` are related -/

/-- the registers that may always differ. `mtimecmp` is written by box.S from the clock and read by
nothing in the model -/
def loose : List Register := [.mtime, .mcycle, .mip, .mtimecmp]

/-- box.S on the way down holds the clock in t1: from after `ld t1,-8(t0)` (word 40) up to and
including `ld t1,48(a0)` (word 51). box.S follows `decide`. -/
def Late (I : Image) (s : St) : Prop :=
  s.regs.get? .cur_privilege = some .Machine ∧
  ∃ k, 41 ≤ k ∧ k ≤ 51 ∧ pc s = some (I.decideEnd + BitVec.ofNat 64 (4 * k))

structure Rel (I : Image) (x y : Mc) : Prop where
  disk : x.disk = y.disk
  out : x.out = y.out
  round : x.round = y.round
  mem : x.s.mem = y.s.mem
  /-- what else a state holds -/
  rest : x.s.cycleCount = y.s.cycleCount ∧ x.s.sailOutput = y.s.sailOutput
  regs : ∀ r, r ∉ loose → r ≠ .x6 → x.s.regs.get? r = y.s.regs.get? r
  t1 : x.s.regs.get? .x6 = y.s.regs.get? .x6 ∨ Late I y.s
  there : ∀ r, y.s.regs.contains r = true → x.s.regs.contains r = true

/-! ## STATEMENTS, not proved -/

variable [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]

/-- every state of the moving-clock machine has a related state of today's, also in the middle of a
call -/
def Simulates (I : Image) (real : Driver → UInt64 → Mc → Mc → Prop) : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x0 x, Fits I u → Boot I u program x0 →
    Runs (real v u.blocks) x0 x → ∃ y, Reach I v u.blocks x0 y ∧ Rel I x y

/-- the moving-clock machine is not stuck in Machine mode -/
def NotStuckReal (I : Image) : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x0 x, Fits I u → Boot I u program x0 →
    Runs (StepReal I v u.blocks) x0 x → x.s.regs.get? .cur_privilege = some .Machine →
    ∃ z, StepReal I v u.blocks x z

/-- `First` for `StepReal` -/
inductive FirstReal (I : Image) (v : Driver) (blocks : UInt64) (post : Mc → Prop) : Mc → Prop where
  | here (x : Mc) : Arrived I x.s → post x → FirstReal I v blocks post x
  | step (x : Mc) : ¬ Arrived I x.s → (∃ y, StepReal I v blocks x y) →
      (∀ y, StepReal I v blocks x y → FirstReal I v blocks post y) → FirstReal I v blocks post x

/-- for `Serves`: where a round of today's machine ends, a round of the moving-clock machine ends, in
a related state -/
def EndCarries (I : Image) : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x0 x y (post : Mc → Prop), Fits I u → Boot I u program x0 →
    Runs (StepReal I v u.blocks) x0 x → Reach I v u.blocks x0 y → Rel I x y →
    First I v u.blocks post y → FirstReal I v u.blocks (fun x' => ∃ y', Rel I x' y' ∧ post y') x

/-! ### planted: a clock that writes t1 while the program runs -/

inductive StepBad (I : Image) (v : Driver) (blocks : UInt64) : Mc → Mc → Prop where
  | good (x y : Mc) : StepReal I v blocks x y → StepBad I v blocks x y
  | t1 (x : Mc) (user : x.s.regs.get? .cur_privilege = some .User) (w : BitVec 64) :
      StepBad I v blocks x { x with s := { x.s with regs := x.s.regs.insert .x6 w } }

/-- to be proved together with the three above -/
def BadIsRefused (I : Image) : Prop := ¬ Simulates I (StepBad I)

end ClockReal
