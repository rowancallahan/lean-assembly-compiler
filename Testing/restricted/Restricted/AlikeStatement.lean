/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE PROGRAM LEARNS NOTHING. The statement; the proof is `learns` (AlikeKernel.lean).

Like `safety` and `serves`: for any good driver and disk, any rights and any program, started from
reset (`Boot`). It speaks of TWO executions.

STARTS EQUAL: the system and the program as loaded, the rights, ALL registers at reset (the 182 of
SAME_START.md, clocks included), nothing printed yet.
MAY DIFFER: every block of the disk that the program may not read, and all memory that `Boot`
does not fix (the system's own).
THE SAME IN BOTH: the log, that is, after which of the program's instructions time passed, and the
clock values it brought. The log is read off each execution; nothing chooses it.

Then:
 `printed`: the bytes shown by one are the start of the bytes shown by the other, at all moments.
 `ends`:    where a round ends (top of the loop, `stop`, `killed`), both are at the same such place,
            after as many rounds, with the same bytes shown, the same 32 saved words of the
            program, the same program memory and the same readable blocks.
 `both`:    for each such execution from one start there is one from the other with the same log.
            (So the two above are not true only because the second execution cannot happen.)

NOT COVERED: how long anything takes. The log counts the program's instructions, not ours; in the
model the clock stands still while our code runs. A system whose number of own instructions
depends on a hidden block passes. What the program can measure of time goes into the log, so a
system that is slower for some secrets is NOT caught. Also not covered: what a real hart keeps outside the model
(caches, the LR/SC reservation). -/
import Restricted.AlikeTime
import Restricted.KernelSafe
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- `Ran mstep x l y`: an execution from `x` to `y` whose log is `l`. What the processor does in
User mode is the model's; `none` is an instruction of the program (`try_step 0 true`), `some k` is
the clock, and an idle step (any other step, e.g. of a waiting hart) is not written. All other steps are `mstep` and are not written. -/
inductive Ran (mstep : Mc → Mc → Prop) (x : Mc) : List (Option Tick) → Mc → Prop
  | here : Ran mstep x [] x
  /- one fixed choice of `try_step`'s arguments: the log still loses no execution (AlikeLog.lean) -/
  | instr {l y s' b} : Ran mstep x l y → User y.s → try_step 0 true y.s = .ok b s' →
      Ran mstep x (l ++ [none]) { y with s := s' }
  | wait {l y v} : Ran mstep x l y → User y.s → StepTo y.s (idle y.s v) →
      Ran mstep x l { y with s := idle y.s v }
  | time {l y} (k : Tick) : Ran mstep x l y → User y.s →
      Ran mstep x (l ++ [some k]) { y with s := tick y.s k }
  | system {l y z} : Ran mstep x l y → ¬ User y.s → mstep y z → Ran mstep x l z

/-- where a round ends -/
inductive Place where | run | stop | killed

def Place.addr (I : Image) : Place → BitVec 64
  | .run => I.run
  | .stop => I.stop
  | .killed => I.killed

/-- two machines at place `p` show the same: rounds, bytes printed, the program's 32 saved words
(256 bytes at `P`: pc and x1..x31), its memory (the window), and the blocks it may read -/
structure SameEnd (I : Image) (u : Setup) (p : Place) (y y' : Mc) : Prop where
  there : atM y'.s (p.addr I)
  rounds : y.round = y'.round
  out : y.out = y'.out
  saved : ∀ i < 256, y.s.mem[I.P.toNat + i]? = y'.s.mem[I.P.toNat + i]?
  window : ∀ i < winSize, y.s.mem[Kernel.window + i]? = y'.s.mem[Kernel.window + i]?
  disk : ∀ b, may u.read b → y.disk b = y'.disk b

/-- two starts that a program with the rights `u` must not be able to tell apart -/
structure TwoStartsFor (F : BitVec 64 → Prop) (I : Image) (u : Setup) (program : List UInt8)
    (x x' : Mc) : Prop where
  /-- each is a machine just after reset, with the system, the same program and the same rights
  loaded (`Boot`, Kernel.lean) -/
  boot : BootFor F I u program x
  boot' : BootFor F I u program x'
  /-- every register has the same value -/
  regs : x.s.regs = x'.s.regs
  /-- the disks hold the same in every block that the program may read -/
  disk : ∀ b, may u.read b → x.disk b = x'.disk b

/-- THE PROGRAM LEARNS NOTHING. `sys v blocks` is the system's step; for the kernel it is
`Step I v blocks`. -/
structure LearnsNothingFor (F : BitVec 64 → Prop) (I : Image)
    (sys : Driver → UInt64 → Mc → Mc → Prop) : Prop where
  printed : ∀ (v : Driver),
    /- the disk and its driver do as `Driver.Good` says (Box/Interface.lean). Among that: whether
    a read or a write fails does not depend on what the blocks hold. -/
    v.Good →
    /- any rights `u`, any program; `x`, `x'` the two starts, `y`, `y'` two later moments,
    `l` the log -/
    ∀ u program x x' l y y',
    /- the rights fit this kernel: the program's memory is the window -/
    Fits I u →
    /- the two starts, above -/
    TwoStartsFor F I u program x x' →
    /- `y` is reached from `x` with the log `l`, and `y'` from `x'` with the same log -/
    Ran (sys v u.blocks) x l y → Ran (sys v u.blocks) x' l y' →
    y.out <+: y'.out ∨ y'.out <+: y.out
  ends : ∀ (v : Driver), v.Good → ∀ u program x x' l y y' (p p' : Place), Fits I u →
    TwoStartsFor F I u program x x' → Ran (sys v u.blocks) x l y → Ran (sys v u.blocks) x' l y' →
    /- `y` is where a round ends, at `p`, and `y'` at `p'` -/
    atM y.s (p.addr I) → atM y'.s (p'.addr I) →
    p = p' ∧ SameEnd I u p y y'
  both : ∀ (v : Driver), v.Good → ∀ u program x x' l y (p : Place), Fits I u →
    TwoStartsFor F I u program x x' → Ran (sys v u.blocks) x l y → atM y.s (p.addr I) →
    ∃ y', Ran (sys v u.blocks) x' l y' ∧ atM y'.s (p.addr I)

/-- two starts of the full processor -/
abbrev TwoStarts := TwoStartsFor fullMisa

/-- the statement for the full processor -/
abbrev LearnsNothing := LearnsNothingFor fullMisa

theorem TwoStartsFor.ok {F I u program x x'} (t : TwoStartsFor F I u program x x') :
    TwoStartsFor MisaOk I u program x x' := ⟨t.boot.ok, t.boot'.ok, t.regs, t.disk⟩

/-- proved for every processor with C, M, S, U: holds for any smaller set `F` -/
theorem LearnsNothingFor.of {F I sys} (h : LearnsNothingFor MisaOk I sys) : LearnsNothingFor F I sys :=
  ⟨fun v g u p x x' l y y' f t => h.printed v g u p x x' l y y' f t.ok,
    fun v g u p x x' l y y' q q' f t => h.ends v g u p x x' l y y' q q' f t.ok,
    fun v g u p x x' l y q f t => h.both v g u p x x' l y q f t.ok⟩

/-- What is to be proved about the linked kernel. -/
def Goal : Prop :=
  /- the functions that the model leaves open (reservations, random bits, the terminal) change no
  rights, no memory and no device, and give equal answers in states the program cannot tell apart -/
  ∀ [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel]
    [LocalHooks Kernel.window (Kernel.window + winSize)],
    /- nano's compiled `decide` does what its Lean function says (nano's side; Link/NanoDoes.lean) -/
    NanoDoes image →
    LearnsNothing image (Step image)

end Restricted.Kernel
