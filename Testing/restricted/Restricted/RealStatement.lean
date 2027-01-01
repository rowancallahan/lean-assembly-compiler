/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE PROGRAM LEARNS NOTHING, on a system whose clock moves before every instruction, ours too.

What the program can learn from the clock is NOT covered: the two runs see the same clock values.
The log gets them before each of the program's steps. Those of our own steps are not logged.

`Simulates` is what is still to be proved of the moving-clock system (not built yet). Until then
`learns_real` is conditional. -/
import Restricted.AlikeStatement
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- the clock moves: `mtime`, `mcycle`, `mip`, as in `StepReal`. `mtimecmp` stays. -/
def moved (s : St) (k : Tick) : St :=
  let r := s.regs.insert .mtime k.1
  let r := r.insert .mcycle k.2.1
  let r := r.insert .mip k.2.2.1
  { s with regs := r }

/-- an execution and its log. Before each step of the program the clock moves, and the values `k`
are logged. (The fourth value, `mtimecmp`, is not used: 0.) Steps of our code are `mstep`. -/
inductive RanReal (mstep : Mc → Mc → Prop) (x : Mc) : List (Option Tick) → Mc → Prop
  | here : RanReal mstep x [] x
  | instr {l y s' b} (k : Tick) : RanReal mstep x l y → User y.s → k.2.2.2 = 0#64 →
      try_step 0 true (moved y.s k) = .ok b s' →
      RanReal mstep x (l ++ [some k, none]) { y with s := s' }
  | wait {l y v} (k : Tick) : RanReal mstep x l y → User y.s → k.2.2.2 = 0#64 →
      StepTo (moved y.s k) (idle (moved y.s k) v) →
      RanReal mstep x (l ++ [some k]) { y with s := idle (moved y.s k) v }
  | system {l y z} : RanReal mstep x l y → ¬ User y.s → mstep y z → RanReal mstep x l z

/-- `x` with the clocks and counters at 0 -/
def noClock (x : Mc) : Mc :=
  let r := x.s.regs.insert .mtime (0#64)
  let r := r.insert .mcycle (0#64)
  let r := r.insert .minstret (0#64)
  let r := r.insert .mip (0#64)
  { x with s := { x.s with regs := r } }

/-- `TwoStarts`, but the clocks and counters may differ -/
structure TwoStartsReal (I : Image) (u : Setup) (program : List UInt8) (x x' : Mc) : Prop where
  boot : Boot I u program x
  boot' : Boot I u program x'
  regs : (noClock x).s.regs = (noClock x').s.regs
  disk : ∀ b, may u.read b → x.disk b = x'.disk b

/-- `LearnsNothing` with `RanReal` and `TwoStartsReal` -/
structure LearnsNothingReal (I : Image) (sys : Driver → UInt64 → Mc → Mc → Prop) : Prop where
  printed : ∀ (v : Driver), v.Good → ∀ u program x x' l y y', Fits I u →
    TwoStartsReal I u program x x' →
    RanReal (sys v u.blocks) x l y → RanReal (sys v u.blocks) x' l y' →
    y.out <+: y'.out ∨ y'.out <+: y.out
  ends : ∀ (v : Driver), v.Good → ∀ u program x x' l y y' (p p' : Place), Fits I u →
    TwoStartsReal I u program x x' →
    RanReal (sys v u.blocks) x l y → RanReal (sys v u.blocks) x' l y' →
    atM y.s (p.addr I) → atM y'.s (p'.addr I) → p = p' ∧ SameEnd I u p y y'
  both : ∀ (v : Driver), v.Good → ∀ u program x x' l y (p : Place), Fits I u →
    TwoStartsReal I u program x x' → RanReal (sys v u.blocks) x l y → atM y.s (p.addr I) →
    ∃ y', RanReal (sys v u.blocks) x' l y' ∧ atM y'.s (p.addr I)

/-- what two machines must have in common to show the same -/
structure LooksAs (y m : Mc) : Prop where
  mem : y.s.mem = m.s.mem
  disk : y.disk = m.disk
  out : y.out = m.out
  round : y.round = m.round
  at_ : ∀ a, atM y.s a ↔ atM m.s a

/-- what is to be proved of the system `real` against `model`, today's system -/
structure Simulates (I : Image) (real model : Driver → UInt64 → Mc → Mc → Prop) : Prop where
  start : ∀ u program x, Boot I u program x → Boot I u program (noClock x)
  /- every execution of `real` is one of `model`, also one that stops anywhere -/
  down : ∀ (v : Driver), v.Good → ∀ u program x l y, Fits I u → Boot I u program x →
    RanReal (real v u.blocks) x l y → ∃ m, Ran (model v u.blocks) (noClock x) l m ∧ LooksAs y m
  /- the second execution exists: `real` can follow `model` from `x'` with a log it had from `x` -/
  up : ∀ (v : Driver), v.Good → ∀ u program x x' l y m' (p : Place), Fits I u →
    TwoStartsReal I u program x x' → RanReal (real v u.blocks) x l y → atM y.s (p.addr I) →
    Ran (model v u.blocks) (noClock x') l m' → atM m'.s (p.addr I) →
    ∃ y', RanReal (real v u.blocks) x' l y' ∧ atM y'.s (p.addr I)

/-- the program's step in today's system: time passes, then the instruction. For `down`: the log
is the same, and without the clock values in it this is not provable. (`mtimecmp` differs, as it
may.) -/
theorem follow_instr {mstep x l y s' b} (k : Tick) (r : Ran mstep x l y) (u : User y.s)
    (u' : User (tick y.s k)) (e : try_step 0 true (tick y.s k) = .ok b s') :
    Ran mstep x (l ++ [some k, none]) { y with s := s' } := by
  rw [show l ++ [some k, none] = (l ++ [some k]) ++ [none] by simp]
  exact Ran.instr (y := { y with s := tick y.s k }) (.time k r u) u' e

/-- what holds of today's system holds of one that it simulates -/
theorem learns_real {I : Image} {real model} (sim : Simulates I real model)
    (safe : LearnsNothing I model) : LearnsNothingReal I real := by
  have two : ∀ u program x x', TwoStartsReal I u program x x' →
      TwoStarts I u program (noClock x) (noClock x') := fun u program x x' t =>
    ⟨sim.start _ _ _ t.boot, sim.start _ _ _ t.boot', t.regs, t.disk⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v good u program x x' l y y' fit t r r'
    obtain ⟨m, rm, s⟩ := sim.down v good u program x l y fit t.boot r
    obtain ⟨m', rm', s'⟩ := sim.down v good u program x' l y' fit t.boot' r'
    rw [s.out, s'.out]
    exact safe.printed v good u program _ _ l m m' fit (two _ _ _ _ t) rm rm'
  · intro v good u program x x' l y y' p p' fit t r r' a a'
    obtain ⟨m, rm, s⟩ := sim.down v good u program x l y fit t.boot r
    obtain ⟨m', rm', s'⟩ := sim.down v good u program x' l y' fit t.boot' r'
    obtain ⟨e, same⟩ := safe.ends v good u program _ _ l m m' p p' fit (two _ _ _ _ t) rm rm'
      ((s.at_ _).1 a) ((s'.at_ _).1 a')
    refine ⟨e, ⟨(s'.at_ _).2 same.there, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [s.round, s'.round]; exact same.rounds
    · rw [s.out, s'.out]; exact same.out
    · rw [s.mem, s'.mem]; exact same.saved
    · rw [s.mem, s'.mem]; exact same.window
    · rw [s.disk, s'.disk]; exact same.disk
  · intro v good u program x x' l y p fit t r a
    obtain ⟨m, rm, s⟩ := sim.down v good u program x l y fit t.boot r
    obtain ⟨m', rm', a'⟩ := safe.both v good u program _ _ l m p fit (two _ _ _ _ t) rm
      ((s.at_ _).1 a)
    exact sim.up v good u program x x' l y m' p fit t r a rm' a'

end Restricted.Kernel
