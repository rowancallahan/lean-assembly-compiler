/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- THE PROGRAM LEARNS NOTHING, on the machine with a moving clock (`ClockReal.StepReal`).

What the program can learn from the clock is NOT covered: the two runs see the same clock values.
The log gets them before each of the program's steps, and with them the alarm (`mtimecmp`), which
our code sets from the clock: only runs with the same alarms are compared. Clock values of our own
steps are not logged.

CONDITIONAL on `Second` below. `Logged` is proved (Link/LearnsProved.lean, from Clock/Induct.lean).
`ClockReal.Simulates` alone would not be enough: it does not keep the log. -/
import Clock.Real
import Restricted.AlikeStatement
import Restricted.AlikeLog
open LeanRV64D LeanRV64D.Functions Sail

namespace ClockReal
open Box Restricted Restricted.Kernel

/-- an execution of `StepReal` and its log. A step of the program: the clock takes the values `k`,
which are logged, then it runs an instruction (`none`) or idles. The fourth value of a `Tick` is
`mtimecmp` as it is: the step does not move it. -/
inductive RanReal (I : Image) (v : Driver) (blocks : UInt64) (x : Mc) : List (Option Tick) → Mc → Prop
  | here : RanReal I v blocks x [] x
  | instr {l y s' b} (k : Tick) : RanReal I v blocks x l y → User y.s →
      (∀ c, y.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) →
      try_step 0 true (ticked y.s k.1 k.2.1 k.2.2.1) = .ok b s' →
      RanReal I v blocks x (l ++ [some k, none]) { y with s := s' }
  | wait {l y w} (k : Tick) : RanReal I v blocks x l y → User y.s →
      (∀ c, y.s.regs.get? .mtimecmp = some c → k.2.2.2 = c) →
      StepTo (ticked y.s k.1 k.2.1 k.2.2.1) (idle (ticked y.s k.1 k.2.1 k.2.2.1) w) →
      RanReal I v blocks x (l ++ [some k]) { y with s := idle (ticked y.s k.1 k.2.1 k.2.2.1) w }
  | system {l y z} : RanReal I v blocks x l y → ¬ User y.s → StepReal I v blocks y z →
      RanReal I v blocks x l z

theorem not_at_of_user {s : St} (u : User s) (a : BitVec 64) : ¬ atM s a := fun h => by
  have e := h.2
  rw [show s.regs.get? .cur_privilege = some .User from u] at e
  cases e

theorem user_step {I v blocks} {y : Mc} {s' : St} {a b c} (u : User y.s)
    (h : StepTo (ticked y.s a b c) s') : StepReal I v blocks y { y with s := s' } :=
  .cpu y a b c s' h (fun d _ => not_at_of_user u d) y.round
    (fun e => absurd e (not_at_of_user u _)) (fun _ => rfl)

/-- the log loses no execution of `StepReal`, and adds none -/
theorem runs_iff_ran (I : Image) (v : Driver) (blocks : UInt64) (x y : Mc) :
    Runs (StepReal I v blocks) x y ↔ ∃ l, RanReal I v blocks x l y := by
  constructor
  · intro r
    induction r with
    | here => exact ⟨[], .here⟩
    | more y z _ st ih =>
      obtain ⟨l, run⟩ := ih
      by_cases u : User y.s
      case neg => exact ⟨l, .system run u st⟩
      cases st with
      | cpu a b c s' h _ round _ keeps =>
        rw [keeps (not_at_of_user u _)]
        obtain ⟨n, w, f, e⟩ := h
        obtain ⟨m, hm⟩ : ∃ m, ∀ c, y.s.regs.get? .mtimecmp = some c → m = c := by
          cases h : y.s.regs.get? .mtimecmp with
          | none => exact ⟨0#64, fun _ e => nomatch e⟩
          | some m => exact ⟨m, fun _ e => Option.some.inj e⟩
        rcases step_cases e with d | ⟨i, rfl, _⟩
        · exact ⟨_, .instr (a, b, c, m) run u hm d⟩
        · exact ⟨_, .wait (a, b, c, m) run u hm ⟨n, w, f, e⟩⟩
      | init _ at_ => exact absurd at_ (not_at_of_user u _)
      | io _ at_ => exact absurd at_ (not_at_of_user u _)
      | put _ at_ => exact absurd at_ (not_at_of_user u _)
  · rintro ⟨l, run⟩
    induction run with
    | here => exact .here
    | instr _ _ u _ h ih => exact .more _ _ ih (user_step u ⟨_, _, _, h⟩)
    | wait _ _ u _ h ih => exact .more _ _ ih (user_step u h)
    | system _ _ st ih => exact .more _ _ ih st

/-- today's time step makes the same state as the clock move of `StepReal` -/
theorem tick_is_ticked {s : St} (k : Tick) (h : s.regs.get? .mtimecmp = some k.2.2.2) :
    tick s k = ticked s k.1 k.2.1 k.2.2.1 := by
  unfold tick clocked ticked
  congr 1
  refine Std.ExtDHashMap.ext_get? (fun q => ?_)
  rw [Std.ExtDHashMap.get?_insert]
  split
  · rename_i e
    have e := eq_of_beq e
    subst e
    simpa [Std.ExtDHashMap.get?_insert] using h.symm
  · rfl

/-- WITHOUT system steps the simulation is proved, log included: an execution in which the program
never stops is one of today's machine with the same log and the same end. (Without the clock values
in the log this is false: planted_clock.sh.) -/
theorem program_down {I v blocks} {x y : Mc} {l : List (Option Tick)}
    (never : ∀ l z, RanReal I v blocks x l z → User z.s)
    (has : ∀ l z, RanReal I v blocks x l z → ∃ c, z.s.regs.get? .mtimecmp = some c)
    (r : RanReal I v blocks x l y) : Ran (Step I v blocks) x l y := by
  induction r with
  | here => exact .here
  | @instr l y s' b k before u alarm e ih =>
    obtain ⟨c, hc⟩ := has _ _ before
    have eq := tick_is_ticked k (alarm c hc ▸ hc)
    have u' : User (tick y.s k) :=
      (tick_get _ k _ (by decide) (by decide) (by decide) (by decide)).trans u
    rw [show l ++ [some k, none] = (l ++ [some k]) ++ [none] by simp]
    exact Ran.instr (y := { y with s := tick y.s k }) (.time k ih u) u' (by rw [eq]; exact e)
  | @wait l y w k before u alarm e ih =>
    obtain ⟨c, hc⟩ := has _ _ before
    have eq := tick_is_ticked k (alarm c hc ▸ hc)
    have u' : User (tick y.s k) :=
      (tick_get _ k _ (by decide) (by decide) (by decide) (by decide)).trans u
    rw [← eq] at e ⊢
    exact Ran.wait (y := { y with s := tick y.s k }) (.time k ih u) u' e
  | system before nu _ _ => exact absurd (never _ _ before) nu

/-- `x` with the three clock registers at 0 -/
def noClock (x : Mc) : Mc := { x with s := ticked x.s 0#64 0#64 0#64 }

/-- `TwoStarts`, but `mtime`, `mcycle`, `mip` may differ. (`minstret` may NOT: still assumed.) -/
structure TwoStartsReal (I : Image) (u : Setup) (program : List UInt8) (x x' : Mc) : Prop where
  boot : Boot I u program x
  boot' : Boot I u program x'
  regs : (noClock x).s.regs = (noClock x').s.regs
  disk : ∀ b, may u.read b → x.disk b = x'.disk b
  /-- the cycle counter is there. `Boot` does not say so; on a real processor it is -/
  mcycle : x.s.regs.contains .mcycle = true
  mcycle' : x'.s.regs.contains .mcycle = true

/-- `LearnsNothing` with `RanReal` and `TwoStartsReal` -/
structure LearnsNothingReal (I : Image) : Prop where
  printed : ∀ (v : Driver), v.Good → ∀ u program x x' l y y', Fits I u →
    TwoStartsReal I u program x x' →
    RanReal I v u.blocks x l y → RanReal I v u.blocks x' l y' →
    y.out <+: y'.out ∨ y'.out <+: y.out
  ends : ∀ (v : Driver), v.Good → ∀ u program x x' l y y' (p p' : Place), Fits I u →
    TwoStartsReal I u program x x' →
    RanReal I v u.blocks x l y → RanReal I v u.blocks x' l y' →
    atM y.s (p.addr I) → atM y'.s (p'.addr I) → p = p' ∧ SameEnd I u p y y'
  both : ∀ (v : Driver), v.Good → ∀ u program x x' l y (p : Place), Fits I u →
    TwoStartsReal I u program x x' → RanReal I v u.blocks x l y → atM y.s (p.addr I) →
    ∃ y', RanReal I v u.blocks x' l y' ∧ atM y'.s (p.addr I)

/-- the simulation, keeping the log. Proved: `logged` (Link/LearnsProved.lean) -/
structure Logged (I : Image) : Prop where
  start : ∀ u program x, Boot I u program x → Boot I u program (noClock x)
  down : ∀ (v : Driver), v.Good → ∀ u program x l y, Fits I u → Boot I u program x →
    x.s.regs.contains .mcycle = true → RanReal I v u.blocks x l y → ∃ m, Ran (Step I v u.blocks) (noClock x) l m ∧ Rel I y m
  /- also from `x` itself, for `ClockReal.Simulates` -/
  here : ∀ (v : Driver), v.Good → ∀ u program x l y, Fits I u → Boot I u program x →
    RanReal I v u.blocks x l y → ∃ m, Ran (Step I v u.blocks) x l m ∧ Rel I y m

/-- NOT PROVED: the second execution exists on the real machine. `m'`, of today's machine, is given
as help. `step_back` (Clock/Back.lean) makes `StepReal` steps of `Step` steps, but that is not
enough:
 1. it wants the clock registers present at every reachable state (`Clocks`);
 2. it carries no log;
 3. `m'`'s run may let time pass twice before an instruction, where the log of `x` says that the
    program idled after the first. `StepReal` cannot let time pass without a step. So it must be
    shown that `x'` idles exactly where `x` did (lockstep, as `sched_same` does for `Step`);
 4. the log holds `x`'s alarms. The second run must produce the same ones, so it must choose the
    `mtime` that box.S reads on the way down. A still clock (`step_back`) does not do that: it
    needs a walk of box.S under `StepReal` with a chosen `mtime`. -/
def Second (I : Image) : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x x' l y m' (p : Place), Fits I u →
    TwoStartsReal I u program x x' → RanReal I v u.blocks x l y → atM y.s (p.addr I) →
    Ran (Step I v u.blocks) (noClock x') l m' → atM m'.s (p.addr I) →
    ∃ y', RanReal I v u.blocks x' l y' ∧ atM y'.s (p.addr I)

theorem simulates_of_logged [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {I : Image}
    (sim : Logged I) : Simulates I (StepReal I) := by
  intro v good u program x0 x fit boot r
  obtain ⟨l, run⟩ := (runs_iff_ran _ _ _ _ _).1 r
  obtain ⟨m, ran, rel⟩ := sim.here v good u program x0 l x fit boot run
  exact ⟨m, (reach_iff_ran _ _ _ _ _).2 ⟨l, ran⟩, rel⟩

/-- the same place: `pc` and privilege are not among the registers that may differ -/
theorem rel_at {I : Image} {y m : Mc} (r : Rel I y m) (a : BitVec 64) : atM y.s a ↔ atM m.s a := by
  unfold atM Restricted.Kernel.pc
  rw [r.regs .PC (by decide) (by decide), r.regs .cur_privilege (by decide) (by decide)]

theorem learns_real {I : Image} (sim : Logged I) (second : Second I)
    (safe : LearnsNothing I (Step I)) : LearnsNothingReal I := by
  have two : ∀ u program x x', TwoStartsReal I u program x x' →
      TwoStarts I u program (noClock x) (noClock x') := fun u program x x' t =>
    ⟨sim.start _ _ _ t.boot, sim.start _ _ _ t.boot', t.regs, t.disk⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v good u program x x' l y y' fit t r r'
    obtain ⟨m, rm, s⟩ := sim.down v good u program x l y fit t.boot t.mcycle r
    obtain ⟨m', rm', s'⟩ := sim.down v good u program x' l y' fit t.boot' t.mcycle' r'
    rw [s.out, s'.out]
    exact safe.printed v good u program _ _ l m m' fit (two _ _ _ _ t) rm rm'
  · intro v good u program x x' l y y' p p' fit t r r' a a'
    obtain ⟨m, rm, s⟩ := sim.down v good u program x l y fit t.boot t.mcycle r
    obtain ⟨m', rm', s'⟩ := sim.down v good u program x' l y' fit t.boot' t.mcycle' r'
    obtain ⟨e, same⟩ := safe.ends v good u program _ _ l m m' p p' fit (two _ _ _ _ t) rm rm'
      ((rel_at s _).1 a) ((rel_at s' _).1 a')
    refine ⟨e, ⟨(rel_at s' _).2 same.there, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [s.round, s'.round]; exact same.rounds
    · rw [s.out, s'.out]; exact same.out
    · rw [s.mem, s'.mem]; exact same.saved
    · rw [s.mem, s'.mem]; exact same.window
    · rw [s.disk, s'.disk]; exact same.disk
  · intro v good u program x x' l y p fit t r a
    obtain ⟨m, rm, s⟩ := sim.down v good u program x l y fit t.boot t.mcycle r
    obtain ⟨m', rm', a'⟩ := safe.both v good u program _ _ l m p fit (two _ _ _ _ t) rm
      ((rel_at s _).1 a)
    exact second v good u program x x' l y m' p fit t r a rm' a'

end ClockReal
