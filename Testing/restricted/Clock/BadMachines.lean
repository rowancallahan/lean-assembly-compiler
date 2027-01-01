/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- PLANTED: two wrong moving clocks that the PROMISES refuse.

`ClockReal.BadIsRefused` (Clock/Real.lean: a clock that writes t1 does not satisfy `Simulates`) is
NOT proved: to refute it one needs, for one program, an invariant of every state today's machine
reaches, to show that none of them has the t1 that the bad clock wrote. -/
import Clock.Pair
import Clock.Witness
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace ClockReal
open Box Restricted Restricted.Kernel ClockSteps
open Proven (xval xset)

/-- the promise `changes_nothing`, for any step relation -/
def ChangesNothing (R : Driver → UInt64 → Mc → Mc → Prop) : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x y, Fits image u → Boot image u program x →
    Runs (R v u.blocks) x y → ∀ b, ¬ may u.write b → y.disk b = x.disk b

/-- the promise `not_stuck` (`NotStuckReal`), for any step relation -/
def NotStuck (R : Driver → UInt64 → Mc → Mc → Prop) : Prop :=
  ∀ (v : Driver), v.Good → ∀ u program x0 x, Fits image u → Boot image u program x0 →
    Runs (R v u.blocks) x0 x → x.s.regs.get? .cur_privilege = some .Machine →
    ∃ z, R v u.blocks x z

theorem changes_nothing_holds [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ChangesNothing (StepReal image) := changes_nothing_real

theorem not_stuck_holds [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    NotStuck (StepReal image) := not_stuck_real

/-! ## the program does get to run -/

/-- from every boot state the moving-clock machine reaches a state of the program -/
theorem real_reaches_user [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] {v : Driver}
    (good : v.Good) {u : Setup} {program : List UInt8} {x0 : Mc} (fit : Fits image u)
    (boot : Boot image u program x0) :
    ∃ x, Runs (StepReal image v u.blocks) x0 x ∧ User x.s := by
  have path : Until image v u.blocks (Good image v u.blocks u x0.disk) (InUser u x0.disk) x0 :=
    (start_run boot).then_ fun c h =>
      to_down (top_of_start boot fit h.1.1 h.1.2 h.2.1) fun s' d =>
        (into_box (top_of_start boot fit h.1.1 h.1.2 h.2.1) fit d { c with round := c.round + 1 }
          (top_of_start boot fit h.1.1 h.1.2 h.2.1).disk).then_ fun c h => .here _ h.1
  have walk : ∀ y, Until image v u.blocks (Good image v u.blocks u x0.disk) (InUser u x0.disk) y →
      ∀ x, Runs (StepReal image v u.blocks) x0 x → Reach image v u.blocks x0 y → Inv x y →
        ∃ x, Runs (StepReal image v u.blocks) x0 x ∧ User x.s := by
    intro y path
    induction path with
    | here y p =>
      intro x run _ i
      obtain ⟨_, _, _, ran, _⟩ := p.way
      exact ⟨x, run, (i.alike.get _ priv_loose.1 priv_loose.2).trans ran.user⟩
    | step y _ here _ ih =>
      intro x run reach i
      obtain ⟨z, st⟩ := Link.not_stuck v good u program x0 y fit boot reach here.priv
      obtain ⟨x', real, i', -⟩ :=
        pair_machine good fit boot reach i here.priv st 0#64 0#64 0#64
      exact ih z st x' (.more _ _ run real) (.more _ _ reach st) i'
  exact walk x0 path x0 .here .here (inv_boot boot)

/-! ## planted 1: a clock that also writes the disk while the program runs -/

inductive StepDisk (v : Driver) (blocks : UInt64) : Mc → Mc → Prop where
  | good (x y : Mc) : StepReal image v blocks x y → StepDisk v blocks x y
  | write (x : Mc) (user : User x.s) (d : Disk) : StepDisk v blocks x { x with disk := d }

theorem disk_refused [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ¬ ChangesNothing StepDisk := by
  intro bad
  obtain ⟨v, good⟩ := driver_meetable
  have len : (List.replicate winSize (0 : UInt8)).length = winSize := List.length_replicate
  obtain ⟨fit, boot⟩ := boot_witness _ len
  obtain ⟨x, run, user⟩ := real_reaches_user good fit boot
  have no : ¬ may kernelSetup.write 0 := by
    rintro ⟨r, hr, lo, -⟩
    simp only [kernelSetup, List.mem_singleton] at hr
    subst hr
    exact absurd lo (by decide)
  have lift : ∀ y, Runs (StepReal image v kernelSetup.blocks) ⟨bootState (List.replicate winSize 0),
      fun _ => Vector.replicate 512 0, [], 0⟩ y →
      Runs (StepDisk v kernelSetup.blocks) ⟨bootState (List.replicate winSize 0),
        fun _ => Vector.replicate 512 0, [], 0⟩ y := fun y r => by
    induction r with
    | here => exact .here
    | more y z _ st ih => exact .more _ _ ih (.good _ _ st)
  have wrote := bad v good kernelSetup _ _ _ fit boot
    (.more _ _ (lift x run) (.write x user fun _ => Vector.replicate 512 1)) 0 no
  have at0 := congrArg (fun b : Block => b[0]) wrote
  simp only [Vector.getElem_replicate] at at0
  exact absurd at0 (by decide)

/-! ## planted 2: a clock that stops for good after the first step -/

/-- `StepReal`, but only from the state `w` -/
def StepStop (w : Mc) (v : Driver) (blocks : UInt64) (x z : Mc) : Prop :=
  StepReal image v blocks x z ∧ x = w

theorem stop_refused [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] :
    ∃ w, ¬ NotStuck (StepStop w) := by
  obtain ⟨v, good⟩ := driver_meetable
  obtain ⟨u, program, w, fit, boot⟩ := boot_meetable
  refine ⟨w, fun bad => ?_⟩
  obtain ⟨a, r, cfg, _, _⟩ := boot.machine
  have own0 : Own w.s := ⟨⟨a.m, r.1.mach⟩, ⟨a.cfg, r.1.cfg, cfg⟩, ⟨a.pa, r.1.pa⟩, r.1.nextPC⟩
  have pc0 : w.s.regs.get? .PC = some (ip 0) := boot.at_start
  have at0 := atk own0 boot.code 0 pc0 0x00000297#32 (by decide +kernel) _ dec_00000297 rfl
    (by decide)
  have keep : ∀ (q : Register), Register.mtime ≠ q → Register.mcycle ≠ q → Register.mip ≠ q →
      (ticked w.s 0#64 0#64 0#64).regs.get? q = w.s.regs.get? q := fun q h1 h2 h3 => by
    unfold ticked
    simp only
    rw [get_put _ _ _ _ h3, get_put _ _ _ _ h2, get_put _ _ _ _ h1]
  have pc1 : (ticked w.s 0#64 0#64 0#64).regs.get? .PC = some (ip 0) :=
    (keep _ (by decide) (by decide) (by decide)).trans pc0
  have code : Code (ticked w.s 0#64 0#64 0#64) (ip 0) 0x00000297#32 :=
    ⟨at0.code.align, at0.code.low, at0.code.top, at0.code.b0, at0.code.b1, at0.code.b2, at0.code.b3,
      fun y q1 q2 => at0.code.pmp y (q1.trans (keep _ (by decide) (by decide) (by decide)))
        (q2.trans (keep _ (by decide) (by decide) (by decide))), at0.code.long⟩
  have mach := mach_clocked r.1.mach 0#64 0#64 0#64
  have mach' : Mach (ticked w.s 0#64 0#64 0#64) a.m := mach
  have ex := exec_auipc (Restricted.Kernel.mach_next mach' (ip 0)) 0#20 5#5 (ip 0)
    (by rw [next_pc]; exact pc1)
  have same : ∀ q : Register, q ∉ Proven.xregs →
      (xset (next (ticked w.s 0#64 0#64 0#64) (ip 0)).regs (5#5).toFin
        (ip 0 + sign_extend (m := 64) (0#20 ++ 0#12))).get? q
      = (next (ticked w.s 0#64 0#64 0#64) (ip 0)).regs.get? q := fun q h => get_xset _ _ _ _ h
  obtain ⟨c, hc⟩ := mach'.minstret
  have st := step_way (t := { next (ticked w.s 0#64 0#64 0#64) (ip 0) with
      regs := xset (next (ticked w.s 0#64 0#64 0#64) (ip 0)).regs (5#5).toFin
        (ip 0 + sign_extend (m := 64) (0#20 ++ 0#12)) })
    (n := BitVec.addInt (ip 0) 4) (r := c) mach' code pc1 (fun y h => dec_00000297 y a.m h) at0.plain ex
    ((same _ (by decide)).trans (Restricted.Kernel.mach_next mach' (ip 0)).hart)
    ((same _ (by decide)).trans (Restricted.Kernel.next_npc _ (ip 0)))
    ((same _ (by decide)).trans (by unfold next; simp [Std.ExtDHashMap.get?_insert, hc]))
    ((same _ (by decide)).trans (by unfold next; simp [Std.ExtDHashMap.get?_insert]))
  have not_driver : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM w.s d := by
    intro d hd h
    have e : d = ip 0 := Option.some.inj (h.1.symm.trans pc0)
    rw [e] at hd
    exact absurd hd (by decide +kernel)
  have run0 : ¬ pc w.s = some image.run := fun h => by
    have e : image.run = ip 0 := Option.some.inj (h.symm.trans pc0)
    exact absurd e (by decide +kernel)
  have one : ∀ s', StepTo (ticked w.s 0#64 0#64 0#64) s' →
      StepReal image v u.blocks w { w with s := s' } := fun s' h =>
    .cpu w _ _ _ s' h not_driver w.round (fun h => absurd h.1 run0) (fun _ => rfl)
  have real := one _ ⟨0, false, _, st⟩
  refine absurd (bad v good u program w _ fit boot
    (.more _ _ .here ⟨real, rfl⟩) ?_) (fun stuck => ?_)
  · show (((xset _ _ _).insert .PC _).insert .minstret _).get? .cur_privilege = some .Machine
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide), same _ (by decide)]
    exact (Restricted.Kernel.mach_next mach' (ip 0)).priv
  · obtain ⟨z, -, e⟩ := stuck
    have p := congrArg (fun m : Mc => m.s.regs.get? .PC) e
    simp only at p
    rw [pc0, get_put _ _ _ _ (by decide)] at p
    simp only [Std.ExtDHashMap.get?_insert_self] at p
    exact absurd (Option.some.inj p) (by decide +kernel)

#print axioms real_reaches_user
#print axioms disk_refused
#print axioms stop_refused

end ClockReal
