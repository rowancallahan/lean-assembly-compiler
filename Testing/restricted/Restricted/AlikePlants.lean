/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `LearnsNothing` refuses two wrong systems: the kernel with one more step that it may take in
Machine mode. The first prints a byte of block 100, which the program may not read. The second
leaves that byte in a saved register at the top of the loop. A kernel whose number of Machine
steps depends on such a byte is NOT refused: timing is not covered. -/
import Restricted.AlikeStatement
import Restricted.KernelWitness
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

def zeros : Disk := fun _ => Vector.replicate 512 0
def other : Disk := fun b => if b = 100 then Vector.replicate 512 1 else Vector.replicate 512 0

def start (d : Disk) : Mc := ⟨bootState (List.replicate winSize 0), d, [], 0⟩

theorem hidden100 : ¬ may kernelSetup.read 100 := by
  rintro ⟨r, m, h⟩
  simp [kernelSetup] at m
  subst m
  revert h
  decide

/-- the premises of `LearnsNothing` can be met, by two starts that differ -/
theorem two_starts : Fits image kernelSetup ∧
    TwoStarts image kernelSetup (List.replicate winSize 0) (start zeros) (start other) ∧
    zeros 100 ≠ other 100 := by
  obtain ⟨fit, h⟩ := boot_witness (List.replicate winSize 0) List.length_replicate
  refine ⟨fit, ⟨?_, ?_, rfl, fun b r => ?_⟩, fun e => ?_⟩
  · exact ⟨h.misa, h.menv, h.machine, h.hart0, h.at_start, h.code, h.input, h.window, h.devices, h.fresh, h.ram⟩
  · exact ⟨h.misa, h.menv, h.machine, h.hart0, h.at_start, h.code, h.input, h.window, h.devices, h.fresh, h.ram⟩
  · have ne : b ≠ 100 := fun e => hidden100 (e ▸ r)
    simp [start, zeros, other, ne]
  · have := congrArg (fun v : Block => v[0]) e
    simp [zeros, other] at this

theorem start_machine (d : Disk) : ¬ User (start d).s := by
  intro u
  have m := (boot_rep (List.replicate winSize 0)).1.mach.priv
  change (bootState _).regs.get? .cur_privilege = some .User at u
  rw [m] at u
  cases u

def printsHidden (v : Driver) (blocks : UInt64) (y z : Mc) : Prop :=
  Step image v blocks y z ∨ z = { y with out := y.out ++ [(y.disk 100)[0]] }

theorem printsHidden_refused : ¬ LearnsNothing image printsHidden := by
  intro h
  obtain ⟨v, good⟩ := driver_meetable
  obtain ⟨fit, two, _⟩ := two_starts
  have run : ∀ d, Ran (printsHidden v kernelSetup.blocks) (start d) [] _ :=
    fun d => .system .here (start_machine d) (.inr rfl)
  have e := h.printed v good _ _ _ _ _ _ _ fit two (run zeros) (run other)
  simp [start, zeros, other] at e

def savesHidden (v : Driver) (blocks : UInt64) (y z : Mc) : Prop :=
  Step image v blocks y z ∨ z = { y with s := { y.s with
    regs := y.s.regs.insert .PC image.run,
    mem := y.s.mem.insert (image.P.toNat + 80) (y.disk 100)[0].toBitVec } }

theorem savesHidden_refused : ¬ LearnsNothing image savesHidden := by
  intro h
  obtain ⟨v, good⟩ := driver_meetable
  obtain ⟨fit, two, _⟩ := two_starts
  have run : ∀ d, Ran (savesHidden v kernelSetup.blocks) (start d) [] _ :=
    fun d => .system .here (start_machine d) (.inr rfl)
  have there : ∀ d : Disk, atM
      { (start d).s with
        regs := (start d).s.regs.insert .PC image.run,
        mem := (start d).s.mem.insert (image.P.toNat + 80) (d 100)[0].toBitVec }
      (Place.run.addr image) := fun d => by
    have m := (boot_rep (List.replicate winSize 0)).1.mach.priv
    constructor
    · simp [pc, Place.addr, Std.ExtDHashMap.get?_insert]
    · simp [Std.ExtDHashMap.get?_insert]
      exact m
  have e := h.ends v good _ _ _ _ _ _ _ .run .run fit two (run zeros) (run other)
    (there zeros) (there other)
  have b := e.2.saved 80 (by omega)
  simp [start, zeros, other, Std.ExtHashMap.getElem?_insert] at b

/- `ends` and `both` are each needed. The two systems below take one step from reset and then
stop. They print nothing, so `printed` holds of them. -/

theorem out_same (sys : Mc → Mc → Prop) (keeps : ∀ y z, sys y z → z.out = y.out) {x y : Mc}
    {l : List (Option Tick)} (r : Ran sys x l y) : y.out = x.out := by
  induction r with
  | here => rfl
  | instr _ _ _ ih => exact ih
  | wait _ _ _ ih => exact ih
  | time _ _ _ ih => exact ih
  | system _ _ st ih => exact (keeps _ _ st).trans ih

def goTo (y : Mc) (a : BitVec 64) : Mc := { y with s := { y.s with regs := y.s.regs.insert .PC a } }

/-- ends the run a round earlier if the hidden byte is not 0 -/
def endsEarlier (_ : Driver) (_ : UInt64) (y z : Mc) : Prop :=
  pc y.s = some image.start ∧ z = goTo y (if (y.disk 100)[0] = 0 then image.run else image.stop)

/-- gets to the loop only if the hidden byte is 0, and else does nothing -/
def onlyOne (_ : Driver) (_ : UInt64) (y z : Mc) : Prop :=
  pc y.s = some image.start ∧ (y.disk 100)[0] = 0 ∧ z = goTo y image.run

theorem at_goTo (d : Disk) (a : BitVec 64) : atM (goTo (start d) a).s a := by
  have m := (boot_rep (List.replicate winSize 0)).1.mach.priv
  constructor
  · simp [goTo, pc, Std.ExtDHashMap.get?_insert]
  · simp [goTo, Std.ExtDHashMap.get?_insert]
    exact m

theorem at_reset (d : Disk) : pc (start d).s = some image.start :=
  (boot_witness (List.replicate winSize 0) List.length_replicate).2.at_start

theorem endsEarlier_prints_nothing (v : Driver) (b : UInt64) (x y : Mc) (l : List (Option Tick))
    (r : Ran (endsEarlier v b) x l y) : y.out = x.out :=
  out_same _ (fun _ _ h => by rw [h.2]; rfl) r

theorem endsEarlier_refused : ¬ LearnsNothing image endsEarlier := by
  intro h
  obtain ⟨v, good⟩ := driver_meetable
  obtain ⟨fit, two, _⟩ := two_starts
  have run : ∀ d, Ran (endsEarlier v kernelSetup.blocks) (start d) [] _ :=
    fun d => .system .here (start_machine d) ⟨at_reset d, rfl⟩
  have a : atM (goTo (start zeros) (if (zeros 100)[0] = 0 then image.run else image.stop)).s
      (Place.run.addr image) := by
    rw [if_pos (by simp [zeros])]; exact at_goTo _ _
  have b : atM (goTo (start other) (if (other 100)[0] = 0 then image.run else image.stop)).s
      (Place.stop.addr image) := by
    rw [if_neg (by simp [other])]; exact at_goTo _ _
  have e := h.ends v good _ _ _ _ _ _ _ .run .stop fit two (run zeros) (run other) a b
  cases e.1

theorem onlyOne_prints_nothing (v : Driver) (b : UInt64) (x y : Mc) (l : List (Option Tick))
    (r : Ran (onlyOne v b) x l y) : y.out = x.out :=
  out_same _ (fun _ _ h => by rw [h.2.2]; rfl) r

theorem onlyOne_refused : ¬ LearnsNothing image onlyOne := by
  intro h
  obtain ⟨v, good⟩ := driver_meetable
  obtain ⟨fit, two, _⟩ := two_starts
  have run : Ran (onlyOne v kernelSetup.blocks) (start zeros) [] (goTo (start zeros) image.run) :=
    .system .here (start_machine zeros) ⟨at_reset zeros, by simp [start, zeros], rfl⟩
  obtain ⟨y, r, at_⟩ := h.both v good _ _ _ _ _ _ .run fit two run (at_goTo _ _)
  have stuck : ∀ l y, Ran (onlyOne v kernelSetup.blocks) (start other) l y → y = start other := by
    intro l y r
    induction r with
    | here => rfl
    | instr _ u _ ih => rw [ih] at u; exact absurd u (start_machine other)
    | wait _ u _ ih => rw [ih] at u; exact absurd u (start_machine other)
    | time _ _ u ih => rw [ih] at u; exact absurd u (start_machine other)
    | system _ _ st ih =>
      rw [ih] at st
      have n := st.2.1
      simp [start, other] at n
  rw [stuck _ _ r] at at_
  have e := Option.some.inj ((at_reset other).symm.trans at_.1)
  exact absurd e (by decide +kernel)

end Restricted.Kernel
