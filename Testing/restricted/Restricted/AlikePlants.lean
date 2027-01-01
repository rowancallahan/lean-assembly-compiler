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
  · exact ⟨h.machine, h.hart0, h.at_start, h.code, h.input, h.window, h.devices, h.fresh, h.ram⟩
  · exact ⟨h.machine, h.hart0, h.at_start, h.code, h.input, h.window, h.devices, h.fresh, h.ram⟩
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

end Restricted.Kernel
