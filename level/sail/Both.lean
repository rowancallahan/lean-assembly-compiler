-- SPDX-License-Identifier: GPL-2.0-only
import Bridge
import Machine
import Example
/-! # The machine of Example.lean, in ring 0 just before `iretq`, and the same machine in the model: all conditions of `iretq_agrees` hold for them -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
/-- five numbers on the stack at 0x5000 -/
def frame : List (Nat × Nat) := [(0x5000, 0x40001000), (0x5008, 0x23), (0x5010, 0x202), (0x5018, 0x40002000), (0x5020, 0x1B)]
def before : Level.State UInt8 := { Level.machine frame 0 0 with at' := ⟨0, 8, 2, 0x5000, 0x1B⟩ }
/-- it in the model; `s`: all that Level.lean does not name -/
def St.before (s : St) : St :=
  let a := ((({ s.ours with mem := fun q => (Level.memory frame q.toNat).toBitVec }.set .CR3 0x6000#64).set .GDTR_base 0x800#64).set .GDTR_limit 55#16).set .IDTR_base 0x1000#64
  let b := (((a.set .IDTR_limit 4095#16).set .TR_base 0xA04#64).set .TR_limit 103#32).set .GPR (Vector.replicate 16 0x5000#64)
  (b.flags 2#64).set .SegReg (vectorUpdate (Vector.replicate 6 0x1B#16) 1 0x8#16)
variable (s : St)
theorem before_plain : Plain s.before := by
  constructor <;> simp [St.before, St.flags, St.ours] <;> decide
theorem before_ours : Ours s.before before 36 0x6000 0xA000 Level.example'.free :=
  ⟨before_plain s, by intro e h; simp [St.before, St.flags, St.ours] at h, by simp [St.before, St.flags, St.ours], by simp [St.before, St.flags, St.ours], by decide,
    show Level.closed 36 0x6000 0xA000 Level.example'.free (Level.memory frame) 4 (Level.bits 12 40 0x6000 * 4096) ⟨0, true, true, true⟩ = true by decide +kernel⟩
theorem before_shown : Shows s.before 0#64 before := by
  have sg (i : Nat) (h : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5) : SegIs s.before i ⟨0x1B, 0, 3⟩ := by
    rcases h with rfl | rfl | rfl | rfl <;> simp [SegIs, St.before, St.flags, St.ours, vectorUpdate] <;> decide
  have rf : s.before.rf.toNat = 2 := by
    have e (x : St) (y) : (x.set .SegReg y).rf = x.rf := by simp only [St.rf, other, ne_eq, reduceCtorEq, not_false_eq_true]
    simp only [St.before]; rw [e, flags_loaded]; decide
  refine ⟨rfl, ?_, ?_, ?_, (flags_are _ _ (before_plain s).mode).2 rf, ?_, fun q => rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, sg 3 (by decide), sg 0 (by decide), sg 4 (by decide), sg 5 (by decide)⟩
  all_goals simp [before, Level.machine, Level.rights, St.before, St.flags, St.ours, gpr, vectorUpdate]
/-- **so `iretq_agrees` is not empty**: from here Level.lean and the model both go to ring 3, at 0x40001000 -/
theorem both_go : ∃ l', (Level.iretq before = .goes l') ∧ (l'.at' = ⟨0x40001000, 0x23, 0x202, 0x40002000, 0x1B⟩) ∧
    Runs (exec_iret 64) (fun _ u => ∃ ip', (u.regs .next_rip = some ip') ∧ (Shows u ip' l')) (fun _ _ => False) s.before := by
  obtain ⟨l', g, w⟩ := Level.has_goes (show (Level.iretq before).has (fun t => decide (t.at' = ⟨0x40001000, 0x23, 0x202, 0x40002000, 0x1B⟩)) = true by decide +kernel)
  exact ⟨l', g, of_decide_eq_true w, mono (iretq_agrees (before_shown s) (before_ours s) (by decide) (by decide) (by decide +kernel) g) (fun _ _ ⟨i, h1, h2, _⟩ => ⟨i, h1, h2⟩) (fun _ _ h => h)⟩
end Runs
