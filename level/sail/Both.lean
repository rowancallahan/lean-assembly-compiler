-- SPDX-License-Identifier: GPL-2.0-only
import Faults
import Machine
import Example
/-! # The machine of Example.lean, in ring 0 just before `iretq`, and the same machine in the model: all conditions of `iretq_agrees` hold for them -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
/-- five numbers on the stack at 0x5000 -/
def frame : List (Nat × Nat) := [(0x5000, 0x40001000), (0x5008, 0x23), (0x5010, 0x202), (0x5018, 0x40002000), (0x5020, 0x1B)]
/-- the same, but the line for code is one for data -/
def wrong : List (Nat × Nat) := (0x5008, 0x1B) :: frame
def before (w : List (Nat × Nat)) : Level.State UInt8 := { Level.machine w 0 0 with at' := ⟨0, 8, 2, 0x5000, 0x1B⟩ }
/-- it in the model; `s`: all that Level.lean does not name -/
def St.before (s : St) (w : List (Nat × Nat)) : St :=
  let a := (((({ s.ours with mem := fun q => (Level.memory w q.toNat).toBitVec }.set .CR4 0x340624#64).set .CR3 0x6000#64).set .GDTR_base 0x800#64).set .GDTR_limit 55#16).set .IDTR_base 0x1000#64
  let b := (((a.set .IDTR_limit 4095#16).set .TR_base 0xA04#64).set .TR_limit 103#32).set .GPR (Vector.replicate 16 0x5000#64) |>.set .LDTR_valid false
  (b.flags 2#64).set .SegReg (vectorUpdate (Vector.replicate 6 0x1B#16) 1 0x8#16)
variable (s : St) (w : List (Nat × Nat))
theorem before_plain : Plain (s.before w) := by
  constructor <;> simp [St.before, St.flags, St.ours] <;> decide
theorem before_ours (c : Level.closed 36 0x6000 0xA000 Level.example'.free (Level.memory w) 4 (Level.bits 12 40 0x6000 * 4096) ⟨0, true, true, true⟩ = true) : Ours (s.before w) (before w) 36 0x6000 0xA000 Level.example'.free :=
  ⟨before_plain s w, by intro e h; simp [St.before, St.flags, St.ours] at h, by simp [St.before, St.flags, St.ours], by simp [St.before, St.flags, St.ours], by decide,
    c⟩
theorem before_shown : Shows (s.before w) 0#64 (before w) := by
  have sg (i : Nat) (h : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5) : SegIs (s.before w) i ⟨0x1B, 0, 3⟩ := by
    rcases h with rfl | rfl | rfl | rfl <;> simp [SegIs, St.before, St.flags, St.ours, vectorUpdate] <;> decide
  have rf : (s.before w).rf.toNat = 2 := by
    have e (x : St) (y) : (x.set .SegReg y).rf = x.rf := by simp only [St.rf, other, ne_eq, reduceCtorEq, not_false_eq_true]
    simp only [St.before]; rw [e, flags_loaded]; decide
  refine ⟨rfl, ?_, ?_, ?_, (flags_are _ _ (before_plain s w).mode).2 rf, ?_, fun q => rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, sg 3 (by decide), sg 0 (by decide), sg 4 (by decide), sg 5 (by decide)⟩
  all_goals simp [before, Level.machine, Level.rights, St.before, St.flags, St.ours, gpr, vectorUpdate]
/-- **so `iretq_agrees` is not empty**: from here Level.lean and the model both go to ring 3, at 0x40001000 -/
theorem both_go : ∃ l', (Level.iretq (before frame) = .goes l') ∧ (l'.at' = ⟨0x40001000, 0x23, 0x202, 0x40002000, 0x1B⟩) ∧
    Runs (exec_iret 64) (fun _ u => ∃ ip', (u.regs .next_rip = some ip') ∧ (Shows u ip' l')) (fun _ _ => False) (s.before frame) := by
  obtain ⟨l', g, w⟩ := Level.has_goes (show (Level.iretq (before frame)).has (fun t => decide (t.at' = ⟨0x40001000, 0x23, 0x202, 0x40002000, 0x1B⟩)) = true by decide +kernel)
  exact ⟨l', g, of_decide_eq_true w, mono (iretq_agrees (before_shown s _) (before_ours s _ (by decide +kernel)) (by decide) (by decide) (by decide +kernel) g) (fun _ _ ⟨i, h1, h2, _⟩ => ⟨i, h1, h2⟩) (fun _ _ h => h)⟩
/-- and neither is `iretq_faults`: with the line for data as code segment both give the fault 13 with the code 0x18 -/
theorem both_fault : (Level.iretq (before wrong) = .fault 13 0x18) ∧ Runs (exec_iret 64) (fun _ _ => False) (fun e _ => e = .Fault (13, 0x18#32)) (s.before wrong) := by
  have g : Level.iretq (before wrong) = .fault 13 0x18 := by
    have : (match Level.iretq (before wrong) with | .fault n c => decide (n = 13 ∧ c = 0x18) | _ => false) = true := by decide +kernel
    split at this
    · rename_i n c e; rw [e]; obtain ⟨rfl, rfl⟩ := of_decide_eq_true this; rfl
    · cases this
  exact ⟨g, mono (iretq_faults (before_shown s _) (before_ours s _ (by decide +kernel)) (by simp [St.before, St.flags, St.ours]) (by decide) (by decide) g) (fun _ _ h => h) (fun _ _ h => h.1)⟩
end Runs
