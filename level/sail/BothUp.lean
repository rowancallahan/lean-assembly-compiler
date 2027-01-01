-- SPDX-License-Identifier: GPL-2.0-only
import Refuse
import Both
/-! # The machine of Example.lean, in ring 3, and the same machine in the model: all conditions of the theorems about a trap hold for them -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
/-- it in the model, at `int n`, the 2 bytes at 0x40001000; `s`: all that Level.lean does not name -/
def St.inside (s : St) : St :=
  let a := ((((s.before []).flags 0x202#64).set .SegReg (vectorUpdate (Vector.replicate 6 0x1B#16) 1 0x23#16)).set .cur_cpl (3 : Nat)).set .GPR (Vector.replicate 16 0x40002000#64)
  let b := ((a.set .exception_depth (0 : Nat)).set .next_event_type none).set .next_event_injected false
  (b.set .RIP 0x40001000#64).set .sw_return_rip (some 0x40001002#64)
def within : Level.State UInt8 := Level.machine [] 0x40002000 0
variable (s : St)
theorem inside_plain : Plain s.inside := by
  constructor <;> simp [St.inside, St.before, St.flags, St.ours] <;> decide
theorem inside_ours : Ours s.inside within 36 0x6000 0xA000 Level.example'.free :=
  ⟨inside_plain s, by intro e h; simp [St.inside, St.before, St.flags, St.ours] at h, by simp [St.inside, St.before, St.flags, St.ours], by simp [St.inside, St.before, St.flags, St.ours], by decide, (Level.good_there _ _).closed⟩
theorem inside_calm : Calm s.inside := ⟨by simp [St.inside], by simp [St.inside]⟩
theorem inside_shown : Shows s.inside 0x40001000#64 within := by
  have sg (i : Nat) (h : i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5) : SegIs s.inside i ⟨0x1B, 0, 3⟩ := by
    rcases h with rfl | rfl | rfl | rfl <;> simp [SegIs, St.inside, St.before, St.flags, St.ours, vectorUpdate] <;> decide
  have rf : s.inside.rf.toNat = 0x202 := by
    have e (x : St) (r : Register) (y) (h : r = .SegReg ∨ r = .cur_cpl ∨ r = .GPR ∨ r = .exception_depth ∨ r = .next_event_type ∨ r = .next_event_injected ∨ r = .RIP ∨ r = .sw_return_rip) : (x.set r y).rf = x.rf := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [St.rf, other, ne_eq, reduceCtorEq, not_false_eq_true]
    simp only [St.inside]; rw [e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), flags_loaded]; decide
  refine ⟨by decide, ?_, ?_, ?_, (flags_are _ _ (inside_plain s).mode).2 rf, ?_, fun q => rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, sg 3 (by decide), sg 0 (by decide), sg 4 (by decide), sg 5 (by decide)⟩
  all_goals simp [within, Level.machine, Level.rights, St.inside, St.before, St.flags, St.ours, gpr, vectorUpdate]
theorem within_away (n : Nat) (hn : n < 256) : Away within n 0x6000 0xA000 := good_away (Level.good_there 0x40002000 0) rfl hn
/-- **`int 128` comes up**: in Level.lean and in the model at 0x4800, ring 0, with 40 bytes on the stack -/
theorem both_up : ∃ l', (Level.trap within .asked 128 0x40001002 none = .goes l') ∧ (l'.at' = ⟨0x4800, 8, 2, 0xAFD8, 0⟩) ∧
    Runs (deliver_exception 128 0#32 .EV_SoftwareInt) (fun _ u => Shows u (u.regs .RIP) l') (fun _ _ => False) s.inside := by
  obtain ⟨l', g, w⟩ := Level.has_goes (show (Level.trap within .asked 128 0x40001002 none).has (fun t => decide (t.at' = ⟨0x4800, 8, 2, 0xAFD8, 0⟩)) = true by decide +kernel)
  have bk : s.inside.back.toNat = 0x40001002 := by simp [St.back, St.inside]
  exact ⟨l', g, of_decide_eq_true w, mono (trap_delivered (inside_shown s) (inside_ours s) (inside_calm s) 128 (by decide) 0#32 .EV_SoftwareInt (by decide) (by decide) (by decide) (within_away 128 (by decide)) (by rw [bk]; exact g)) (fun _ _ h => h.1) (fun _ _ h => h)⟩
/-- **`int 13` is refused and comes up as the fault 13**: at 0x40D0, with the code 8 * 13 + 2 and the address of the instruction itself -/
theorem both_refused : (Level.trap within .asked 13 0x40001002 none = .fault 13 106) ∧ ∃ l', (Level.trap (withRF within) .other 13 0x40001000 (some 106) = .goes l') ∧ (l'.at' = ⟨0x40D0, 8, 2, 0xAFD0, 0⟩) ∧
    Runs (deliver_exception 13 0#32 .EV_SoftwareInt) (fun _ u => Shows u (u.regs .RIP) l') (fun _ _ => False) s.inside := by
  obtain ⟨l', g2, w⟩ := Level.has_goes (show (Level.trap (withRF within) .other 13 0x40001000 (some 106)).has (fun t => decide (t.at' = ⟨0x40D0, 8, 2, 0xAFD0, 0⟩)) = true by decide +kernel)
  have g : Level.trap within .asked 13 0x40001002 none = .fault 13 106 := by
    have : (match Level.trap within .asked 13 0x40001002 none with | .fault n c => decide (n = 13 ∧ c = 106) | _ => false) = true := by decide +kernel
    split at this
    · rename_i n c e; rw [e]; obtain ⟨rfl, rfl⟩ := of_decide_eq_true this; rfl
    · cases this
  have ip : (s.inside.regs .RIP).toNat = 0x40001000 := by simp [St.inside]
  exact ⟨g, l', g2, of_decide_eq_true w, mono (refused_delivered (inside_shown s) (inside_ours s) (inside_calm s) (by simp [St.inside, St.before, St.flags, St.ours]) 13 (by decide) 0#32 .EV_SoftwareInt rfl (by simp) (by decide) (by decide) (by decide) (by decide) (within_away 13 (by decide)) g (by rw [ip]; exact g2)) (fun _ _ h => h.1) (fun _ _ h => h)⟩
end Runs
