/- By hand: the block of mutually recursive functions around `currentlyEnabled`. -/
import Restricted.Gen
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

set_option maxHeartbeats 4000000

mutual
theorem keeps.LeanRV64D.Functions.currentlyEnabled [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (e : extension) :
    K s0 (_root_.LeanRV64D.Functions.currentlyEnabled e) := by
  cases e <;> unfold _root_.LeanRV64D.Functions.currentlyEnabled <;> keeps
termination_by (_root_.LeanRV64D.Functions.currentlyEnabled_measure e).toNat
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.check_stateen_bit [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (p : Privilege) (b : stateen_bit) (n : Nat) :
    K s0 (_root_.LeanRV64D.Functions.check_stateen_bit p b n) := by
  unfold _root_.LeanRV64D.Functions.check_stateen_bit; keeps
termination_by 7
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.get_hstateen [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (i : Nat) :
    K s0 (_root_.LeanRV64D.Functions.get_hstateen i) := by
  unfold _root_.LeanRV64D.Functions.get_hstateen; keeps
termination_by 6
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.get_sstateen [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (i : Nat) :
    K s0 (_root_.LeanRV64D.Functions.get_sstateen i) := by
  unfold _root_.LeanRV64D.Functions.get_sstateen; keeps
termination_by 3
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.get_xLPE [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (p : Privilege) :
    K s0 (_root_.LeanRV64D.Functions.get_xLPE p) := by
  unfold _root_.LeanRV64D.Functions.get_xLPE; keeps
termination_by 2
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.is_hstateen_accessible [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.is_hstateen_accessible u) := by
  unfold _root_.LeanRV64D.Functions.is_hstateen_accessible; keeps
termination_by 5
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.is_sstateen_accessible [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.is_sstateen_accessible u) := by
  unfold _root_.LeanRV64D.Functions.is_sstateen_accessible; keeps
termination_by 2
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.is_zfinx_enabled_by_stateen [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.is_zfinx_enabled_by_stateen u) := by
  unfold _root_.LeanRV64D.Functions.is_zfinx_enabled_by_stateen; keeps
termination_by 8
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
theorem keeps.LeanRV64D.Functions.virtual_memory_supported [Scope] [HooksOk] {s0 : St} (h0 : Start s0) (u : Unit) :
    K s0 (_root_.LeanRV64D.Functions.virtual_memory_supported u) := by
  unfold _root_.LeanRV64D.Functions.virtual_memory_supported; keeps
termination_by 3
decreasing_by all_goals (first | decide | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure]; done)
                               | (simp [_root_.LeanRV64D.Functions.currentlyEnabled_measure] <;> decide))
end

end Restricted
