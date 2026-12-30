-- SPDX-License-Identifier: GPL-2.0-only
import Typed
/-! # The doors out of ring 3
Whenever a process runs, `Right` holds (Onward.lean, `right_of`), and so the segments, the task state and the gates in BOSS are those that `boxgates` wrote. What nano proves of them holds then for this machine: -/
namespace Sys
/-- the memory of BOSS by its real addresses -/
def boss (m : Mem) : Mem := fun a => m (BOS + (a - n8 m (CEL + 56)))
/-- **out of ring 3 leads one gate for `int`, 128, and to one place; no far jump, call or return leads to another ring; and no port is open** -/
theorem doors {m : Mem} {j : Nat} (h : Right m j) :
    (∀ (n : Nat), Gat.call (boss m) (n8 m (CEL + 56) + 0x9000) n = if n = 128 then some (n8 m (CEL + 56) + 0x4000 + 2048) else none) ∧
    (∀ (sel : Nat), Gat.far (boss m) (n8 m (CEL + 56) + 0x8000) 55 sel = if sel / 4 = 8 then some 3 else none) ∧
    (∀ (n : Nat), ¬ Gat.port (boss m) (n8 m (CEL + 56) + 0x8100) 103 n) := by
  obtain ⟨_, _, _, b, l⟩ := h
  have s : (ways (n8 m (CEL + 56))).Small := by unfold Gat.Ways.Small ways; dsimp only; omega
  exact ⟨Gat.one_gate s l, Gat.no_far s l, Gat.no_port s l⟩
end Sys
