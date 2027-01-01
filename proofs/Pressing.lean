-- SPDX-License-Identifier: GPL-2.0-only
import Loading
import Reached
/-! # `Entered` can be met
The line `r:2 w:2 S a x` of Reached.lean: a state that `sys` really comes to from its start. -/
set_option autoImplicit false
namespace Sys
theorem entered_met {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q) (full : ∀ (q : Nat), (d 0 q).length = 512) : Entered ⟨M0, d, x0⟩ ⟨M25, d, x25⟩ ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩ [83] [[97], [120]] where
  start := start0
  rounds := reached same
  waits := at_phase
  key := at_key
  some := by rw [show n8 _ (CEL + 96) = 13 from at_long]; decide
  most := by rw [show n8 _ (CEL + 96) = 13 from at_long]; decide
  whole := by rw [at_line]; decide +kernel
  last := by rw [show n8 _ (CEL + 80) = 2999 from at_last]; decide
  full := fun e => by rw [show n8 _ (CEL + 72) = 0 from at_disk]; exact full e
  means := at_means same
/-- `shared` allows more than the typed rights: block 8 here, the first one of partition 1, where the search for the file begins -/
theorem file_needed {d : Nat → Nat → List UInt8} (same : ∀ (q : Nat), q ≤ 1 → d 0 q = D0 0 q) : (Sandbox.may (shared ⟨M25, d, x25⟩ ⟨[⟨2568, 8⟩], [⟨2568, 8⟩], false, false, false⟩).read 8) ∧ ¬ (Sandbox.may [⟨2568, 8⟩] 8) := by
  refine ⟨file_may.2 (.inr (.inl ?_)), by decide⟩
  have b : begin1 (d 0 0) = 8 := by rw [same 0 (by decide)]; decide +kernel
  unfold In1; rw [at_blocks same, show n8 (State.mem ⟨M25, d, x25⟩) (CEL + 72) = 0 from at_disk]; show begin1 (d 0 0) ≤ 8 ∧ 8 < begin1 (d 0 0) + 2560; rw [b]; decide
end Sys
