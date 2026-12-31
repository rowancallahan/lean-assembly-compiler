-- SPDX-License-Identifier: GPL-2.0-only
import Typed
import Keyed
/-! # The prompt that follows a command has an empty line
So it is not the state in which Enter was pressed: there the line had letters. -/
set_option autoImplicit false
namespace Sys
/-- `sys` waits for a key, and nothing is typed yet -/
def Waits (t : State) : Prop := (phase t = 3) ∧ (n8 t.mem (CEL + 96) = 0)
/-- a round that did not wait for a key, or in which Enter came: if the prompt is there after it, it is a new one -/
theorem round_waits {b t u : State} (B : Start b) (r : Rounds b t) (n : phase t ≠ 3 ∨ Keyed.keyOf t = 13) (x : Round t u) (p : phase u = 3) : Waits u := ⟨p, Keyed.fresh_empty B ⟨t, r, x, n, p⟩⟩
theorem through_rounds {b v t : State} (r : Rounds b v) (h : Through v t) : Rounds b t := by
  induction h with
  | none => exact r
  | more _ _ x ih => exact .more ih x
end Sys
