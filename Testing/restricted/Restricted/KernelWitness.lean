/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The assumptions of `safety` and `one_round` can be met: a good driver, and behaviours of the
model's four bare functions under which all the hook classes hold. (`Fits` with `Boot`:
`boot_meetable`.) -/
import Restricted.KernelOneRound
open LeanRV64D LeanRV64D.Functions Sail

namespace Restricted.Kernel
open Box

/-- a driver and disk that always do as asked -/
def idealDriver : Driver where
  read := fun _ d n => some (d n)
  write := fun _ d n x => (fun c => if c = n then x else d c, true)

theorem driver_meetable : ∃ v : Driver, v.Good := by
  refine ⟨idealDriver, ?_⟩
  constructor
  · intro t d n x h; exact (Option.some.inj h).symm
  · intro t d d' n h; cases h
  · intro t d n x c h; exact if_neg h
  · intro t d d' n x; rfl
  · intro t d d' n x _
    show (if n = n then x else d n) = (if n = n then x else d' n)
    rw [if_pos rfl, if_pos rfl]
  · intro t d n x _
    exact if_pos rfl

/-- planted: a driver that writes the data on every block is refused -/
theorem spray_refused : ¬ Driver.Good { idealDriver with write := fun _ _ _ x => (fun _ => x, true) } := by
  intro h
  have e := h.write_only 0 (fun _ => Vector.replicate 512 0) 0 (Vector.replicate 512 1) 1
    (by decide)
  have := congrArg (fun v : Block => v[0]) e
  simp at this

/-- The model declares these four as axioms, about which nothing is known, so they may be taken to
be: do nothing, and always the same random bits. -/
structure Idle : Prop where
  term_write : ∀ {α : Type} (x : α), plat_term_write x = (pure () : SailM Unit)
  load : ∀ a n, load_reservation a n = (pure () : SailM Unit)
  cancel : ∀ u, cancel_reservation u = (pure () : SailM Unit)
  random : ∀ u, get_16_random_bits u = (pure 0#16 : SailM (BitVec 16))

/-- then every assumption about them holds -/
theorem hooks_meetable (h : Idle) :
    QuietHooks ∧ QuietMemory ∧ QuietDevices ∧ SilentCancel ∧ ∀ lo hi, LocalHooks lo hi := by
  have rights : ∀ {α : Type} (a : α), KeepsRights (pure a : SailM α) := fun a s =>
    ⟨fun _ _ => rfl, rfl, fun _ q => q, fun _ q => q⟩
  have memory : ∀ {α : Type} (a : α), KeepsMemory (pure a : SailM α) := fun a s => rfl
  have devices : ∀ {α : Type} (a : α), KeepsDevices (pure a : SailM α) := fun a s _ _ => rfl
  have alike : ∀ {α : Type} (a : α) (lo hi : Nat) (s t : St), Agree lo hi s t →
      Restricted.Alike lo hi ((pure a : SailM α) s) ((pure a : SailM α) t) := fun a _ _ _ _ g => ⟨rfl, g⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_⟩, fun lo hi => ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals intros
  all_goals first
    | (rw [h.term_write]; first | exact rights _ | exact memory _ | exact devices _ |
        exact alike _ _ _ _ _ ‹_›)
    | (rw [h.load]; first | exact rights _ | exact memory _ | exact devices _ |
        exact alike _ _ _ _ _ ‹_›)
    | (rw [h.cancel]; first | exact rights _ | exact memory _ | exact devices _ |
        exact alike _ _ _ _ _ ‹_› | rfl)
    | (rw [h.random]; first | exact rights _ | exact memory _ | exact devices _ |
        exact alike _ _ _ _ _ ‹_›)

end Restricted.Kernel
