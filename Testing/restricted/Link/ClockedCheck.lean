/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `NanoDoesClocked` is not about nothing, and a wrong version of it is false. -/
import Link.Clocked
import Link.Witness

namespace Link
open LeanRV64D LeanRV64D.Functions Sail Restricted Restricted.Kernel
open Restricted.Kernel (pc reg)

/-- there are states after every count of steps up to `k` -/
theorem inv_all {k : Nat} {Inv : Nat → St → Prop} {s : St} (h0 : Inv 0 s)
    (step : ∀ j t, j < k → Inv j t → ∃ t', Inv (j + 1) t') : ∀ j ≤ k, ∃ t, Inv j t := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨s, h0⟩
  | succ j ih =>
    intro h
    obtain ⟨t, i⟩ := ih (by omega)
    exact step j t (by omega) i

/-- a run that ends, with `mtime` set to any value at the end -/
theorem clocked_met (x : BitVec 64) : ∃ (k : Nat) (t : St), 0 < k ∧ reg t 11 = 24 ∧
    t.regs.get? .mtime = some x := by
  refine premises_met fun s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 r1 d => ?_
  obtain ⟨k, Inv, h0, time, step, done_⟩ :=
    nanoDoesClocked s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  obtain ⟨t, i⟩ := inv_all h0 (fun j t lt i => by
    obtain ⟨-, -, -, t', -, i'⟩ := step j t lt i
    exact ⟨t', i'⟩) k (Nat.le_refl _)
  obtain ⟨ret, -, a1, -⟩ := done_ _ (time k t i x 0 0)
  have mtime : (clocked t x 0 0).regs.get? .mtime = some x := by
    unfold clocked
    simp [Std.ExtDHashMap.get?_insert]
  refine ⟨k, _, Nat.pos_of_ne_zero fun z => ?_, a1, mtime⟩
  subst z
  obtain ⟨ret0, -, -, -⟩ := done_ s h0
  have back := ret0.back
  rw [h12, r1, d] at back
  exact absurd (Option.some.inj back) (by decide)

/-- the wrong version: the state at the end has the `mtime` of the start -/
def ClockStands (I : Image) : Prop :=
  ∀ (s : St), Mach s 0x0000000A00000000#64 → pc s = some I.decide →
    ∀ (k : Nat) (Inv : Nat → St → Prop), Inv 0 s → (∀ j t, Inv j t → ∀ x y z, Inv j (clocked t x y z)) →
      (∀ j t, j < k → Inv j t → ∃ t', Inv (j + 1) t') →
      ∀ t, Inv k t → t.regs.get? .mtime = s.regs.get? .mtime

/-- no invariant of a run is like that: a time step changes `mtime` -/
theorem not_clockStands : ¬ ClockStands image := by
  intro wrong
  refine premises_met fun s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 r1 d => ?_
  obtain ⟨k, Inv, h0, time, step, -⟩ :=
    nanoDoesClocked s u p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  have more : ∀ j t, j < k → Inv j t → ∃ t', Inv (j + 1) t' := fun j t lt i => by
    obtain ⟨-, -, -, t', -, i'⟩ := step j t lt i
    exact ⟨t', i'⟩
  obtain ⟨t, i⟩ := inv_all h0 more k (Nat.le_refl _)
  have two := fun x => wrong s h3 h12 k Inv h0 time more _ (time k t i x 0 0)
  have get : ∀ x : BitVec 64, (clocked t x 0 0).regs.get? .mtime = some x := fun x => by
    unfold clocked
    simp [Std.ExtDHashMap.get?_insert]
  have e := (two 0).trans (two 1).symm
  rw [get, get] at e
  exact absurd (Option.some.inj e) (by decide)

#print axioms nanoDoesClocked
#print axioms clocked_met
#print axioms not_clockStands
#print axioms nanoDoes
#print axioms nanoDoes_not_empty

end Link
