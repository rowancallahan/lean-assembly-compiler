/- Halting, the machine-independent part: an address whose byte is absent at the start lies outside the (present)
output and work blocks, so the memory frame of `CompileCorrect`/`CompileRuns` keeps it absent at the finish. -/
import Spec.Top

namespace Proven.Top

theorem outside_of_absent {m : MachineState} {a b : UInt64} {n len : Nat} (hn : n ≤ len) (hp : Present m b len)
    (ha : m.memory a = none) : Outside a (b, n) := by
  unfold Outside; dsimp only
  apply Classical.byContradiction; intro hc
  have h1 : b.toNat ≤ a.toNat := by omega
  have h2 : a.toNat - b.toNat < len := by omega
  have he : b + (a.toNat - b.toNat).toUInt64 = a := by
    apply UInt64.toNat_inj.mp
    have := a.toNat_lt
    rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    simp only [Nat.mod_eq_of_lt (show a.toNat - b.toNat < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have := hp _ h2
  rw [he, ha] at this
  exact absurd this (by simp)

/-- **the return byte stays absent** across a run with the `CompileCorrect` / `CompileRuns` frame -/
theorem absent_preserved {m0 m1 : MachineState} {call : Call} {n : Nat} (hn : n ≤ call.outputLength)
    (hop : Present m0 call.outputAddress call.outputLength) (hwp : Present m0 call.workAddress call.workLength)
    (hframe : ∀ a, Outside a (call.outputAddress, n) → Outside a (call.workAddress, call.workLength) →
      m1.memory a = m0.memory a)
    (ha : m0.memory call.returnAddress = none) : m1.memory call.returnAddress = none := by
  rw [hframe _ (outside_of_absent hn hop ha) (outside_of_absent (Nat.le_refl _) hwp ha), ha]

/-- a machine that takes no step at a configured state whose PC is a 4-aligned RAM address with no byte loaded -/
def HaltsAbsent (machine : Machine) : Prop :=
  ∀ s : machine.State, machine.configured s →
    machine.ramStart ≤ (machine.observe s).programCounter.toNat ∧
      (machine.observe s).programCounter.toNat + 4 ≤ machine.ramEnd →
    (machine.observe s).programCounter.toNat % 4 = 0 →
    (machine.observe s).memory (machine.observe s).programCounter = none → machine.step s = none

/-- **the finish state is halted**, from `StartCorrect`, the return, the memory frame and `configured` -/
theorem halted_of {machine : Machine} (hH : HaltsAbsent machine) {s f : machine.State} {call : Call}
    {code input : List UInt8} (sc : StartCorrect machine s call code input) {n : Nat} (hn : n ≤ call.outputLength)
    (hpc : (machine.observe f).programCounter = call.returnAddress)
    (hframe : ∀ a, Outside a (call.outputAddress, n) → Outside a (call.workAddress, call.workLength) →
      (machine.observe f).memory a = (machine.observe s).memory a)
    (hcfg : machine.configured f) : Halted machine f := by
  have ha := absent_preserved hn sc.outputPresent sc.workPresent hframe sc.returnAbsent
  exact hH f hcfg (hpc ▸ sc.returnInRam) (hpc ▸ sc.returnAligned) (hpc ▸ ha)

end Proven.Top
