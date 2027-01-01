/- **The RISC-V machine is strict**: it takes a step exactly where the Sail model retires an instruction (`Retires`, Spec/Riscv.lean), so a trap is no
step.  The compiler's proofs follow runs that go well; none of them would notice a machine that lets a trap pass (Testing/notes/SPEC_PLANTED.md). -/
import Spec.RiscvMachine
namespace Proven.Top

theorem rv_step (s t : St) : riscv.step s = some t ↔ Retires s t := by
  show riscvStep s = some t ↔ _
  unfold riscvStep Retires
  constructor
  · intro h; split at h
    · rename_i a b; cases h; exact ⟨⟨_, _, a⟩, b⟩
    · cases h
  · rintro ⟨⟨w, s1, a⟩, b⟩; rw [a, b]

end Proven.Top
