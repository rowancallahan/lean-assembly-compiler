/- M1 seed (Testing/notes/X86_PLAN.md): a two-instruction x86-64 program proved on Kraken's semantics, on Lean
4.37.0, for every well-formed layout (instruction sizes are whatever the assembler chooses). Checks that Kraken's
step tactics and `Eventually` work from a non-module file on our toolchain. Not a nano program yet. -/
import Kraken.Tactics
import Kraken.X64.OmniSemantics
open Kraken Kraken.X64
open Kraken (WellFormedLayout)

namespace X86Probe

/-- `mov $41, %rax; add $1, %rax` (AST built directly: no parser) -/
def tiny : Program := [
  .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 41)))),
  .instr (.regular .W64 .W64 (.add (.reg (.low .rax .W64)) (.imm (.int64 1)))) ]

/-- every run of `tiny` reaches its end with `rax = 42` -/
theorem tiny_correct [layout : WellFormedLayout tiny] (s : MachineData) :
    Eventually (step1 tiny.toExecutable)
      (fun s' => (s'.pc = tiny.toExecutable.addrOf tiny.length) ∧ (s'.data.regs.rax = 42))
      ⟨s, layout.start⟩ := by
  kprologue tiny with s
  sym => kstep; tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- info: 'X86Probe.tiny_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tiny_correct

end X86Probe
