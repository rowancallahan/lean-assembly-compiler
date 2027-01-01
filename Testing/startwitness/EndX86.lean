/- Testing/startwitness/EndX86: one real run on the x86-64 model with NO hypothesis left: the hand-written copy program
`X86K.m1` (68 bytes; not an output of nano) started on every input, runs to its return address with the input copied. -/
import X86
import X86K.M1Top

namespace StartWitness
open Proven.Top Proven.Top.Alloc X86K
open Kraken.X64 hiding MachineState

theorem copy_runs (input : List UInt8) (small : input.length ≤ maxInput) :
    ∃ (s finish : x86K.State) (call : Call), StartCorrect x86K s call m1 input ∧
      LoaderMaps (machine := x86K) X86Executable X86Writable s call m1 ∧ Runs x86K s finish ∧
      (x86K.observe finish).programCounter = call.returnAddress ∧ Halted x86K finish ∧
      readMemory (x86K.observe finish) call.outputAddress input.length = some input := by
  have m : maxInput = 2 ^ 20 := rfl
  have fit : Fits (2 ^ 30) m1 input input.length 0 := by unfold Fits; rw [m1_length]; omega
  obtain ⟨s, call, hs, hl, ho, -⟩ := x86_start_exists m1 input input.length 0 small fit
  obtain ⟨finish, run, pc, -, out, -, -, -, -, halted⟩ :=
    copy_correct (CopyP.mk) ⟨m1, 1, fun _ => []⟩ (fun x : List UInt8 => x) id id input s call rfl (fun _ => rfl) hs hl
      (by show input.length ≤ call.outputLength; omega) (by simp [memoryNeeded, peak])
  exact ⟨s, finish, call, hs, hl, run, pc, halted, out⟩

#print axioms copy_runs
end StartWitness
