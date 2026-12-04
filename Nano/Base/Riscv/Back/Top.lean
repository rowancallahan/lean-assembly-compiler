/- The top-level statement `Spec/Top.lean` for RISC-V, from `Implements1` (`Spec/Implements1.lean`).

`implements1_top` is the one adapter: any `Implements1With encA encB code f space` code, loaded as the bytes
`wordBytes code`, satisfies the top-level conclusion (run to the return address, result in the output block)
and the frame facts.  `compile` is the `XPipe` compiler `compileX1` (the list front end, `compile%`), and
`compile_correct` / `compile_frame` are the owner's statements for it. -/
import Nano.Base.Compiler.Front.PipeIMachine
import Spec.RiscvMachine
import Nano.Base.Riscv.Back.TopCore
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Proven.Top

/-! ## The `XPipe` compiler -/

/-- an `XPipe` runs as its denotation (it never fails) -/
instance : Program XPipe := ⟨fun program input => some (program.denote input)⟩

/-- `compileX1` with the code as bytes and the work space bound `XPipe.space1` -/
def compile (program : XPipe) : Option Compiled :=
  match compileX1 program with
  | .ok code => some ⟨wordBytes code, XPipe.space1 program⟩
  | .error _ => none

theorem compile_inv {program : XPipe} {compiled : Compiled} (compiles : compile program = some compiled) :
    ∃ code, compileX1 program = .ok code ∧ compiled = ⟨wordBytes code, XPipe.space1 program⟩ := by
  unfold compile at compiles
  split at compiles
  · next code h => exact ⟨code, h, (Option.some.inj compiles).symm⟩
  · exact nomatch compiles

theorem compile_top {program : XPipe} {compiled : Compiled} {α β : Type} {f : α → β}
    {encodeInput : α → List UInt8} {encodeOutput : β → List UInt8} {argument : α} {startState : riscv.State}
    {call : Call}
    (compiles : compile program = some compiled)
    (computes : Computes program f encodeInput encodeOutput)
    (startsRight : StartCorrect riscv startState call compiled.code (encodeInput argument))
    (outputFits : (encodeOutput (f argument)).length ≤ call.outputLength)
    (enoughWorkSpace : compiled.space (encodeInput argument).length ≤ call.workLength) :
    ∃ finishState : St,
      Runs riscv startState finishState ∧
      (riscvObserve finishState).programCounter = call.returnAddress ∧
      readMemory (riscvObserve finishState) call.outputAddress (encodeOutput (f argument)).length
        = some (encodeOutput (f argument)) ∧
      (∀ address, Outside address (call.outputAddress, (encodeOutput (f argument)).length) →
        Outside address (call.workAddress, call.workLength) →
        (riscvObserve finishState).memory address = (riscvObserve startState).memory address) ∧
      (∀ number ∈ riscvMapping.kept,
        (riscvObserve finishState).register number = (riscvObserve startState).register number) ∧
      Cfg finishState ∧
      (riscvObserve finishState).register riscvMapping.outputLength
        = (encodeOutput (f argument)).length.toUInt64 := by
  obtain ⟨code, hcode, rfl⟩ := compile_inv compiles
  have hrun : program.denote (encodeInput argument) = encodeOutput (f argument) :=
    Option.some.inj (computes argument)
  have := implements1_top (argument := encodeInput argument) (compileX1_ok hcode) startsRight
    (by simpa only [encRaw, hrun] using outputFits) enoughWorkSpace
  simp only [encRaw, hrun] at this
  obtain ⟨finishState, h1, h2, h3, h4, h5, h6, h7⟩ := this
  exact ⟨finishState, h1, h2, h3, h4, h5, h6, h7 trivial⟩

/-- **The top-level theorem** for the RISC-V `XPipe` compiler (`Spec/Top.lean`) -/
theorem compile_correct {program : XPipe} {compiled : Compiled} {α β : Type} {f : α → β}
    {encodeInput : α → List UInt8} {encodeOutput : β → List UInt8} {argument : α} {startState : riscv.State}
    {call : Call}
    (compiles : compile program = some compiled)
    (computes : Computes program f encodeInput encodeOutput)
    (startsRight : StartCorrect riscv startState call compiled.code (encodeInput argument))
    (outputFits : (encodeOutput (f argument)).length ≤ call.outputLength)
    (enoughWorkSpace : compiled.space (encodeInput argument).length ≤ call.workLength) :
    ∃ finishState,
      Runs riscv startState finishState ∧
      (riscv.observe finishState).programCounter = call.returnAddress ∧
      readMemory (riscv.observe finishState) call.outputAddress (encodeOutput (f argument)).length
        = some (encodeOutput (f argument)) := by
  obtain ⟨finishState, h1, h2, h3, -⟩ := compile_top compiles computes startsRight outputFits enoughWorkSpace
  exact ⟨finishState, h1, h2, h3⟩

/-- **The frame facts**, same hypotheses: memory outside the result and the work block unchanged, the
kept registers unchanged, the control state `Cfg` again, the result length in `a1` -/
theorem compile_frame {program : XPipe} {compiled : Compiled} {α β : Type} {f : α → β}
    {encodeInput : α → List UInt8} {encodeOutput : β → List UInt8} {argument : α} {startState : riscv.State}
    {call : Call}
    (compiles : compile program = some compiled)
    (computes : Computes program f encodeInput encodeOutput)
    (startsRight : StartCorrect riscv startState call compiled.code (encodeInput argument))
    (outputFits : (encodeOutput (f argument)).length ≤ call.outputLength)
    (enoughWorkSpace : compiled.space (encodeInput argument).length ≤ call.workLength) :
    ∃ finishState,
      Runs riscv startState finishState ∧
      (riscv.observe finishState).programCounter = call.returnAddress ∧
      (∀ address, Outside address (call.outputAddress, (encodeOutput (f argument)).length) →
        Outside address (call.workAddress, call.workLength) →
        (riscv.observe finishState).memory address = (riscv.observe startState).memory address) ∧
      (∀ number ∈ riscv.mapping.kept,
        (riscv.observe finishState).register number = (riscv.observe startState).register number) ∧
      riscv.configured finishState ∧
      (riscv.observe finishState).register riscv.mapping.outputLength
        = (encodeOutput (f argument)).length.toUInt64 := by
  obtain ⟨finishState, h1, h2, -, h4, h5, h6, h7⟩ :=
    compile_top compiles computes startsRight outputFits enoughWorkSpace
  exact ⟨finishState, h1, h2, h4, h5, h6, h7⟩

end Proven.Top
