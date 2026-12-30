/- JointCloseX86: `Joint.nano_theorem_loaded` on Kraken's x86-64 model (AeneasVerif/kraken @ 120924f9, MIT), through the
PROPOSED Spec file Testing/x86/Spec/X86/Kraken.lean (`Proven.Top.x86K`, `X86Executable`, `X86Writable`; kept outside
Spec/ until the owner approves it). Built only by Main/lakefile-x86.toml. The back-end proof is
`X86K.C_correct_release_x86K` (Testing/x86/X86K/XRelease.lean). -/
import Joint
import CleanStop
import X86K.XRelease

namespace JointCloseX86
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on Kraken x86-64** (`Joint.nano_theorem_loaded` with `compileNanoX86` on `x86K`) -/
theorem nano_theorem_x86 (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
        ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧
          (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.x86K startState call out finishState)) :=
  nano_theorem_loaded V Proven.Top.x86K Proven.Top.X86Executable Proven.Top.X86Writable X86K.compileNanoX86
    X86K.C_correct_release_x86K src o pre envPre h

#print axioms nano_theorem_x86

/-! ## Runs that stop (the companions of the headline; generic: Main/CleanStop.lean) -/

/-- **the capacity stop on Kraken x86-64** (`Joint.nano_stop_capacity`): enough work memory, and the reference semantics stops
at the buffer capacity: the run returns with status −2, output length 0, and only the work block changed -/
theorem nano_stop_capacity_x86 (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.x86K.State) (call : Call)
    (h : (X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧ (¬ NoCap src input) ∧
      (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    ∃ finishState, StopsWith Proven.Top.x86K capStatus startState call finishState :=
  nano_stop_capacity Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K
    src compiled input startState call h

/-- **the memory stop on Kraken x86-64** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −1,
output length 0, and only the work block changed -/
theorem nano_stop_memory_x86 (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.x86K.State) (call : Call)
    (h : (X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧
      (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
      (call.workLength < memoryNeeded compiled input)) :
    ∃ finishState, StopsWith Proven.Top.x86K oomFlag startState call finishState :=
  nano_stop_memory Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K
    src compiled input startState call h

/-- **every run on Kraken x86-64** (`Joint.nano_outcome`): a clean stop with status −1, a clean stop with status −2, or the
output main denotes (in the output block when it fits; an output that does not fit is the one open case) -/
theorem nano_outcome_x86 (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
        ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith Proven.Top.x86K oomFlag startState call finishState)) ∨
        ((¬ NoCap src input) ∧ (∃ finishState, StopsWith Proven.Top.x86K capStatus startState call finishState)) ∨
        (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ call.workLength / 8) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, EndsWith Proven.Top.x86K startState call out finishState))) :=
  nano_outcome V Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K src o pre envPre h

/-- **the right answer or a visible stop on Kraken x86-64** (`Joint.nano_outcome_full`): with an output block of at least an
eighth of the work block, every correctly started run ends with the output main denotes, or stops cleanly with status −2 or −1 -/
theorem nano_outcome_full_x86 (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
        ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
          (call.workLength / 8 ≤ call.outputLength)) →
        ∃ finishState,
          (∃ out : List UInt8, (S.MainDenotes input out) ∧
            (EndsWith Proven.Top.x86K startState call out finishState)) ∨
          (StopsWith Proven.Top.x86K capStatus startState call finishState) ∨
          (StopsWith Proven.Top.x86K oomFlag startState call finishState) :=
  nano_outcome_full V Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K src o pre envPre h

#print axioms nano_stop_capacity_x86
#print axioms nano_stop_memory_x86
#print axioms nano_outcome_x86
#print axioms nano_outcome_full_x86

end JointCloseX86
