/- JointCloseX86: `Joint.nano_theorem_loaded` on Kraken's x86-64 model (AeneasVerif/kraken @ 120924f9, MIT), through the
PROPOSED Spec file Testing/x86/Spec/X86/Kraken.lean (`Proven.Top.x86K`, `X86Executable`, `X86Writable`; kept outside
Spec/ until the owner approves it). Built only by Main/lakefile-x86.toml. The back-end proof is
`X86K.C_correct_release_x86K` (Testing/x86/X86K/XRelease.lean). -/
import Joint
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

end JointCloseX86
