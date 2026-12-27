/- Main/JointAcceptRV: **PROPOSAL, wording to be approved by the owner** (Testing/notes/ACCEPT.md): `JointCloseRV.nano_theorem_rv` from the compiler's answer alone
(`Joint.nano_theorem_compiled` with `compileC` on the Sail RISC-V machine).  ROOT package only (lib JointRV).  Axioms: those of `C_correctLO`. -/
import JointAccept
import JointCloseRV
namespace JointCloseRV
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on Sail RISC-V, from the compiler's answer alone**.  PROPOSAL. -/
theorem nano_theorem_compiled_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration) (envPre : Env)
    (h : (compileC (SrcC.mk src) = some compiled) ∧ (Close.PreludeOk pre envPre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      ∃ S : EmittedModel V envPre o,
        ∀ (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
          ((NoCap src input) ∧ (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (S.MainDenotes input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes Proven.Top.riscv startState call out finishState)) :=
  nano_theorem_compiled V Proven.Top.riscv compileC C_correctLO accepts_C src compiled pre envPre h

end JointCloseRV
