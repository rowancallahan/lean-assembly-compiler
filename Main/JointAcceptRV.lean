/- Main/JointAcceptRV: **PROPOSAL, wording to be approved by the owner** (Testing/notes/ACCEPT.md): `JointCloseRV.nano_theorem_rv` from the compiler's answer alone
(`Joint.nano_theorem_compiled` with `compileC` on the Sail RISC-V machine).  ROOT package only (lib JointRV).  Axioms: those of `C_correctLO`. -/
import JointAccept
import JointCloseRV
namespace JointCloseRV
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on Sail RISC-V, from the compiler's answer alone**.  PROPOSAL. -/
theorem nano_theorem_compiled_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration)
    (h : (compileC (SrcC.mk src) = some compiled) ∧ (PreludeOk V pre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
        ∀ (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
          ((UsesNat src = true → NoBig src input) ∧
            (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes Proven.Top.riscv startState call out finishState)) := by
  obtain ⟨o, ho, S, hS⟩ := nano_theorem_compiled V Proven.Top.riscv compileC C_correctLO accepts_C src compiled pre h
  exact ⟨o, ho, S, fun input s call a => hS input s call ⟨fun p hp => never_full_rv src compiled input s call ⟨h.1, a.2.1, trivial, a.2.2⟩ p hp (noBig_of a.1 p hp), a⟩⟩

end JointCloseRV
