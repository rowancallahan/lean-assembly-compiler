/- Main/JointAcceptDM: **PROPOSAL, wording to be approved by the owner** (Testing/notes/ACCEPT.md): `JointCloseDM.nano_theorem_dm` from the compiler's answer alone
(`Joint.nano_theorem_compiled_loaded`).  Built by lakefile-arm.toml. -/
import JointAccept
import JointCloseDM
namespace JointCloseDM
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on DeepMind ARM, from the compiler's answer alone**.  PROPOSAL. -/
theorem nano_theorem_compiled_dm (V : Type w) [SetTheory V]
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration)
    (h : (compileNano (SrcC.mk src) = some compiled) ∧ (PreludeOk V pre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
        ∀ (input : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
          ((UsesNat src = true → NoBig src input) ∧
            (StartCorrect Proven.Top.armDM startState call compiled.code input) ∧
            (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
            ((out.length ≤ call.outputLength) →
              (∃ finishState, Finishes Proven.Top.armDM startState call out finishState)) := by
  obtain ⟨o, ho, S, hS⟩ := nano_theorem_compiled_loaded V Proven.Top.armDM Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable compileNano
    Proven.Apc.Blocks.C_correct_native_release_armDM (accepts_nano Proven.Top.armDM (fun _ _ => True) (fun _ _ => True)) src compiled pre h
  exact ⟨o, ho, S, fun input s call a => hS input s call ⟨fun p hp => Proven.Apc.Blocks.never_full_armDM src compiled input s call ⟨h.1, a.2.1, a.2.2.1, a.2.2.2⟩ p hp (noBig_of a.1 p hp), a⟩⟩

#print axioms nano_theorem_compiled_dm

end JointCloseDM
