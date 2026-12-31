/- Main/JointAcceptDM: **PROPOSAL, wording to be approved by the owner** (Testing/notes/ACCEPT.md): `JointCloseDM.nano_theorem_dm` from the compiler's answer alone
(`Joint.nano_theorem_compiled_loaded`).  Built by lakefile-arm.toml. -/
import JointAccept
import JointCloseDM
namespace JointCloseDM
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on DeepMind ARM, from the compiler's answer alone**.  PROPOSAL. -/
theorem nano_theorem_compiled_dm (V : Type w) [SetTheory V]
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration) (envPre : Env)
    (h : (compileNano (SrcC.mk src) = some compiled) ∧ (Close.PreludeOk pre envPre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      ∃ S : EmittedModel V envPre o,
        ∀ (input : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
          ((StartCorrect Proven.Top.armDM startState call compiled.code input) ∧
            (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (S.MainDenotes input out) ∧
            ((out.length ≤ call.outputLength) →
              (∃ finishState, Finishes Proven.Top.armDM startState call out finishState)) := by
  obtain ⟨o, ho, S, hS⟩ := nano_theorem_compiled_loaded V Proven.Top.armDM Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable compileNano
    Proven.Apc.Blocks.C_correct_native_release_armDM (accepts_nano Proven.Top.armDM (fun _ _ => True) (fun _ _ => True)) src compiled pre envPre h
  exact ⟨o, ho, S, fun input s call a => hS input s call ⟨Proven.Apc.Blocks.never_full_armDM src compiled input s call ⟨h.1, a.1, a.2.1, a.2.2⟩, a⟩⟩

#print axioms nano_theorem_compiled_dm

end JointCloseDM
