/- JointSail (keep_round1_main-dm): the joint end-to-end theorem on the Sail ARM v9.4-A model, ONE environment (Lean 4.35.0-rc3).
`Joint.joint_gen` (back-end entry `chkD` + bridge `GenOkF` + con-leche acceptance) instantiated with the Sail back-end proof
`ArmSail.C_correct_native_release_armSail : CompileCorrect Proven.Top.armSail compileNano` (Arm/sail/ArmSail/TopN.lean). -/
import Joint
import ArmSail.TopN

namespace JointSail
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **joint theorem on Sail ARM** (see `JointDM.joint_dm` for the reading). -/
theorem joint_sail (V : Type w) [SetTheory V]
    (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) {K kf : Nat} (hok : Gen.GenOkF K kf e ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : Proven.Top.armSail.State) (call : Call),
        compileNano ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect Proven.Top.armSail startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs Proven.Top.armSail startState finishState ∧
          readMemory (Proven.Top.armSail.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v :=
  joint_gen V ArmSail.C_correct_native_release_armSail e hchk accepted hok

#print axioms joint_sail

end JointSail
