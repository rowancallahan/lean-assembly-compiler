/- JointDM (keep_round1_main-dm): the joint end-to-end theorem on DeepMind's AArch64 model, ONE environment (Lean 4.35.0-rc3).
`Joint.joint_gen_loaded` (back-end entry `chkD` + bridge `GenOkF` + con-leche acceptance) instantiated with the DeepMind back-end
proof `C_correct_native_release_armDM : CompileCorrectLoaded armDM ArmDMExecutable ArmDMWritable compileNano`
(Arm/apc/Blocks/ArmDMRelease.lean).  The machine is `Proven.Top.armDM` (Spec/ARM/DeepMind.lean). -/
import Joint
import Blocks.ArmDMRelease

namespace JointDM
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **joint theorem on DeepMind ARM**: for an Expr program `e` passing `chkD` and the bridge's `GenOkF` on a stream con-leche
accepts, there is a con-leche model `M` of `env` such that whenever `e`'s main has value `v` on `inp`, the code `compileNano`
produces for `decText e` writes `v` on the DeepMind AArch64 machine (loader contract `LoaderMaps`), and `DenotesMain M inp v`. -/
theorem joint_dm (V : Type w) [SetTheory V]
    (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) {K kf : Nat} (hok : Gen.GenOkF K kf e ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        compileNano ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect Proven.Top.armDM startState call compiled.code inp →
        LoaderMaps Proven.Apc.Blocks.ArmDMExecutable Proven.Apc.Blocks.ArmDMWritable startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs Proven.Top.armDM startState finishState ∧
          readMemory (Proven.Top.armDM.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v :=
  joint_gen_loaded V Proven.Apc.Blocks.C_correct_native_release_armDM e hchk accepted hok

#print axioms joint_dm

end JointDM
