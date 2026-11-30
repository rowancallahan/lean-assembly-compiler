/- JointCloseSail (CLOSE-B): `Joint.nano_close` on the Sail ARM v9.4-A model. This is the checker-free-per-program
counterpart of keep_round1_main-dm's `JointSail.joint_sail`. Build it on a merge of keep_round1_close-b and
keep_round1_main-dm, where `ArmSail.TopN` is in the Main package. The back-end proof is
`ArmSail.C_correct_native_release_armSail : CompileCorrect Proven.Top.armSail compileNano` (Arm/sail/ArmSail/TopN.lean). -/
import Joint
import ArmSail.TopN

namespace JointCloseSail
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the end-to-end theorem on Sail ARM, checker-free per program**. For the reading, see `JointCloseDM.joint_close_dm`. -/
theorem joint_close_sail (V : Type w) [SetTheory V] (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {tinyg : ByteArray} {pre : Array Declaration} {envPre : Env} (hpre : Close.closePre tinyg = .ok pre)
    (accPre : Cached.checkDecls .verified Close.closePins pre = .ok envPre) (hpreOk : Close.PreOk pre = true)
    {K kf : Nat} (hprog : Close.ProgCk K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf o), CvalParams M ∧
      (∀ d ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf o) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : Proven.Top.armSail.State) (call : Call),
        compileNano ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect Proven.Top.armSail startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs Proven.Top.armSail startState finishState ∧
          readMemory (Proven.Top.armSail.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v :=
  nano_close V ArmSail.C_correct_native_release_armSail src hemit hchk hpre accPre hpreOk hprog

#print axioms joint_close_sail

end JointCloseSail
