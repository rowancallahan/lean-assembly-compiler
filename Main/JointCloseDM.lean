/- JointCloseDM (CLOSE-B): `Joint.nano_close_loaded` on DeepMind's AArch64 model. This is the checker-free-per-program
counterpart of keep_round1_main-dm's `JointDM.joint_dm`. Build it on a merge of keep_round1_close-b and
keep_round1_main-dm, where `Blocks.ArmDMRelease` is in the Main package. The machine is `Proven.Top.armDM`
(Spec/ARM/DeepMind.lean), and the back-end proof is `C_correct_native_release_armDM` (Arm/apc/Blocks/ArmDMRelease.lean). -/
import Joint
import Blocks.ArmDMRelease

namespace JointCloseDM
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the end-to-end theorem on DeepMind ARM, checker-free per program.** Assumptions:
* con-leche accepts the fixed prelude `pre := Close.closePre tinyg` once (`accPre`), and `PreOk pre` holds;
* the compiler accepts the source (`emitXs src = .ok o`, `chkD o`), and the program-only check `ProgCk` holds;
* `hIdeq` is temporary.
Conclusion: a con-leche model `M` of the prelude env extended by the program's records, with
* δ for every emitted def;
* whenever `o`'s main has value `v` on `inp`, the code `compileNano` produces writes `v` on the DeepMind AArch64
  machine (loader contract `LoaderMaps`);
* `DenotesMain M inp v`. -/
theorem joint_close_dm (V : Type w) [SetTheory V] (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {tinyg : ByteArray} {pre : Array Declaration} {envPre : Env} (hpre : Close.closePre tinyg = .ok pre)
    (accPre : Cached.checkDecls .verified Close.closePins pre = .ok envPre) (hpreOk : Close.PreOk pre = true)
    {K kf : Nat} (hprog : Close.ProgCk K kf o = true)
    (hIdeq : ∀ M : Model V envPre, CvalParams M →
      Bridge.Real.Engine.HeadSem M (Bridge.Real.NanoDen.nm "instDecidableEqBool") Close.ideqHead) :
    ∃ M : Model V (Close.envClose envPre kf o), CvalParams M ∧
      (∀ d ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf o) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        compileNano ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect Proven.Top.armDM startState call compiled.code inp →
        LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs Proven.Top.armDM startState finishState ∧
          readMemory (Proven.Top.armDM.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v :=
  nano_close_loaded V Proven.Apc.Blocks.C_correct_native_release_armDM src hemit hchk hpre accPre hpreOk hprog hIdeq

#print axioms joint_close_dm

end JointCloseDM
