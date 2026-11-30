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
* the one prelude fact `Close.PreludeOk pre envPre` (checked once by check_prelude.sh);
* the compiler accepts the source (`emitXs src = .ok o`), and `Close.SufOften o` holds (`ProgCkN`'s `allSuf`
  conjunct at arbitrarily large fuels: the one conjunct not yet proved for every accepted program);
Conclusion: for some fuel `kf`, a con-leche model `M` of the prelude env extended by the program's records, with
* δ for every emitted def;
* whenever `o`'s main has value `v` on `inp`, the code `compileNano` produces from `src` finishes with output `v` (`Finishes`: the full `CompileCorrect` run) on the DeepMind AArch64
  machine (loader contract `LoaderMaps`);
* `DenotesMainV M inp v`: `encL v` denotes some `Y`, and main at the input denotes that `Y`. -/
theorem joint_close_dm (V : Type w) [SetTheory V] (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    (hsuf : Close.SufOften o) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        compileNano ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect Proven.Top.armDM startState call compiled.code inp →
        LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes Proven.Top.armDM startState call v finishState) ∧
        DenotesMainV M inp v :=
  nano_close_loaded V Proven.Apc.Blocks.C_correct_native_release_armDM src hemit hpre hsuf

#print axioms joint_close_dm

/-- **the headline theorem on DeepMind ARM** (`Joint.nano_correct_loaded` with `compileNano` on `armDM`) -/
theorem nano_correct_dm (V : Type w) [SetTheory V] (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    (hsuf : Close.SufOften o) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        compileNano ⟨src⟩ = some compiled → NoCap src inp →
        StartCorrect Proven.Top.armDM startState call compiled.code inp →
        LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes Proven.Top.armDM startState call v finishState) :=
  nano_correct_loaded V Proven.Apc.Blocks.C_correct_native_release_armDM src hemit hpre hsuf

#print axioms nano_correct_dm

end JointCloseDM
