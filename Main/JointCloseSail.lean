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
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : Proven.Top.armSail.State) (call : Call),
        compileNano ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect Proven.Top.armSail startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes Proven.Top.armSail startState call v finishState) ∧
        DenotesMainV M inp v :=
  nano_close V ArmSail.C_correct_native_release_armSail src hemit hpre

#print axioms joint_close_sail

/-- **the headline theorem on Sail ARM** (`Joint.nano_correct` with `compileNano` on `armSail`) -/
theorem nano_correct_sail (V : Type w) [SetTheory V] (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : Proven.Top.armSail.State) (call : Call),
        compileNano ⟨src⟩ = some compiled → NoCap src inp →
        StartCorrect Proven.Top.armSail startState call compiled.code inp →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes Proven.Top.armSail startState call v finishState) :=
  nano_correct V ArmSail.C_correct_native_release_armSail src hemit hpre

#print axioms nano_correct_sail

/-- **the headline theorem on Sail ARM, as stated to a reader** (`nano_correct_sail` restated) -/
theorem nano_theorem_sail (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.armSail.State) (call : Call),
        ((compileNano (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (StartCorrect Proven.Top.armSail startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.armSail startState call out finishState)) :=
  nano_theorem V Proven.Top.armSail compileNano ArmSail.C_correct_native_release_armSail src o pre envPre h

#print axioms nano_theorem_sail

end JointCloseSail
