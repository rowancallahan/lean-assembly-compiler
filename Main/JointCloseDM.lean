/- JointCloseDM: the headline on DeepMind's AArch64 model: `nano_theorem_dm` (= `Joint.nano_theorem_loaded` with
`compileNano` on `armDM`), `nano_correct_dm`, and the fuel-explicit form `joint_close_dm` (`Joint.nano_close_loaded`).
Built only by Main/lakefile-arm.toml (setup: Main/ARM_BUILD.md). The machine is `Proven.Top.armDM`
(Spec/ARM/DeepMind.lean), and the back-end proof is `C_correct_native_release_armDM` (Arm/apc/Blocks/ArmDMRelease.lean). -/
import Joint
import CleanStop
import Blocks.ArmDMRelease

namespace JointCloseDM
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the end-to-end theorem on DeepMind ARM, checker-free per program.** Assumptions:
* the one prelude fact `Close.PreludeOk pre envPre` (checked once by Testing/denotes_real/check_prelude.sh);
* the compiler accepts the source (`emitXs src = .ok o`), and that is the only program hypothesis
  (with the prelude fact `Close.PreludeOk`);
Conclusion: for some fuel `kf`, a con-leche model `M` of the prelude env extended by the program's records, with
* δ for every emitted def;
* whenever `o`'s main has value `v` on `inp`, the code `compileNano` produces from `src` finishes with output `v` (`Finishes`: the full `CompileCorrect` run) on the DeepMind AArch64
  machine (loader contract `LoaderMaps`);
* `DenotesMainV M inp v`: `encL v` denotes some `Y`, and main at the input denotes that `Y`. -/
theorem joint_close_dm (V : Type w) [SetTheory V] (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        compileNano ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect Proven.Top.armDM startState call compiled.code inp →
        LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes Proven.Top.armDM startState call v finishState) ∧
        DenotesMainV M inp v :=
  nano_close_loaded V Proven.Apc.Blocks.C_correct_native_release_armDM src hemit hpre

#print axioms joint_close_dm

/-- **the headline theorem on DeepMind ARM** (`Joint.nano_correct_loaded` with `compileNano` on `armDM`).  There is no assumption that no list is full: with enough work memory
none is (`never_full_armDM`) -/
theorem nano_correct_dm (V : Type w) [SetTheory V] (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        compileNano ⟨src⟩ = some compiled → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        StartCorrect Proven.Top.armDM startState call compiled.code inp →
        LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes Proven.Top.armDM startState call v finishState) :=
  nano_correct_loaded V Proven.Apc.Blocks.C_correct_native_release_armDM src hemit hpre

#print axioms nano_correct_dm

/-- **the headline theorem on DeepMind ARM, as stated to a reader** (`nano_correct_dm` restated) -/
theorem nano_theorem_dm (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        ((compileNano (SrcC.mk src) = some compiled) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect Proven.Top.armDM startState call compiled.code input) ∧
          (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.armDM startState call out finishState)) := by
  obtain ⟨S, hS⟩ := nano_theorem_loaded V Proven.Top.armDM Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable compileNano
    Proven.Apc.Blocks.C_correct_native_release_armDM src o pre envPre h
  exact ⟨S, fun compiled input s call a => hS compiled input s call ⟨a.1, fun p hp => Proven.Apc.Blocks.never_full_armDM src compiled input s call ⟨a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ p hp (noBig_of a.2.1 p hp), a.2⟩⟩

/-- the former statement, with the assumption `NoCap` -/
theorem nano_theorem_dm_noCap (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        ((compileNano (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect Proven.Top.armDM startState call compiled.code input) ∧
          (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.armDM startState call out finishState)) :=
  let ⟨S, hS⟩ := nano_theorem_dm V src o pre envPre h
  ⟨S, fun compiled input s call a => hS compiled input s call ⟨a.1, a.2.2⟩⟩

#print axioms nano_theorem_dm

/-! ## Runs that stop (the companions of the headline; generic: Main/CleanStop.lean) -/

/-- **the memory stop on DeepMind ARM** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −12,
output length 0, and only the work block changed -/
theorem nano_stop_memory_dm (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.armDM.State) (call : Call)
    (h : (compileNano (SrcC.mk src) = some compiled) ∧
      (StartCorrect Proven.Top.armDM startState call compiled.code input) ∧ (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code) ∧
      (call.workLength < memoryNeeded compiled input)) :
    ∃ finishState, StopsWith Proven.Top.armDM oomFlag startState call finishState :=
  nano_stop_memory Proven.Top.armDM (fun s call code _ => LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable s call code) compileNano Proven.Apc.Blocks.C_outcome_native_release_armDM
    src compiled input startState call h

/-- **the stop at a large number on DeepMind ARM** (`Joint.nano_stop_big`): a `Nat` reaches 2^64 on this input: the run returns with status −75,
output length 0, and only the work block changed -/
theorem nano_stop_big_dm (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.armDM.State) (call : Call)
    (h : (compileNano (SrcC.mk src) = some compiled) ∧ (¬ NoBig src input) ∧
      (StartCorrect Proven.Top.armDM startState call compiled.code input) ∧ (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    (UsesNat src = true) ∧ (∃ finishState, StopsWith Proven.Top.armDM bigStatus startState call finishState) :=
  nano_stop_big Proven.Top.armDM (fun s call code _ => LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable s call code) compileNano Proven.Apc.Blocks.C_outcome_native_release_armDM
    src compiled input startState call h

/-- **every run on DeepMind ARM** (`Joint.nano_outcome_nf`): a clean stop with status −12 (too little work memory) or −75 (a `Nat` reaches 2^64), or the
output main denotes: in the output block if it fits, else a clean stop with status −34 -/
theorem nano_outcome_dm (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        ((compileNano (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.armDM startState call compiled.code input) ∧ (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith Proven.Top.armDM oomFlag startState call finishState)) ∨
        ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (∃ finishState, StopsWith Proven.Top.armDM bigStatus startState call finishState)) ∨
        (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ call.workLength / 8) ∧
          (((call.outputLength < out.length) ∧ (∃ finishState, StopsWith Proven.Top.armDM roomStatus startState call finishState)) ∨
            ((out.length ≤ call.outputLength) ∧ (∃ finishState, EndsWith Proven.Top.armDM startState call out finishState)))) :=
  nano_outcome_nf V Proven.Top.armDM (fun s call code _ => LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable s call code) compileNano Proven.Apc.Blocks.C_outcome_native_release_armDM Proven.Apc.Blocks.never_full_armDM src o pre envPre h

/-- **the right answer or a visible stop on DeepMind ARM** (`Joint.nano_outcome_full_nf`): every correctly started run ends with the output main denotes,
or stops cleanly, with status −34 if that output is longer than its block, with status −75 if a `Nat` reaches 2^64, else with status −12 -/
theorem nano_outcome_full_dm (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.armDM.State) (call : Call),
        ((compileNano (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.armDM startState call compiled.code input) ∧ (LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable startState call compiled.code)) →
        ∃ finishState,
          (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ call.outputLength) ∧ (EndsWith Proven.Top.armDM startState call out finishState)) ∨
          (∃ out : List UInt8, (S.MainDenotes input out) ∧ (call.outputLength < out.length) ∧ (StopsWith Proven.Top.armDM roomStatus startState call finishState)) ∨
          ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (StopsWith Proven.Top.armDM bigStatus startState call finishState)) ∨
          (StopsWith Proven.Top.armDM oomFlag startState call finishState) :=
  nano_outcome_full_nf V Proven.Top.armDM (fun s call code _ => LoaderMaps Proven.Top.ArmDMExecutable Proven.Top.ArmDMWritable s call code) compileNano Proven.Apc.Blocks.C_outcome_native_release_armDM Proven.Apc.Blocks.never_full_armDM src o pre envPre h

#print axioms nano_stop_memory_dm
#print axioms nano_outcome_dm
#print axioms nano_outcome_full_dm

end JointCloseDM
