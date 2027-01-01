/- JointCloseX86: `Joint.nano_theorem_loaded` on Kraken's x86-64 model (AeneasVerif/kraken @ 0ed346cb, MIT), through the
PROPOSED Spec file Testing/x86/Spec/X86/Kraken.lean (`Proven.Top.x86K`, `X86Executable`, `X86Writable`; kept outside
Spec/ until the owner approves it). Built only by Main/lakefile-x86.toml. The back-end proof is
`X86K.C_correct_release_x86K` (Testing/x86/X86K/XRelease.lean). -/
import Joint
import CleanStop
import X86K.XRelease

namespace JointCloseX86
open ConLeche SetTheory Bridge Bridge.Real ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc Joint
universe w

/-- **the headline theorem on Kraken x86-64** (`Joint.nano_theorem_loaded` with `compileNanoX86` on `x86K`).  There is no assumption that no list is full: with enough work memory
none is (`never_full_x86K`) -/
theorem nano_theorem_x86 (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
        ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧
          (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.x86K startState call out finishState)) := by
  obtain ⟨S, hS⟩ := nano_theorem_loaded V Proven.Top.x86K Proven.Top.X86Executable Proven.Top.X86Writable X86K.compileNanoX86
    X86K.C_correct_release_x86K src o pre h
  exact ⟨S, fun compiled input s call a => hS compiled input s call ⟨a.1, fun p hp => X86K.never_full_x86K src compiled input s call ⟨a.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ p hp (noBig_of a.2.1 p hp), a.2⟩⟩

/-- the former statement, with the assumption `NoCap` -/
theorem nano_theorem_x86_noCap (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
        ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧
          (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.x86K startState call out finishState)) :=
  let ⟨S, hS⟩ := nano_theorem_x86 V src o pre h
  ⟨S, fun compiled input s call a => hS compiled input s call ⟨a.1, a.2.2⟩⟩

#print axioms nano_theorem_x86

/-! ## Runs that stop (the companions of the headline; generic: Main/CleanStop.lean) -/

/-- **the memory stop on Kraken x86-64** (`Joint.nano_stop_memory`): too little work memory: the run returns with status −12,
output length 0, and only the work block changed -/
theorem nano_stop_memory_x86 (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.x86K.State) (call : Call)
    (h : (X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧
      (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
      (call.workLength < memoryNeeded compiled input)) :
    ∃ finishState, StopsWith Proven.Top.x86K oomFlag startState call finishState :=
  nano_stop_memory Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K
    src compiled input startState call h

/-- **the stop at a large number on Kraken x86-64** (`Joint.nano_stop_big`): a `Nat` reaches 2^64 on this input: the run returns with status −75,
output length 0, and only the work block changed -/
theorem nano_stop_big_x86 (src : List UInt8) (compiled : CompiledA) (input : List UInt8)
    (startState : Proven.Top.x86K.State) (call : Call)
    (h : (X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧ (¬ NoBig src input) ∧
      (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code) ∧
      (memoryNeeded compiled input ≤ call.workLength)) :
    (UsesNat src = true) ∧ (∃ finishState, StopsWith Proven.Top.x86K bigStatus startState call finishState) :=
  nano_stop_big Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K
    src compiled input startState call h

/-- **every run on Kraken x86-64** (`Joint.nano_outcome_nf`): a clean stop with status −12 (too little work memory) or −75 (a `Nat` reaches 2^64), or the
output main denotes: in the output block if it fits, else a clean stop with status −34 -/
theorem nano_outcome_x86 (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
        ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith Proven.Top.x86K oomFlag startState call finishState)) ∨
        ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (∃ finishState, StopsWith Proven.Top.x86K bigStatus startState call finishState)) ∨
        (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.workLength / 8) ∧
          (((call.outputLength < out.length) ∧ (∃ finishState, StopsWith Proven.Top.x86K roomStatus startState call finishState)) ∨
            ((out.length ≤ call.outputLength) ∧ (∃ finishState, EndsWith Proven.Top.x86K startState call out finishState)))) :=
  nano_outcome_nf V Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K X86K.never_full_x86K src o pre h

/-- **the right answer or a visible stop on Kraken x86-64** (`Joint.nano_outcome_full_nf`): every correctly started run ends with the output main denotes,
or stops cleanly, with status −34 if that output is longer than its block, with status −75 if a `Nat` reaches 2^64, else with status −12 -/
theorem nano_outcome_full_x86 (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.x86K.State) (call : Call),
        ((X86K.compileNanoX86 (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.x86K startState call compiled.code input) ∧ (LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable startState call compiled.code)) →
        ∃ finishState,
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (out.length ≤ call.outputLength) ∧ (EndsWith Proven.Top.x86K startState call out finishState)) ∨
          (∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧ (call.outputLength < out.length) ∧ (StopsWith Proven.Top.x86K roomStatus startState call finishState)) ∨
          ((UsesNat src = true) ∧ (¬ NoBig src input) ∧ (StopsWith Proven.Top.x86K bigStatus startState call finishState)) ∨
          (StopsWith Proven.Top.x86K oomFlag startState call finishState) :=
  nano_outcome_full_nf V Proven.Top.x86K (fun s call code _ => LoaderMaps Proven.Top.X86Executable Proven.Top.X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K X86K.never_full_x86K src o pre h

#print axioms nano_stop_memory_x86
#print axioms nano_stop_big_x86
#print axioms nano_outcome_x86
#print axioms nano_outcome_full_x86

end JointCloseX86
