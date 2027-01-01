/- TRIAL: a program's theorem on the real ARM machine model. `nano.correct_loaded` (ProofGen.lean) speaks of every machine whose loader maps the memory blocks
and every correct compiler; here the machine is DeepMind's AArch64 model (`armDM`) and the compiler is nano with its ARM back end (`compileNano`).
Nothing new is proved: both theorems below are applications. `../join.sh` puts a program into them. -/
import Blocks.ArmDMRelease
import NatFinal
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace Trial

/-- **the code nano makes from the text `src` computes Lean's `f`, on ARM** -/
theorem on_arm {src : List UInt8} {f : List UInt8 → List UInt8} (h : CodeComputesLoaded src f)
    (code : CompiledA) (input : List UInt8) (start : armDM.State) (call : Call)
    (compiled : compileNano (SrcC.mk src) = some code)
    (started : StartCorrect armDM start call code.code input)
    (loaded : LoaderMaps ArmDMExecutable ArmDMWritable start call code.code)
    (memory : memoryNeeded code input ≤ call.workLength)
    (capacity : NoCap src input)
    (numbers : UsesNat src = true → NoBig src input)
    (fits : (f input).length ≤ call.outputLength) :
    ∃ finish, Finishes armDM start call (f input) finish :=
  h armDM ArmDMExecutable ArmDMWritable compileNano Proven.Apc.Blocks.C_correct_native_release_armDM code input start call
    ⟨compiled, capacity, numbers, started, loaded, memory, fits⟩

/-- **the right answer or a visible stop, on ARM** (programs with `Nat` / `Int`) -/
theorem on_arm_or_stops {src : List UInt8} {f : List UInt8 → List UInt8} (h : NatTrial.RightOrStops src f)
    (code : CompiledA) (input : List UInt8) (start : armDM.State) (call : Call)
    (compiled : compileNano (SrcC.mk src) = some code)
    (started : StartCorrect armDM start call code.code input)
    (loaded : LoaderMaps ArmDMExecutable ArmDMWritable start call code.code) :
    ((call.workLength < memoryNeeded code input) ∧ (∃ finish, StopsWith armDM oomFlag start call finish)) ∨
    ((¬ NoBig src input) ∧ (∃ finish, StopsWith armDM bigStatus start call finish)) ∨
    ((¬ NoCap src input) ∧ (∃ finish, StopsWith armDM capStatus start call finish)) ∨
    (((f input).length ≤ call.workLength / 8) ∧
      (((call.outputLength < (f input).length) ∧ (∃ finish, StopsWith armDM roomStatus start call finish)) ∨
        (((f input).length ≤ call.outputLength) ∧ (∃ finish, EndsWith armDM start call (f input) finish)))) :=
  h armDM (fun s call code _ => LoaderMaps ArmDMExecutable ArmDMWritable s call code) compileNano Proven.Apc.Blocks.C_outcome_native_release_armDM code input start call
    ⟨compiled, started, loaded⟩
end Trial
