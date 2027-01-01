/- TRIAL: a program's theorem on the real x86-64 machine model. `nano.correct_loaded` (ProofGen.lean) speaks of every machine whose loader maps the memory blocks
and every correct compiler; here the machine is Kraken's x86-64 model (`x86K`) and the compiler is nano with its x86-64 back end (`X86K.compileNanoX86`).
Nothing new is proved: both theorems below are applications. `../join.sh` puts a program into them. -/
import X86K.XRelease
import NatFinal
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace Trial

/-- **the code nano makes from the text `src` computes Lean's `f`, on x86-64** -/
theorem on_x86 {src : List UInt8} {f : List UInt8 → List UInt8} (h : CodeComputesLoaded src f)
    (code : CompiledA) (input : List UInt8) (start : x86K.State) (call : Call)
    (compiled : X86K.compileNanoX86 (SrcC.mk src) = some code)
    (started : StartCorrect x86K start call code.code input)
    (loaded : LoaderMaps X86Executable X86Writable start call code.code)
    (memory : memoryNeeded code input ≤ call.workLength)
    (capacity : NoCap src input)
    (numbers : UsesNat src = true → NoBig src input)
    (fits : (f input).length ≤ call.outputLength) :
    ∃ finish, Finishes x86K start call (f input) finish :=
  h x86K X86Executable X86Writable X86K.compileNanoX86 X86K.C_correct_release_x86K code input start call
    ⟨compiled, capacity, numbers, started, loaded, memory, fits⟩

/-- **the right answer or a visible stop, on x86-64** (programs with `Nat` / `Int`) -/
theorem on_x86_or_stops {src : List UInt8} {f : List UInt8 → List UInt8} (h : NatTrial.RightOrStops src f)
    (code : CompiledA) (input : List UInt8) (start : x86K.State) (call : Call)
    (compiled : X86K.compileNanoX86 (SrcC.mk src) = some code)
    (started : StartCorrect x86K start call code.code input)
    (loaded : LoaderMaps X86Executable X86Writable start call code.code) :
    ((call.workLength < memoryNeeded code input) ∧ (∃ finish, StopsWith x86K oomFlag start call finish)) ∨
    ((¬ NoBig src input) ∧ (∃ finish, StopsWith x86K bigStatus start call finish)) ∨
    ((¬ NoCap src input) ∧ (∃ finish, StopsWith x86K capStatus start call finish)) ∨
    (((f input).length ≤ call.workLength / 8) ∧
      (((call.outputLength < (f input).length) ∧ (∃ finish, StopsWith x86K roomStatus start call finish)) ∨
        (((f input).length ≤ call.outputLength) ∧ (∃ finish, EndsWith x86K start call (f input) finish)))) :=
  h x86K (fun s call code _ => LoaderMaps X86Executable X86Writable s call code) X86K.compileNanoX86 X86K.C_outcome_release_x86K code input start call
    ⟨compiled, started, loaded⟩
end Trial
