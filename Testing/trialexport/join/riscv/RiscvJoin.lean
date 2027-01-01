/- TRIAL: a program's theorem on the real RISC-V machine model. `nano.correct` (ProofGen.lean) speaks of every machine and every correct compiler; here the
machine is Sail's RISC-V model (`Proven.Top.riscv`) and the compiler is nano (`NanoMain.compileC`, correct by `NanoMain.C_correctLO`).
Nothing new is proved: both theorems below are applications. `join.sh` puts a program into them. -/
import Nano.Main.RvTop
import NatFinal
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace Trial

/-- **the code nano makes from the text `src` computes Lean's `f`, on RISC-V** -/
theorem on_riscv {src : List UInt8} {f : List UInt8 → List UInt8} (h : CodeComputes src f)
    (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk src) = some code)
    (started : StartCorrect riscv start call code.code input)
    (memory : memoryNeeded code input ≤ call.workLength)
    (capacity : NoCap src input)
    (numbers : UsesNat src = true → NoBig src input)
    (fits : (f input).length ≤ call.outputLength) :
    ∃ finish, Finishes riscv start call (f input) finish :=
  h riscv compileC C_correctLO code input start call ⟨compiled, capacity, numbers, started, memory, fits⟩

/-- **the right answer or a visible stop, on RISC-V** (programs with `Nat` / `Int`): too little work memory and a stop with -12; or the capacity is
reached and a stop with -105; or `f input` is longer than the output block and a stop with -34; or exactly `f input` -/
theorem on_riscv_or_stops {src : List UInt8} {f : List UInt8 → List UInt8} (h : NatTrial.RightOrStops src f)
    (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk src) = some code)
    (started : StartCorrect riscv start call code.code input) :
    ((call.workLength < memoryNeeded code input) ∧ (∃ finish, StopsWith riscv oomFlag start call finish)) ∨
    ((¬ NoBig src input) ∧ (∃ finish, StopsWith riscv bigStatus start call finish)) ∨
    ((¬ NoCap src input) ∧ (∃ finish, StopsWith riscv capStatus start call finish)) ∨
    (((f input).length ≤ call.workLength / 8) ∧
      (((call.outputLength < (f input).length) ∧ (∃ finish, StopsWith riscv roomStatus start call finish)) ∨
        (((f input).length ≤ call.outputLength) ∧ (∃ finish, EndsWith riscv start call (f input) finish)))) :=
  h riscv (fun _ _ _ _ => True) compileC C_outcomeO code input start call ⟨compiled, started, trivial⟩
end Trial
