/- Multiply / divide for the middle layer.  `Spec/Code.lean`'s `Op` is the
owner's held-out spec and stays as it is; these operations live on the compiler side only.  In the tree the only
user is `Nano/Base/Riscv/Steps/GenMul.lean` (the M-extension step lemmas); the other users (`BLang`, `IR`, `Wide`,
the optimiser) are compiler #1 (Testing/notes/ARCHIVE.md).  Pure Lean (core only). -/

namespace Proven.Mach

/-- multiply / divide (the RISC-V M extension; compiler side only: `Spec`'s `Op` is unchanged).  The meaning is the
hardware's: `divu` by zero gives all ones (Lean's `/` gives `0`, so front ends guard it), `remu` by zero gives the
dividend (= Lean's `%`).  `div` / `rem` are the signed ones: quotient rounded toward zero
(`Int.tdiv`, by zero all ones, `-2^63 / -1` wraps to `-2^63`), remainder with the sign of the dividend
(`Int.tmod`, by zero the dividend); Lean's `Int` `/` and `%` (`Int.ediv` / `Int.emod`) are built from them by
the front ends. -/
inductive MOp where | mul | divu | remu | div | rem
  deriving DecidableEq, Repr

def MOp.eval : MOp → BitVec 64 → BitVec 64 → BitVec 64
  | .mul, a, b => a * b
  | .divu, a, b => if b = 0 then BitVec.allOnes 64 else a / b
  | .remu, a, b => a % b
  | .div, a, b => if b = 0 then BitVec.allOnes 64 else BitVec.ofInt 64 (a.toInt.tdiv b.toInt)
  | .rem, a, b => BitVec.ofInt 64 (a.toInt.tmod b.toInt)

end Proven.Mach
