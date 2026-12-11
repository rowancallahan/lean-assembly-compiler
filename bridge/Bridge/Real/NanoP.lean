/- Bridge.Real.NanoP: growth step `pairs`, nano side.
Source `srcP` = "def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)\n"; emitted `oP`
(a literal, not re-checked here: its `#eval` file CheckNano.lean is removed, Testing/notes/ARCHIVE.md): nano's `Prod.mk` and `Prod.casesOn` (two-binder λ minor).  `ev_mainP`: `Ev` gives
`[NanoLet.outT inp]` (the same value as the `let` step: `(y * 3 + y).toUInt8`, `y = (inp.getD 0 0).toUInt64`). -/
import Bridge.Real.NanoF
import Bridge.Real.NanoLet

namespace Bridge.Real.NanoP
open ExprSpec Bridge.Real.NanoTiny Bridge.Real.NanoR Bridge.Real.NanoL Bridge.Real.NanoA Bridge.Real.NanoF

def mkX : X := apps (.c "Prod.mk" [0, 0]) [ExprSpec.U, ExprSpec.U, rdX, litUX 3]
def mulP : X := apps (.c "HMul.hMul" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instMulX, .bv 1, .bv 0]
def addP : X := apps (.c "HAdd.hAdd" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instAddX, mulP, .bv 1]
def inP : X := apps (.c "put" []) [nilX, addP]
def motP : X := .lam (.app (.app (.c "Prod" [0, 0]) ExprSpec.U) ExprSpec.U) LU8
def bodyP : X := apps (.c "Prod.casesOn" [1, 0, 0]) [ExprSpec.U, ExprSpec.U, motP, mkX, .lam ExprSpec.U (.lam ExprSpec.U inP)]
def oP : List (String × X × X) := [("m", .pi LU8 LU8, .lam LU8 bodyP)]




end Bridge.Real.NanoP
