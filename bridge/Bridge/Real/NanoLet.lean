/- Bridge.Real.NanoLet: growth step `let`, nano side.
Source `srcT` = "def m (x : List UInt8) : List UInt8 := let y := rd x 0; put [] (y * 3 + y)\n"; emitted `oT`
(a literal, not re-checked here: its `#eval` file CheckNano.lean is removed, Testing/notes/ARCHIVE.md): the body is nano's `.lt` (a `let`) over the `rd`.  `ev_mainT`: on input `inp`, `Ev` gives
`[outT inp]`, `outT inp = (y * 3 + y).toUInt8` with `y = (inp.getD 0 0).toUInt64`. -/
import Bridge.Real.NanoA

namespace Bridge.Real.NanoLet
open ExprSpec Bridge.Real.NanoTiny Bridge.Real.NanoR Bridge.Real.NanoL Bridge.Real.NanoA

def mulT : X := apps (.c "HMul.hMul" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instMulX, .bv 0, litUX 3]
def addT : X := apps (.c "HAdd.hAdd" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instAddX, mulT, .bv 0]
def inT : X := apps (.c "put" []) [nilX, addT]
def bodyT : X := .lt true ExprSpec.U rdX inT
def oT : List (String × X × X) := [("m", .pi LU8 LU8, .lam LU8 bodyT)]

def outT (inp : List UInt8) : UInt8 := ((inp.getD 0 0).toUInt64 * 3 + (inp.getD 0 0).toUInt64).toUInt8




theorem outT_toNat (inp : List UInt8) : (outT inp).toNat = ((inp.getD 0 0).toNat * 3 + (inp.getD 0 0).toNat) % 256 := by
  unfold outT
  generalize inp.getD 0 0 = b
  have hb := b.toNat_lt
  simp

end Bridge.Real.NanoLet
