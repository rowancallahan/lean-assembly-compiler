/- Bridge.Real.NanoC: growth step `calls`, nano side.
Source `srcC` = "def f (a : UInt64) : UInt64 :=\n  a + 1\ndef m (x : List UInt8) : List UInt8 :=\n  put [] (f (rd x 0) * 2)\n";
emitted `oC` (a literal, not re-checked here: its `#eval` file CheckNano.lean is removed, Testing/notes/ARCHIVE.md).  `ev_mainC`: `Ev` gives `[outC inp]`,
`outC inp = (((inp.getD 0 0).toUInt64 + 1) * 2).toUInt8` — through nano's `call` rule into `f`'s emitted body. -/
import Bridge.Real.NanoA

namespace Bridge.Real.NanoC
open ExprSpec Bridge.Real.NanoTiny Bridge.Real.NanoR Bridge.Real.NanoL Bridge.Real.NanoA

def fBodyX : X := apps (.c "HAdd.hAdd" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instAddX, .bv 0, litUX 1]
def callX : X := apps (.c "NanoTest.f" []) [rdX]
def mulCX : X := apps (.c "HMul.hMul" [0, 0, 0]) [ExprSpec.U, ExprSpec.U, ExprSpec.U, instMulX, callX, litUX 2]
def bodyCX : X := apps (.c "put" []) [nilX, mulCX]
def oC : List (String × X × X) :=
  [("NanoTest.f", .pi ExprSpec.U ExprSpec.U, .lam ExprSpec.U fBodyX), ("m", .pi LU8 LU8, .lam LU8 bodyCX)]

def outC (inp : List UInt8) : UInt8 := (((inp.getD 0 0).toUInt64 + 1) * 2).toUInt8


theorem outC_toNat (inp : List UInt8) : (outC inp).toNat = ((inp.getD 0 0).toNat + 1) * 2 % 256 := by
  unfold outC
  generalize inp.getD 0 0 = b
  have hb := b.toNat_lt
  simp

end Bridge.Real.NanoC
