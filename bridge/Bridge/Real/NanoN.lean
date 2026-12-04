/- Bridge.Real.NanoN: growth step `len` (a prelude op recursing over the input), nano side.
Source `srcN` = "def m (x : List UInt8) : List UInt8 :=\n  put [] (len x)\n"; `ev_mainN`: `Ev` gives `[outN inp]`,
`outN inp = inp.length.toUInt64.toUInt8`. -/
import Bridge.Real.NanoC

namespace Bridge.Real.NanoN
open ExprSpec Bridge.Real.NanoTiny Bridge.Real.NanoR Bridge.Real.NanoL Bridge.Real.NanoA

def lenX : X := apps (.c "len" []) [.bv 0]
def bodyNX : X := apps (.c "put" []) [nilX, lenX]
def oN : List (String × X × X) := [("m", .pi LU8 LU8, .lam LU8 bodyNX)]

def outN (inp : List UInt8) : UInt8 := inp.length.toUInt64.toUInt8


theorem outN_toNat (inp : List UInt8) : (outN inp).toNat = inp.length % 256 := by
  unfold outN; simp

end Bridge.Real.NanoN
