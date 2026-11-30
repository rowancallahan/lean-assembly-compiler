/- Bridge.Gen.DemoFrag: the program half of `GenOkF` (`progOkB`, `sigFlatB`) by KERNEL reduction, for a fragment
program (calls, lets, UInt64 `+ *`, `[]`). -/
import Bridge.Gen.Frag

namespace Bridge.Gen
open ExprSpec

/-- `def g (a : UInt64) : UInt64 := a * a + 1`, `def m (x : List UInt8) : List UInt8 := let y := g 3; let z := y * 2 + g y; []` -/
def oFrag1 : List (String × X × X) :=
  let U := X.c "UInt64" []
  let LU8 := X.app (.c "List" [0]) (.c "UInt8" [])
  let lit (k : Nat) : X := apps (.c "OfNat.ofNat" [0]) [U, .nat k, .app (.c "UInt64.instOfNat" []) (.nat k)]
  [("g", .pi U U, .lam U (binX 1 (binX 3 (.bv 0) (.bv 0)) (lit 1))),
   ("m", .pi LU8 LU8, .lam LU8 (.lt true U (.app (.c "g" []) (lit 3))
      (.lt true U (binX 1 (binX 3 (.bv 0) (lit 2)) (.app (.c "g" []) (.bv 0)))
        (.app (.c "List.nil" [0]) (.c "UInt8" [])))))]

theorem progOk_frag1 : progOkB 1000 oFrag1 = true := by decide +kernel
theorem sigFlat_frag1 : GenMain.sigFlatB oFrag1 = true := by decide +kernel

end Bridge.Gen
