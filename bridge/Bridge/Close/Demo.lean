/- Bridge.Close.Demo (CLOSE-B): `auxStepB` holds on the real generator's aux equations of `oFrag1` (DemoFrag).
Checked by a failing-on-false `#eval`, i.e. compiled evaluation. This is the same status as `GenOkF`, which is `#eval`'d. Kernel
`decide` was stuck at the old content-hash names (now position names `kname d i`; the check is still an `#eval`). So for these records every premise of `aux_stepB` except the
model's own is computed, and adding them needs no checker run. -/
import Bridge.Close.StepB
import Bridge.Gen.DemoFrag

namespace Bridge.Close
open Bridge.Gen Bridge.GenNorm

/-- every aux equation (`k.<h>.eq`) of `o` passes `auxStepB` -/
def auxAllB (K kf : Nat) (o : List (String × ExprSpec.X × ExprSpec.X)) : Bool :=
  (allEqs kf o).all fun t => match auxName? t.n with
    | some k => auxStepB (fragTab (progHeadsF kf o)) fragEqs K t k
    | none => true

-- `oFrag1` has two let-aux equations; both pass
#eval show IO Unit from do
  unless ((allEqs 1000 oFrag1).filter fun t => (auxName? t.n).isSome).length == 2 do
    throw (IO.userError "oFrag1: expected 2 aux equations")
  unless auxAllB 40 1000 oFrag1 do throw (IO.userError "auxAllB 40 1000 oFrag1 = false")

end Bridge.Close
