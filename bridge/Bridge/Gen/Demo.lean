/- Bridge.Gen.Demo: the program half of the generator check (`GenOkP`) by KERNEL reduction, for two growth-step
programs (arith: `put [] (rd x 0 * 3 + 7)`; loop: `lp` + `m`, the Nat.rec translation). -/
import Bridge.Gen.Prog
import Bridge.Gen.Check
import Bridge.Real.NanoA
import Bridge.Real.NanoF

namespace Bridge.Gen

def progOk (o : List (String × ExprSpec.X × ExprSpec.X)) : Bool :=
  match genProg liftId o with
  | some (d, e) => GenOkP 100 (d.map Defn.head) (e.map Eqn.thm)
  | none => false

theorem progOk_arith : progOk Real.NanoA.oA = true := by decide +kernel
theorem progOk_loop : progOk Real.NanoF.oF = true := by decide +kernel

end Bridge.Gen
