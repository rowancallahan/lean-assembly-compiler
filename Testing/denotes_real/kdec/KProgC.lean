import Bridge.Gen.KProg
import Nano.Expr.CExpr
/- the program-only conjuncts of GenOkF by the kernel on the compiler's own Expr table oC (341 defs) -/
open ExprSpec Bridge.Gen
set_option maxRecDepth 1000000
theorem prog_C : progOnlyB 100000 100000 oC = true := by decide +kernel
#print axioms prog_C
