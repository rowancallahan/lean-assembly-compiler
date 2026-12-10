/- Nano/Expr/CExprTop: EMPTY module (no declaration).  The facts about C's own Expr are in other files:
`C_expr` (Nano/Expr/CExpr.lean): `mC a` is the big-step meaning of the Expr nano emits for C's `m`;
`C_lean_all` (Nano/Expr/CLean.lean, kernel-checked): that Expr equals Lean's elaborated Expr of C on every def;
`self_expr_loaded` (Nano/Expr/SelfSrc.lean): `C_expr` joined with a machine's `CompileCorrectLoaded` theorem. -/
import Nano.Main.SelfC
import Nano.Expr.CExpr
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec ExprSpec LeanRV64D

end NanoMain
