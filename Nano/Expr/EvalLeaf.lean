/- Nano/Expr/EvalLeaf: first lemmas of eval_emit (EXPR.md §6 step 2): the evaluator on the emitter's leaf shapes. -/
import Nano.Expr.Eval
namespace ExprSpec

/-- a UInt64 literal evaluates to its word -/
theorem eval_lit_uw (P : Prog) (f : Nat) (env : List V) (v : UInt64) :
    evalX P (f + 1) env (lit .uw v.toNat) = some (.w v) := by
  simp [lit, apps, U, evalX, spine]


end ExprSpec
