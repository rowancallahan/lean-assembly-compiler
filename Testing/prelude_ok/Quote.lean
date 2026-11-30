import ConLeche.Frontend.Prepare
import ConLeche.Frontend.Prelude
import ConLeche.Frontend.ExportC
import ConLeche.Kernel.NatOpPins
import ConLeche.Kernel.CheckDecl
import ConLeche.Kernel.TypeChecker
import Lean
/-! PRELUDE-OK spike: quote con-leche data as closed Lean terms. -/
open Lean
namespace Q
deriving instance ToExpr for ConLeche.Name
deriving instance ToExpr for ConLeche.Level
instance : ToExpr ConLeche.PropWhen where
  toTypeExpr := mkConst ``ConLeche.PropWhen
  toExpr pw := match pw.toList? with
    | none => mkConst ``ConLeche.PropWhen.never
    | some ps => mkApp (mkConst ``ConLeche.PropWhen.ifAllZero) (toExpr ps)
deriving instance ToExpr for ConLeche.BinderMeta
deriving instance ToExpr for ConLeche.Literal
deriving instance ToExpr for ConLeche.Expr
deriving instance ToExpr for ConLeche.ConstantVal
deriving instance ToExpr for ConLeche.RecRuleFire
deriving instance ToExpr for ConLeche.RecRule
deriving instance ToExpr for ConLeche.ReducibilityHint
deriving instance ToExpr for ConLeche.BasisKind
deriving instance ToExpr for ConLeche.IndCaps
deriving instance ToExpr for ConLeche.ProjTable
deriving instance ToExpr for ConLeche.ConstantInfo
deriving instance ToExpr for ConLeche.QuotKind
deriving instance ToExpr for ConLeche.Declaration
end Q
