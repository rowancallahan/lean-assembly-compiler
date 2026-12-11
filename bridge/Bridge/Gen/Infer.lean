/- Bridge.Gen.Infer: the (closed, simple) type of an emitted `X` term, for the aux defs' declared types.
UNTRUSTED: a wrong type makes con-leche reject the export. Per-head rules for the polymorphic library heads `emit`
produces; program defs and prims from their declared Π types. `ctx` is innermost first (index = de Bruijn). -/
import Nano.Expr.ExprSpec

namespace Bridge.Gen
open ExprSpec

/-- head and arguments of an application spine -/
def spine : X → X × List X
  | .app f a => let (h, as) := spine f; (h, as ++ [a])
  | e => (e, [])

/-- drop `k` leading Π binders of a closed non-dependent type -/
def dropPi : Nat → X → Option X
  | 0, t => some t
  | k + 1, .pi _ b => dropPi k b
  | _, _ => none

/-- the Π telescope of a closed non-dependent type: (domains outermost first, result) -/
def piTele : X → List X × X
  | .pi t b => let (ts, r) := piTele b; (t :: ts, r)
  | t => ([], t)

end Bridge.Gen
