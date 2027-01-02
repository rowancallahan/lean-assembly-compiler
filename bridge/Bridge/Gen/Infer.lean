/- Bridge.Gen.Infer: `spine`, `dropPi`, `piTele` (`piTele` is used by `Gen.lean` and `Prog.lean`), and `inferX`: the
(closed, simple) type of an emitted `X` term, with per-head rules for the polymorphic library heads `emit` produces and
program defs and prims from their declared Π types; `ctx` is innermost first. `inferX` has no user outside this file. -/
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
