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

def boolX : X := .c "Bool" []

/-- the type of `e` in `ctx`; `heads n` is the declared type of program def / prim `n` -/
def inferX (heads : String → Option X) : List X → X → Option X
  | ctx, .bv i => ctx[i]?
  | ctx, .lt _ t _ b => inferX heads (t :: ctx) b
  | _, .nat _ => some (.c "Nat" [])
  | _, e =>
    match spine e with
    | (.c "OfNat.ofNat" _, [T, _, _]) => some T
    | (.c n _, [_, _, T, _, _, _]) =>
      if ["HAdd.hAdd", "HSub.hSub", "HMul.hMul", "HDiv.hDiv", "HMod.hMod", "HAnd.hAnd", "HOr.hOr", "HXor.hXor",
          "HShiftLeft.hShiftLeft", "HShiftRight.hShiftRight"].contains n then some T
      else do let t ← heads n; dropPi 6 t
    | (.c "ite" _, [T, _, _, _, _]) => some T
    | (.c "cond" _, [T, _, _, _]) => some T
    | (.c "Prod.mk" _, [A, B, _, _]) => some (.app (.app (.c "Prod" [0, 0]) A) B)
    | (.c "Prod.fst" _, [A, _, _]) => some A
    | (.c "Prod.snd" _, [_, B, _]) => some B
    | (.c "Prod.casesOn" _, [_, _, .lam _ R, _, _]) => some R
    | (.c "Nat.casesOn" _, [.lam _ R, _, _, _]) => some R
    | (.c "List.nil" _, [T]) => some (.app (.c "List" [0]) T)
    | (.c "Decidable.decide" _, [_, _]) => some boolX
    | (.c n [], as) => do let t ← heads n; dropPi as.length t
    | _ => none

end Bridge.Gen
