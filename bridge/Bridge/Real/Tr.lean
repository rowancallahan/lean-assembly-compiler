/- Bridge.Real.Tr: nano's emitted Expr fragment `X` (Nano/Expr/ExprSpec.lean) → con-leche's `Expr`.
A structural map: dotted names to hierarchical names, level numerals to `succ^k zero`, binders with the parser's
placeholder datum `.never` (data binders: regime 1), a `let` to the β-redex con-leche's `Denotes` reads, `nat k`
to a literal. -/
import ConLeche.MainTheorem
import Nano.Expr.ExprSpec

namespace Bridge.Real
open ConLeche

/-- `"A.b.c"` ↦ `A.b.c` -/
def splitDots : List Char → List Char → List String
  | acc, [] => [String.ofList acc.reverse]
  | acc, '.' :: cs => String.ofList acc.reverse :: splitDots [] cs
  | acc, c :: cs => splitDots (c :: acc) cs

/-- the first component of a name (`""` for the anonymous name) -/
def rootStr : Name → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str p _ => rootStr p
  | .num p _ => rootStr p

/-- one name component: a component `0` under the root `_private` is numeric (`Name.num _ 0`), as in Lean's private
names `_private.<Module>.0.<name>` (Lean 4.35.0-rc3 elaborates UInt64 `==` through
`_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`); every other component is a string.  So only names
under `_private` change, and no nano identifier, fragment or prelude name is under `_private`. -/
def trComp (n : Name) (p : String) : Name :=
  if p = "0" ∧ rootStr n = "_private" then .num n 0 else .str n p

def trName (s : String) : Name :=
  (splitDots [] s.toList).foldl trComp .anonymous

def trLevel : Nat → Level
  | 0 => .zero
  | k + 1 => .succ (trLevel k)

def tr : ExprSpec.X → Expr
  | .bv i => .bvar i
  | .c n ls => .const (trName n) (ls.map trLevel)
  | .app f a => .app (tr f) (tr a)
  | .lam t b => .lam (tr t) (tr b) ⟨.never⟩
  | .pi t b => .forallE (tr t) (tr b) ⟨.never⟩
  | .lt _ t v b => .app (.lam (tr t) (tr b) ⟨.never⟩) (tr v)
  | .nat k => .lit (.natVal k)

end Bridge.Real
