/- Bridge.Real.LamDemo: option (4) on a real export.  `Testing/denotes_real/TinyLam.lean` stores
`g_eq : ∀ x : Nat, g x = (fun y : Nat => Nat.succ y) x` and `ne12 : succ zero = succ (succ zero) → False`;
con-leche accepts it.  `lam_regime_g`: whatever binder data the checker stored on that λ, it is read in
regime 1 at every level assignment (so it denotes the graph of `succ`).  From `Model.mem` of `g_eq` alone, via
`LamRegime.lam_regime_ne`; `ne12` tells the two body values apart. -/
import Bridge.Real.LamRegime
import Bridge.Real.Tiny
import Bridge.Real.AddOne
import Bridge.Transfer

namespace Bridge.Real.LamDemo
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Tiny Bridge.Real.LamRegime
open Bridge.Real.AddOne (nm L1)

universe w
variable {V : Type w} [SetTheory V]

def nv : BinderMeta := ⟨.never⟩
def zC : Expr := .const natZeroName []
def lamB : Expr := .app succC (.bvar 0)
def gEqB (m₁ : BinderMeta) : Expr :=
  eqE L1 natC (.app (.const (nm "g") []) (.bvar 0)) (.app (.lam natC lamB m₁) (.bvar 0))
def gEqTy : Expr := .forallE natC (gEqB nv) nv
def neA : Expr := eqE L1 natC (.app succC zC) (.app succC (.app succC zC))
def neTy : Expr := .forallE neA (.const falseName []) nv





end Bridge.Real.LamDemo
