/- Bridge.Gen.Gen: the generator's records, from X-level defs and stored equations (DENOTES_GENERAL §3, §5.2).
* a def `(n, ty, val)` ↦ `defnDecl n [] (tr ty) (tr val)` (the ORIGINAL value for program defs; `lamX ctx body` for
  aux defs);
* an equation `(n, ctx, res, lhs, rhs)` ↦ `thmDecl n [] (∀ ctx, lhs = rhs)` with value `fun ctx => Eq.refl lhs`
  (con-leche checks the δβι(η) step), and the `Thm` the engine reads (`Thm.stmt` is exactly the record's type).
`gen` is pure; `GenOk` (Check.lean) compares its output with the parsed stream. -/
import Bridge.Real.Conv
import Bridge.Real.Tr
import Bridge.Gen.Infer

namespace Bridge.Gen
open ConLeche ExprSpec Bridge.Real Bridge.Real.Engine

structure Defn where
  name : String
  ty : X
  val : X
  deriving BEq, Repr

/-- a stored equation `∀ ctx, lhs = rhs` at result type `res`; `ctx` outermost first -/
structure Eqn where
  name : String
  ctx : List X
  res : X
  lhs : X
  rhs : X
  deriving BEq, Repr

def eqNameE : Name := .str (.str .anonymous "Eq") "refl"

def lamV : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => .lam t (lamV ts b) ⟨.never⟩

/-- the universe of a value type as the engine infers it: `Prod.{0,0} A B : Sort (max 1 1)` (the instantiated
declared sort of `Prod`), every other value type `Sort 1` -/
def tyLevel : X → Level
  | .app (.app (.c "Prod" _) _) _ => .max (.succ .zero) (.succ .zero)
  | _ => .succ .zero

/-- the engine's view of an equation; its statement is the stored record's type -/
def Eqn.thm (q : Eqn) : Thm :=
  ⟨trName q.name, q.ctx.map tr, tyLevel q.res, tr q.res, tr q.lhs, tr q.rhs⟩

/-- the proof term `fun ctx => @Eq.refl.{u} res lhs` -/
def Eqn.proof (q : Eqn) : Expr :=
  lamV (q.ctx.map tr) (apps (.const eqNameE [tyLevel q.res]) [tr q.res, tr q.lhs])

def Defn.decl (d : Defn) (h : Nat) : Declaration :=
  .defnDecl ⟨trName d.name, [], tr d.ty⟩ (tr d.val) (.regular h)

def Eqn.decl (q : Eqn) : Declaration := .thmDecl ⟨trName q.name, [], q.thm.stmt⟩ q.proof

/-- the declarations, in dependency order: defs (in the given order, each after what it uses) then equations.
Heights: `base + position` (a hint only). -/
def gen (base : Nat) (defs : List Defn) (eqns : List Eqn) : List Declaration :=
  (defs.zipIdx.map fun (d, i) => d.decl (base + i)) ++ eqns.map Eqn.decl

/-- the engine head of a def with a closed non-dependent Π type -/
def Defn.head (d : Defn) : Name × Head :=
  let (ts, r) := piTele d.ty
  (trName d.name, ⟨[], ts.map tr, tr r⟩)

/-- the application `n (bv (k-1)) … (bv 0)` of a def to its context -/
def appCtx (n : String) (k : Nat) : X :=
  (List.range k).foldl (fun f i => .app f (.bv (k - 1 - i))) (.c n [])

end Bridge.Gen
