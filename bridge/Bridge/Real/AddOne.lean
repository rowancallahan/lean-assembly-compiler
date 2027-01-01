/- Bridge.Real.AddOne: growth step 3a, against REAL con-leche.

Program: `def f (x : Nat) : Nat := x + 1`, now through its REAL emitted body: the stream holds
  `e1 : ∀ x : Nat, f x = x + 1`   (pp.all: `@HAdd.hAdd.{0,0,0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) x
                                      (@OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))`)
  `e2 : ∀ x : Nat, x + 1 = Nat.succ x`,   `e3 : outParam.{2} Type = Type`   (all `rfl` in Lean)
and the defs the body mentions (HAdd.hAdd, instHAdd, instAddNat, OfNat.ofNat, instOfNatNat, outParam) by their
declared types.  This is the first step that needs level bookkeeping (finding (a)): `HAdd`, `Add`, `OfNat`, `Nat`
are read inside level-polymorphic heads at induced assignments; `CvalParams` (model_exists') relates them
(`const_agree`).  The inductives `HAdd`/`Add`/`OfNat` need NO typing of their own: their `find?` comes out of
the denotation of the defs' stored types. -/
import Bridge.Real.Tiny
import Bridge.Real.Spine

namespace Bridge.Real.AddOne
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Tiny

universe w
variable {V : Type w} [SetTheory V]

def nm (s : String) : Name := .str .anonymous s
def nm2 (a b : String) : Name := .str (.str .anonymous a) b
def lu : Name := nm "u"
def lv : Name := nm "v"
def lw : Name := nm "w"
def li : Name := nm "u_1"
def pu : Level := .param lu
def pi1 : Level := .param li
def pv : Level := .param lv
def pw : Level := .param lw
def L1 : Level := .succ .zero
def L2 : Level := .succ L1
def L3 : Level := .succ L2

abbrev piV (Ts : List Expr) (B : Expr) : Expr := piN Ts B
def apps (f : Expr) : List Expr → Expr
  | [] => f
  | a :: as => apps (.app f a) as

def hAddN : Name := nm2 "HAdd" "hAdd"
def hAddC : Name := nm "HAdd"
def instHAddN : Name := nm "instHAdd"
def addC : Name := nm "Add"
def instAddNatN : Name := nm "instAddNat"
def ofNatN : Name := nm2 "OfNat" "ofNat"
def ofNatC : Name := nm "OfNat"
def instOfNatNatN : Name := nm "instOfNatNat"
def outParamN : Name := nm "outParam"

/-! declared types, as (binder domains, body) -/
def hAddTs : List Expr := [.sort (.succ pu), .sort (.succ pv),
  .app (.const outParamN [.succ (.succ pw)]) (.sort (.succ pw)),
  apps (.const hAddC [pu, pv, pw]) [.bvar 2, .bvar 1, .bvar 0], .bvar 3, .bvar 3]
def instHAddTs : List Expr := [.sort (.succ pi1), .app (.const addC [pi1]) (.bvar 0)]
def instHAddB : Expr := apps (.const hAddC [pi1, pi1, pi1]) [.bvar 1, .bvar 1, .bvar 1]
def instAddNatB : Expr := .app (.const addC [.zero]) natC
def ofNatTs : List Expr := [.sort (.succ pu), natC, apps (.const ofNatC [pu]) [.bvar 1, .bvar 0]]
def instOfNatNatB : Expr := apps (.const ofNatC [.zero]) [natC, .bvar 0]

/-! the emitted terms -/
def instE : Expr := apps (.const instHAddN [.zero]) [natC, .const instAddNatN []]
def oneE : Expr := apps (.const ofNatN [.zero]) [natC, .lit (.natVal 1), .app (.const instOfNatNatN []) (.lit (.natVal 1))]
def plus (e : Expr) : Expr := apps (.const hAddN [.zero, .zero, .zero]) [natC, natC, natC, instE, e, oneE]

def e1B (fN : Name) : Expr := eqE L1 natC (.app (.const fN []) (.bvar 0)) (plus (.bvar 0))
def e2B : Expr := eqE L1 natC (plus (.bvar 0)) (.app succC (.bvar 0))
def e3B : Expr := eqE L3 (.sort L2) (.app (.const outParamN [L2]) (.sort L1)) (.sort L1)

/-- The records the accepted stream must hold (declared exactly so). -/
structure Recs (ds : Array Declaration) (fN e1 e2 e3 : Name) : Prop where
  f : ∃ v h, Declaration.defnDecl ⟨fN, [], piV [natC] natC⟩ v h ∈ ds
  hAdd : ∃ v h, Declaration.defnDecl ⟨hAddN, [lu, lv, lw], piV hAddTs (.bvar 3)⟩ v h ∈ ds
  instHAdd : ∃ v h, Declaration.defnDecl ⟨instHAddN, [li], piV instHAddTs instHAddB⟩ v h ∈ ds
  instAddNat : ∃ v h, Declaration.defnDecl ⟨instAddNatN, [], piV [] instAddNatB⟩ v h ∈ ds
  ofNat : ∃ v h, Declaration.defnDecl ⟨ofNatN, [lu], piV ofNatTs (.bvar 2)⟩ v h ∈ ds
  instOfNatNat : ∃ v h, Declaration.defnDecl ⟨instOfNatNatN, [], piV [natC] instOfNatNatB⟩ v h ∈ ds
  outParam : ∃ v h, Declaration.defnDecl ⟨outParamN, [lu], piV [.sort pu] (.sort pu)⟩ v h ∈ ds
  e1 : ∃ v, Declaration.thmDecl ⟨e1, [], piV [natC] (e1B fN)⟩ v ∈ ds
  e2 : ∃ v, Declaration.thmDecl ⟨e2, [], piV [natC] e2B⟩ v ∈ ds
  e3 : ∃ v, Declaration.thmDecl ⟨e3, [], piV [] e3B⟩ v ∈ ds

/-- pointwise denotation of an argument list -/
inductive DenL {env : Env} (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) : List Expr → List V → Prop
  | nil : DenL M φ ρ [] []
  | cons {a as v vs} : Denotes M.cval env φ ρ a v → DenL M φ ρ as vs → DenL M φ ρ (a :: as) (v :: vs)

theorem den_apps {env : Env} {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} :
    ∀ {f : Expr} {F : V} {as : List Expr} {vs : List V}, Denotes M.cval env φ ρ f F →
      DenL M φ ρ as vs → Denotes M.cval env φ ρ (apps f as) (appN F vs)
  | _, _, [], [], hf, .nil => hf
  | f, F, a :: _, v :: _, hf, .cons ha hr => den_apps (f := .app f a) (F := app F v) (.app hf ha) hr

end Bridge.Real.AddOne
