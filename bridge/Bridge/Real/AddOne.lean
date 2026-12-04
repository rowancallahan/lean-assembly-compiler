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
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Tiny Bridge.ModelExists2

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

def nev (Ts : List Expr) : List BinderMeta := Ts.map fun _ => ⟨.never⟩
/-- a declared telescope as the parser leaves it (binder data `.never`) -/
def piV (Ts : List Expr) (B : Expr) : Expr := piN (Ts.zip (nev Ts)) B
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

/-! ## generic wrappers -/
theorem teleX_tele {env : Env} {M : Model V env} {φ : LevelParam → Nat} :
    ∀ {ρ ρ' : BVarIdx → V} {Ts : List Expr} {xs : List V} (ms : List BinderMeta), ms.length = Ts.length →
      TeleX M φ ρ Ts xs ρ' → Tele M φ ρ (Ts.zip ms) ρ'
  | _, _, [], [], [], _, .nil => .nil
  | _, _, _ :: _, _ :: _, _ :: _, hl, .cons hA hx ht => .cons hA hx (teleX_tele _ (by simpa using hl) ht)

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Stores ds env)
include acc

theorem dspine {n : Name} {ps : List LevelParam} {Ts : List Expr} {B : Expr}
    (h : ∃ v hh, Declaration.defnDecl ⟨n, ps, piV Ts B⟩ v hh ∈ ds) (hT : ∀ T ∈ Ts, BF T) (hB : BF B)
    (M : Model V env) (ψ : LevelParam → Nat) (ρ ρ' : BVarIdx → V) (xs : List V)
    (ht : TeleX M ψ ρ Ts xs ρ') : ∃ Bv, Denotes M.cval env ψ ρ' B Bv ∧ appN (M.cval n ψ) xs ∈ˢ Bv := by
  obtain ⟨v, hh, hm⟩ := h
  exact stored_spine V acc hm rfl Ts (nev Ts) B (by simp [nev]) rfl hT hB M ψ ρ ρ' xs ht

theorem dden {n : Name} {ps : List LevelParam} {Ts : List Expr} {B : Expr}
    (h : ∃ v hh, Declaration.defnDecl ⟨n, ps, piV Ts B⟩ v hh ∈ ds) (hT : ∀ T ∈ Ts, BF T) (hB : BF B)
    (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (us : List Level) (hus : us.length = ps.length) :
    Denotes M.cval env φ ρ (.const n us) (M.cval n (Level.substFn φ ps us)) := by
  obtain ⟨v, hh, hm⟩ := h
  exact stored_den V acc hm rfl Ts (nev Ts) B (by simp [nev]) rfl hT hB M φ ρ us hus

/-- transfer from a theorem record, by its declared type -/
theorem ttransfer {n : Name} {Ts : List Expr} {u : Level} {S a b : Expr}
    (h : ∃ v, Declaration.thmDecl ⟨n, [], piV Ts (eqE u S a b)⟩ v ∈ ds) (hT : ∀ T ∈ Ts, BF T)
    (hS : BF S) (ha : BF a) (hb : BF b)
    (M : Model V env) (φ : LevelParam → Nat) (ρ ρ' : BVarIdx → V) (xs : List V) (ht : TeleX M φ ρ Ts xs ρ')
    {Sv av bv : V} (dS : Denotes M.cval env φ ρ' S Sv) (da : Denotes M.cval env φ ρ' a av)
    (db : Denotes M.cval env φ ρ' b bv) (hSu : Sv ∈ˢ univ (Level.eval φ u)) (hav : av ∈ˢ Sv) (hbv : bv ∈ˢ Sv) :
    av = bv := by
  obtain ⟨v, hm⟩ := h
  obtain ⟨c, ms', hf, -, hl', hty⟩ := stored_teleS acc hm rfl Ts (nev Ts) (eqE u S a b) (by simp [nev]) rfl hT
    (by simp [eqE, BF, hS, ha, hb])
  exact transferN M hf hty φ ρ (teleX_tele ms' hl' ht) dS da db hSu hav hbv
end

/-- pointwise denotation of an argument list -/
inductive DenL {env : Env} (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) : List Expr → List V → Prop
  | nil : DenL M φ ρ [] []
  | cons {a as v vs} : Denotes M.cval env φ ρ a v → DenL M φ ρ as vs → DenL M φ ρ (a :: as) (v :: vs)

theorem den_apps {env : Env} {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} :
    ∀ {f : Expr} {F : V} {as : List Expr} {vs : List V}, Denotes M.cval env φ ρ f F →
      DenL M φ ρ as vs → Denotes M.cval env φ ρ (apps f as) (appN F vs)
  | _, _, [], [], hf, .nil => hf
  | f, F, a :: _, v :: _, hf, .cons ha hr => den_apps (f := .app f a) (F := app F v) (.app hf ha) hr

/-! ## the step -/

section
variable {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
  (acc : Stores ds env) (hnat : natLitSupported env = true)
  {fN e1 e2 e3 : Name} (R : Recs ds fN e1 e2 e3) (M : Model V env) (hP : CvalParams M)
include acc hnat R hP


end

end Bridge.Real.AddOne
