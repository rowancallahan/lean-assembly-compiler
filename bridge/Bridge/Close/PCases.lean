/- Bridge.Close.PCases: **typing and computing `Prod.casesOn`** in a model, read off its stored type and the stored `pcases_mk`. -/
import Bridge.Close.PreludeX
import Bridge.Real.EngineLam

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

def pu1 : Level := .param (nm "u_1")
def pu : Level := .param (nm "u")
def pv : Level := .param (nm "v")
def prodE (i j : Nat) : Expr := .app (.app (.const (nm "Prod") [pu, pv]) (.bvar i)) (.bvar j)
def mkE : Expr := Engine.apps (.const (nm2 "Prod" "mk") [pu, pv]) [.bvar 5, .bvar 4, .bvar 1, .bvar 0]
def pcKB : Expr := .app (.bvar 3) mkE
def pcTk : Expr := pi (.bvar 3) (pi (.bvar 3) pcKB)
def pcTm : Expr := pi (prodE 1 0) (.sort pu1)
def pcBody : Expr := .app (.bvar 2) (.bvar 1)
/-- `Prod.casesOn.{u_1,u,v} : ∀ (α : Type u) (β : Type v) (motive : α × β → Sort u_1) (t : α × β)
  (mk : ∀ a b, motive (a, b)), motive t`, as the prelude stream declares it -/
def pcasesTyD : Expr :=
  pi (.sort (.succ pu)) (pi (.sort (.succ pv)) (pi pcTm (pi (prodE 2 1) (pi pcTk pcBody))))

theorem den_sort1 {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {u : Level} {k : Nat} (h : Level.eval φ u = k)
    (ρ : BVarIdx → V) : Denotes cval env φ ρ (.sort u) (univ k) := h ▸ .sort

/-- **`Prod.casesOn` is typed** (set level), read off its stored type -/
theorem pcases_typed (M : Model V env) {c : ConstantInfo} (hf : env.find? (nm2 "Prod" "casesOn") = some c)
    (hty : c.toConstantVal.type = pcasesTyD) (ψ : LevelParam → Nat) (hu1 : ψ (nm "u_1") = 1)
    (ρ : BVarIdx → V) {A B PAB Mv p F : V} (MK : V → V → V)
    (hA : A ∈ˢ univ (ψ (nm "u") + 1)) (hB : B ∈ˢ univ (ψ (nm "v") + 1))
    (hP2 : Denotes M.cval env ψ (push B (push A ρ)) (prodE 1 0) PAB)
    (hP3 : ∀ W, Denotes M.cval env ψ (push W (push B (push A ρ))) (prodE 2 1) PAB)
    (hMK : ∀ W q, ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ B →
      Denotes M.cval env ψ (push y (push x (push q (push W (push B (push A ρ)))))) mkE (MK x y))
    (hp : p ∈ˢ PAB) (hMv : Mv ∈ˢ piS PAB (fun _ => univ 1))
    (hF : F ∈ˢ piS A (fun x => piS B (fun y => app Mv (MK x y)))) :
    app (app (app (app (app (M.cval (nm2 "Prod" "casesOn") ψ) A) B) Mv) p) F ∈ˢ app Mv p := by
  obtain ⟨T, dT, hm⟩ := const_mem M hf ψ ρ
  rw [hty] at dT
  obtain ⟨Q1, d1, m1⟩ := mem_app dT hm (den_sort1 rfl _) hA
  obtain ⟨Q2, d2, m2⟩ := mem_app d1 m1 (den_sort1 rfl _) hB
  obtain ⟨Q3, d3, m3⟩ := mem_app d2 m2 (.pi hP2 fun _ _ => den_sort1 (u := pu1) hu1 _) hMv
  obtain ⟨Q4, d4, m4⟩ := mem_app d3 m3 (hP3 Mv) hp
  obtain ⟨Q5, d5, m5⟩ := mem_app (A := piS A fun x => piS B fun y => app Mv (MK x y)) d4 m4
    (.pi .bvar fun x hx => .pi .bvar fun y hy => .app .bvar (hMK Mv p x hx y hy)) hF
  exact Denotes_functional d5 (.app .bvar .bvar) ▸ m5

end Bridge.Close

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)
variable {V : Type w} [SetTheory V] {env : Env}

/-- **ι for `Prod.casesOn`** from the stored `pcases_mk` (set level) -/
theorem pcases_iota (M : Model V env) {c : ConstantInfo} (hf : env.find? (nm "pcases_mk") = some c)
    (hty : c.toConstantVal.type = pcasesMkStmt) (φ : LevelParam → Nat) (ρ : BVarIdx → V)
    {A B PAB Mv F a b Cs E : V} (MK : V → V → V)
    (hA : A ∈ˢ univ 1) (hB : B ∈ˢ univ 1)
    (hP2 : Denotes M.cval env φ (push B (push A ρ)) (prodT (.bvar 1) (.bvar 0)) PAB)
    (hMKf : ∀ W x, x ∈ˢ A → ∀ y, y ∈ˢ B →
      Denotes M.cval env φ (push y (push x (push W (push B (push A ρ))))) (mkT (.bvar 4) (.bvar 3) (.bvar 1) (.bvar 0)) (MK x y))
    (hMKm : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ B → MK x y ∈ˢ PAB)
    (ha : a ∈ˢ A) (hb : b ∈ˢ B)
    (hMv : Mv ∈ˢ piS PAB (fun _ => univ 1))
    (hF : F ∈ˢ piS A (fun x => piS B (fun y => app Mv (MK x y))))
    (hMK6 : Denotes M.cval env φ (push b (push a (push F (push Mv (push B (push A ρ))))))
      (mkT (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)) (MK a b))
    (hCs : ∀ ρ', Denotes M.cval env φ ρ' (.const (nm2 "Prod" "casesOn") [L1, .zero, .zero]) Cs)
    (hE : ∀ ρ', Denotes M.cval env φ ρ' (.const (nm "Eq") [L1]) E)
    (hlhs : app (app (app (app (app Cs A) B) Mv) (MK a b)) F ∈ˢ app Mv (MK a b)) :
    app (app (app (app (app Cs A) B) Mv) (MK a b)) F = app (app F a) b := by
  obtain ⟨T, dT, hm⟩ := const_mem M hf φ ρ
  rw [hty] at dT
  obtain ⟨Q1, d1, m1⟩ := mem_app dT hm (den_sort1 rfl _) hA
  obtain ⟨Q2, d2, m2⟩ := mem_app d1 m1 (den_sort1 rfl _) hB
  obtain ⟨Q3, d3, m3⟩ := mem_app d2 m2 (.pi hP2 fun _ _ => den_sort1 rfl _) hMv
  obtain ⟨Q4, d4, m4⟩ := mem_app (A := piS A fun x => piS B fun y => app Mv (MK x y)) d3 m3
    (.pi .bvar fun x hx => .pi .bvar fun y hy => .app .bvar (hMKf Mv x hx y hy)) hF
  obtain ⟨Q5, d5, m5⟩ := mem_app (A := A) d4 m4 .bvar ha
  obtain ⟨Q6, d6, m6⟩ := mem_app (A := B) d5 m5 .bvar hb
  -- the body: an inhabited equation
  have hSu : app Mv (MK a b) ∈ˢ univ (Level.eval φ L1) := app_mem_piV hMv (hMKm a ha b hb)
  have hrhs : app (app F a) b ∈ˢ app Mv (MK a b) :=
    app_mem_piV (B := fun y => app Mv (MK a y)) (app_mem_piV (B := fun x => piS B fun y => app Mv (MK x y)) hF ha) hb
  have deq : Denotes M.cval env φ (push b (push a (push F (push Mv (push B (push A ρ))))))
      (eqT L1 (.app (.bvar 3) (mkT (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)))
        (pcasesT (.bvar 5) (.bvar 4) (.bvar 3) (mkT (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)) (.bvar 2))
        (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))
      (app (app (app E (app Mv (MK a b))) (app (app (app (app (app Cs A) B) Mv) (MK a b)) F)) (app (app F a) b)) :=
    .app (.app (.app (hE _) (.app .bvar hMK6)) (.app (.app (.app (.app (.app (hCs _) .bvar) .bvar) .bvar) hMK6) .bvar))
      (.app (.app .bvar .bvar) .bvar)
  rw [Denotes_functional d6 deq, M.eq_equality L1 φ ρ E _ _ _ (hE ρ) hSu hlhs hrhs] at m6
  exact eq_of_mem_eqv m6

end Bridge.Close
