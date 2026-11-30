/- Bridge.Close.PCases (CLOSE-B): **typing of `Prod.casesOn` applications** from its stored type, at a constructor
argument. The stored type is known only up to binder data. Its two function-typed binder domains (`motive`,
`mk`) are shown to be in regime 1 by `regime_of_two`: the motive's codomain `Sort 1` has the two members ∅ and
unit, and for `mk` a witness motive with values in `univ 0` is used. -/
import Bridge.Close.Inst

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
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

theorem rm_fa {e t b : Expr} (h : e.resetMeta = .forallE t b ⟨.never⟩) :
    ∃ t' b' m, e = .forallE t' b' m ∧ t'.resetMeta = t ∧ b'.resetMeta = b := by
  cases e <;> simp only [Expr.resetMeta, reduceCtorEq] at h
  case forallE t' b' m =>
    obtain ⟨h1, h2, -⟩ := Expr.forallE.inj h
    exact ⟨t', b', m, rfl, h1, h2⟩

theorem bf_sort (u : Level) : BF (.sort u) := trivial
theorem bf_prodE (i j : Nat) : BF (prodE i j) := ⟨⟨trivial, trivial⟩, trivial⟩
theorem bf_mkE : BF mkE := ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩
theorem bf_pcKB : BF pcKB := ⟨trivial, bf_mkE⟩

/-- **`Prod.casesOn` is typed at a constructor-shaped point** (set level) -/
theorem pcases_typed (M : Model V env) {c : ConstantInfo} (hf : env.find? (nm2 "Prod" "casesOn") = some c)
    (hrm : c.toConstantVal.type.resetMeta = pcasesTyD) (ψ : LevelParam → Nat) (hu1 : ψ (nm "u_1") = 1)
    (ρ : BVarIdx → V) {A B PAB Mv p F a b : V} (MK : V → V → V)
    (hA : A ∈ˢ univ (ψ (nm "u") + 1)) (hB : B ∈ˢ univ (ψ (nm "v") + 1))
    (hP2 : Denotes M.cval env ψ (push B (push A ρ)) (prodE 1 0) PAB)
    (hP3 : ∀ W, Denotes M.cval env ψ (push W (push B (push A ρ))) (prodE 2 1) PAB)
    (hMK : ∀ W q, ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ B →
      Denotes M.cval env ψ (push y (push x (push q (push W (push B (push A ρ)))))) mkE (MK x y))
    (hMKm : ∀ x, x ∈ˢ A → ∀ y, y ∈ˢ B → MK x y ∈ˢ PAB)
    (ha : a ∈ˢ A) (hb : b ∈ˢ B) (hp : p ∈ˢ PAB)
    (hMv : Mv ∈ˢ piR 1 PAB (fun _ => univ 1))
    (hF : F ∈ˢ piR 1 A (fun x => piR 1 B (fun y => app Mv (MK x y)))) :
    app (app (app (app (app (M.cval (nm2 "Prod" "casesOn") ψ) A) B) Mv) p) F ∈ˢ app Mv p := by
  obtain ⟨T, dT, hm⟩ := const_mem M hf ψ ρ
  -- the stored telescope, up to binder data
  obtain ⟨tα, r1, m1, e1, htα, hr1⟩ := rm_fa hrm
  obtain ⟨tβ, r2, m2, e2, htβ, hr2⟩ := rm_fa hr1
  obtain ⟨tm, r3, m3, e3, htm, hr3⟩ := rm_fa hr2
  obtain ⟨tt, r4, m4, e4, htt, hr4⟩ := rm_fa hr3
  obtain ⟨tk, bd, m5, e5, htk, hbd⟩ := rm_fa hr4
  obtain ⟨tmd, tms, m31, e31, htmd, htms⟩ := rm_fa htm
  obtain ⟨k1, kr, m41, e41, hk1, hkr⟩ := rm_fa htk
  obtain ⟨k2, kb, m42, e42, hk2, hkb⟩ := rm_fa hkr
  obtain rfl := (bf_sort _).inv htα
  obtain rfl := (bf_sort _).inv htβ
  obtain rfl := (bf_prodE 1 0).inv htmd
  obtain rfl := (bf_sort _).inv htms
  obtain rfl := (bf_prodE 2 1).inv htt
  obtain rfl := (show BF (.bvar 3) from trivial).inv hk1
  obtain rfl := (show BF (.bvar 3) from trivial).inv hk2
  obtain rfl := bf_pcKB.inv hkb
  obtain rfl := (show BF pcBody from ⟨trivial, trivial⟩).inv hbd
  rw [e1] at dT
  subst e2 e3 e4 e5 e31 e41 e42
  have dα : Denotes M.cval env ψ ρ (.sort (.succ pu)) (univ (ψ (nm "u") + 1)) := by
    have := Denotes.sort (cval := M.cval) (env := env) (φ := ψ) (ρ := ρ) (u := .succ pu); simpa [Level.eval, pu] using this
  obtain ⟨Q1, d1, m1'⟩ := mem_app dT hm dα hA
  have dβ : Denotes M.cval env ψ (push A ρ) (.sort (.succ pv)) (univ (ψ (nm "v") + 1)) := by
    have := Denotes.sort (cval := M.cval) (env := env) (φ := ψ) (ρ := push A ρ) (u := .succ pv); simpa [Level.eval, pv] using this
  obtain ⟨Q2, d2, m2'⟩ := mem_app d1 m1' dβ hB
  -- the motive's domain is in regime 1
  obtain ⟨Am, Bm, dAm, hBm, -, rfl⟩ := Bridge.pi_inv d2
  obtain ⟨PA, Bs, dPA, hBs, -, eAm⟩ := Bridge.pi_inv dAm
  obtain rfl := Denotes_functional hP2 dPA
  have hs1 : ∀ x, x ∈ˢ PAB → Bs x = univ 1 := fun x hx => by
    rw [Denotes_functional (hBs x hx) .sort]; simp [Level.eval, pu1, hu1]
  have hr3 : regime ψ m31.pw ≠ 0 :=
    regime_of_two dAm dPA hp (hBs p hp) (by rw [hs1 p hp]; exact empty_mem_univ 1)
      (by rw [hs1 p hp]; exact unitSet_mem_univ 1) empty_ne_unit
  have eAm' : Am = piR 1 PAB (fun _ => univ 1) := by
    rw [eAm, regime_one hr3]; exact piR_congr (fun x hx => hs1 x hx)
  have hMv' : Mv ∈ˢ Am := eAm' ▸ hMv
  -- the mk binder's domain is in regime 1: a witness motive with values in `univ 0`
  let Mw : V := lamR 1 PAB (fun _ => univ 0)
  have hMw : Mw ∈ˢ Am := eAm' ▸ lamR_mem (fun _ _ => univ_mem_univ 0)
  have dw := hBm Mw hMw
  obtain ⟨At, Bt, dAt, hBt, -, -⟩ := Bridge.pi_inv dw
  obtain rfl := Denotes_functional dAt (hP3 Mw)
  obtain ⟨Ak, Bk, dAk, -, -, -⟩ := Bridge.pi_inv (hBt p hp)
  obtain ⟨A1, B1, dA1, hB1, -, eAk⟩ := Bridge.pi_inv dAk
  have eA1 : A1 = A := by have := Denotes_functional dA1 .bvar; simpa [push] using this
  subst eA1
  obtain ⟨A2, B2, dA2, hB2, -, eB1⟩ := Bridge.pi_inv (hB1 a ha)
  have eA2 : A2 = B := by have := Denotes_functional dA2 .bvar; simpa [push] using this
  subst eA2
  have dkb : ∀ W q x, x ∈ˢ A1 → ∀ y, y ∈ˢ A2 →
      Denotes M.cval env ψ (push y (push x (push q (push W (push A2 (push A1 ρ)))))) pcKB (app W (MK x y)) :=
    fun W q x hx y hy => .app .bvar (hMK W q x hx y hy)
  have hB2v : B2 b = univ 0 := by
    rw [Denotes_functional (hB2 b hb) (dkb Mw p a ha b hb)]
    exact app_lamR_pos Nat.one_ne_zero (hMKm a ha b hb)
  have hr42 : regime ψ m42.pw ≠ 0 :=
    regime_of_two (hB1 a ha) dA2 hb (hB2 b hb) (by rw [hB2v]; exact empty_mem_univ 0)
      (by rw [hB2v]; exact unitSet_mem_univ 0) empty_ne_unit
  have hB2w : ∀ y, y ∈ˢ A2 → B2 y = univ 0 := fun y hy => by
    rw [Denotes_functional (hB2 y hy) (dkb Mw p a ha y hy)]
    exact app_lamR_pos Nat.one_ne_zero (hMKm a ha y hy)
  have eB1' : B1 a = piR 1 A2 (fun _ => univ 0) := by
    rw [eB1, regime_one hr42]; exact piR_congr hB2w
  have hr41 : regime ψ m41.pw ≠ 0 :=
    regime_of_two dAk dA1 ha (hB1 a ha) (y₁ := lamR 1 A2 (fun _ => empty)) (y₂ := lamR 1 A2 (fun _ => unitSet))
      (by rw [eB1']; exact lamR_mem (fun _ _ => empty_mem_univ 0))
      (by rw [eB1']; exact lamR_mem (fun _ _ => unitSet_mem_univ 0))
      (graph_ne hb empty_ne_unit)
  -- the walk at our values
  obtain ⟨Q3, d3, m3'⟩ := mem_app d2 m2' dAm hMv'
  obtain ⟨Q4, d4, m4'⟩ := mem_app d3 m3' (hP3 Mv) hp
  obtain ⟨Ak', -, dAk', -, -, -⟩ := Bridge.pi_inv d4
  obtain ⟨A1', B1', dA1', hB1', -, eAk'⟩ := Bridge.pi_inv dAk'
  have eA1' : A1' = A1 := by have := Denotes_functional dA1' .bvar; simpa [push] using this
  subst eA1'
  have eB1'' : ∀ x, x ∈ˢ A1' → B1' x = piR 1 A2 (fun y => app Mv (MK x y)) := by
    intro x hx
    obtain ⟨A2', B2', dA2', hB2', -, eB⟩ := Bridge.pi_inv (hB1' x hx)
    have eA2' : A2' = A2 := by have := Denotes_functional dA2' .bvar; simpa [push] using this
    subst eA2'
    rw [eB, regime_one hr42]
    exact piR_congr fun y hy => Denotes_functional (hB2' y hy) (dkb Mv p x hx y hy)
  have hF' : F ∈ˢ Ak' := by
    rw [eAk', regime_one hr41, piR_congr eB1'']; exact hF
  obtain ⟨Q5, d5, m5'⟩ := mem_app d4 m4' dAk' hF'
  have eQ5 : Q5 = app Mv p := by have := Denotes_functional d5 (.app .bvar .bvar); simpa [push] using this
  rw [← eQ5]; exact m5'

end Bridge.Close
