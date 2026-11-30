/- Bridge.Close.Typed (CLOSE-B): the extension step for a definition whose closed value the bridge's own engine
types (`HasTy`, sound by `Engine.sound`). No checker run.

This is the generated-declaration kind "aux def" (`k := λ Ts. rhs` with a λ-free `rhs`, typed through
`HasTy.lam`) and any other def that `HasTy` types at its stored type. The extension is δ-faithful: in the new
model, the stored value denotes the new constant's `cval`. -/
import Bridge.Close.Stores
import Bridge.Real.Scope

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V] {env : Env}

theorem extend_typed {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) (c : ConstantInfo)
    (hfresh : env.find? c.name = none) (hnp : ∀ tbl, c ≠ .projInfo tbl)
    (hF : c.name ≠ falseName) (hE : c.name ≠ eqName) (v : Expr)
    (hv : HasTy tab eqs [] v c.toConstantVal.type)
    (hw : EngineLam.wfk 0 v = true) (hwT : EngineLam.wfk 0 c.toConstantVal.type = true) :
    ∃ M' : Model V (ext env c), (∀ n, n ≠ c.name → M'.cval n = M.cval n) ∧
      ∀ φ ρ, Denotes M'.cval (ext env c) φ ρ v (M'.cval c.name φ) := by
  let ρ0 : BVarIdx → V := fun _ => empty
  have hs : ∀ φ, ∃ X A, Denotes M.cval env φ ρ0 v X ∧ Denotes M.cval env φ ρ0 c.toConstantVal.type A ∧ X ∈ˢ A :=
    fun φ => sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := ρ0) (fun _ _ h => by simp at h) hv
  let X : (LevelParam → Nat) → V := fun φ => Classical.choose (hs φ)
  have hX : ∀ φ, ∃ A, Denotes M.cval env φ ρ0 v (X φ) ∧ Denotes M.cval env φ ρ0 c.toConstantVal.type A ∧
      X φ ∈ˢ A := fun φ => Classical.choose_spec (hs φ)
  obtain ⟨M', h1, h2, h3⟩ := Model.extend_defn M c hfresh hnp hF hE X v
    (fun φ ρ => (hX φ).elim fun _ h => EngineLam.den_move hw (fun i hi => absurd hi (Nat.not_lt_zero i)) h.1)
    (fun φ ρ => (hX φ).elim fun A h =>
      ⟨A, EngineLam.den_move hwT (fun i hi => absurd hi (Nat.not_lt_zero i)) h.2.1, h.2.2⟩)
  exact ⟨M', h2, h3⟩

end Bridge.Close
