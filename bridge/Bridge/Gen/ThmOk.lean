/- Bridge.Gen.ThmOk: assembling `Thm.ok` from eventual inference facts, and one fuel for a whole list. -/
import Bridge.Gen.InferN
import Bridge.Gen.Frag

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine

section
variable {tab : Tab} {eqs : List (Expr × Expr)}

/-- `tyOk` at every large fuel -/
def TyE (tab : Tab) (eqs : List (Expr × Expr)) (Γ : List Expr) (e S : Expr) : Prop :=
  ∃ K0, ∀ K, K0 ≤ K → tyOk tab eqs Γ K e S = true

theorem tyE_of {Γ : List Expr} {e T S : Expr} (h : Inf tab eqs Γ e T) (hT : (T == S || eqs.contains (T, S)) = true) :
    TyE tab eqs Γ e S := by
  obtain ⟨K0, hK⟩ := h
  exact ⟨K0, fun K hk => by unfold tyOk; rw [hK K hk]; exact hT⟩

theorem tyE_exact {Γ : List Expr} {e S : Expr} (h : Inf tab eqs Γ e S) : TyE tab eqs Γ e S :=
  tyE_of h (by simp)

/-- `Thm.ok` at every large fuel, from its parts -/
theorem thmOk_of {t : Thm} (h1 : t.Ts.all (sc 0) = true) (h2 : sc 0 t.S = true) (h3 : sc t.Ts.length t.lhs = true)
    (h4 : sc t.Ts.length t.rhs = true) (hS : TyE tab eqs t.Ts.reverse t.S (.sort t.u))
    (hl : TyE tab eqs t.Ts.reverse t.lhs t.S) (hr : TyE tab eqs t.Ts.reverse t.rhs t.S) :
    ∃ K0, ∀ K, K0 ≤ K → t.ok tab eqs K = true := by
  obtain ⟨a, ha⟩ := hS; obtain ⟨b, hb⟩ := hl; obtain ⟨c, hc⟩ := hr
  refine ⟨a + b + c, fun K hK => ?_⟩
  simp only [Thm.ok, h1, h2, h3, h4, ha K (by omega), hb K (by omega), hc K (by omega), Bool.and_self]
end

/-- one fuel for a whole list of eventually-true facts -/
theorem uniformK {α : Type} {P : Nat → α → Prop} :
    ∀ (l : List α), (∀ x ∈ l, ∃ K0, ∀ K, K0 ≤ K → P K x) → ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ l, P K x
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | x :: l, h => by
    obtain ⟨K1, h1⟩ := h x (by simp)
    obtain ⟨K2, h2⟩ := uniformK l fun y hy => h y (by simp [hy])
    refine ⟨K1 + K2, fun K hK y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1 K (by omega)
    · exact h2 K (by omega) y hy

/-- a stored equation passes `Thm.ok` against the program table at every large fuel -/
def ThmE (ph : List (Name × Head)) (t : Thm) : Prop := ∃ K0, ∀ K, K0 ≤ K → t.ok (fragTab ph) fragEqs K = true

end Bridge.Gen.InferN
