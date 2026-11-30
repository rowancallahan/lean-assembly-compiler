/- Bridge.GenCases: the structural fields of `GenR.Cases` (variables, fuel-loop branches, let, Prod.casesOn, calls). -/
import Bridge.GenR
import Bridge.Real.NanoF

namespace Bridge.GenCases
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR
open Bridge.Real.NanoDen (encL LU8c u64C nm nm2)

universe w
variable {V : Type w} [SetTheory V]

section
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}

/-- encodings denote (from their typing; buffers by the prelude's choice) -/
def EncDen (M : Model V env) (φ : LevelParam → Nat) (encB : List UInt64 → Expr) : Prop :=
  ∀ (v : ExprSpec.V) (ρ : BVarIdx → V), ∃ X, Denotes M.cval env φ ρ (encV encB v) X

theorem case_bv (henc : EncDen M φ encB) {vs : List ExprSpec.V} {i : Nat} {v : ExprSpec.V}
    (hi : vs[i]? = some v) : R M φ encB o kf thms vs (.bv i) v := by
  intro sh _ _ _ ρ
  have : (vs.map (encV encB)).getD i (.bvar 0) = encV encB v := by
    simp [List.getD_eq_getElem?_getD, hi]
  simp only [N, substB, this]
  obtain ⟨X, hX⟩ := henc v ρ
  exact ⟨X, hX, hX⟩

theorem natCases_none (hres : sigOf o "Nat.casesOn" = none) {Γ : List Sh} {ls : List Nat} {Mo d z T s : X} {sh : Sh}
    (hd : ∀ i, d ≠ .bv i) : xsh (sigOf o) kf Γ (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) ≠ some sh := by
  intro hx
  cases kf with
  | zero => simp [xsh] at hx
  | succ k => rw [xsh_apps] at hx; obtain ⟨i, hi⟩ := natCases_bv hres hx; exact hd i hi

theorem case_natZ (hres : sigOf o "Nat.casesOn" = none) {vs : List ExprSpec.V} {ls : List Nat} {Mo d z T s : X}
    {r : ExprSpec.V} (hd : Ev (progOf o) vs d (.n 0)) (hz : R M φ encB o kf thms vs z r) :
    R M φ encB o kf thms vs (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) r := by
  cases d with
  | bv fi => exact .inl ⟨NanoF.ev_bv hd, hz⟩
  | _ => intro sh _ hx; refine absurd hx (natCases_none hres ?_); intro i h; cases h

theorem case_natS (hres : sigOf o "Nat.casesOn" = none) {vs : List ExprSpec.V} {ls : List Nat} {Mo d z T s : X}
    {k : Nat} {r : ExprSpec.V} (hd : Ev (progOf o) vs d (.n (k + 1))) (hs : R M φ encB o kf thms (.n k :: vs) s r) :
    R M φ encB o kf thms vs (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) r := by
  cases d with
  | bv fi => exact .inr ⟨k, NanoF.ev_bv hd, hs⟩
  | _ => intro sh _ hx; refine absurd hx (natCases_none hres ?_); intro i h; cases h
end

end Bridge.GenCases
