/- Bridge.Close.Sep (PROGCK-ALT-A): in a model of an env storing `bool_sep : (false = true) → False`
(`Close.preludeX`), `false` and `true` denote different sets, and so (through the stored equations) do distinct
byte lists' encodings (`encL_sep`). Testing/notes/SEPARATION.md. -/
import Bridge.Close.DeqHead

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.NanoLDen (boolTy boolC)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

section
variable {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
  (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
include hP hnat htab heqs

/-- **`false` and `true` denote different sets** in a model storing `bool_sep` -/
theorem bool_ne (hbool : HasTy tab eqs [] boolTy (.sort L1))
    (hf : HasTy tab eqs [] (boolC false) boolTy) (ht : HasTy tab eqs [] (boolC true) boolTy)
    {c : ConstantInfo} (fc : env.find? (nm "bool_sep") = some c) (tc : c.toConstantVal.type.resetMeta = boolSepStmt)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {X Y : V}
    (dX : Denotes M.cval env φ ρ (boolC false) X) (dY : Denotes M.cval env φ ρ (boolC true) Y) : X ≠ Y := by
  intro hXY
  have hΓ : GammaOk M φ ρ [] := fun _ _ h => by simp at h
  obtain ⟨Bo, U, dBo, dU, hBoU⟩ := sound hP hnat htab heqs hΓ hbool
  cases dU
  obtain ⟨X', Bo', dX', dBo', hX⟩ := sound hP hnat htab heqs hΓ hf
  obtain ⟨Y', Bo'', dY', dBo'', hY⟩ := sound hP hnat htab heqs hΓ ht
  obtain rfl := Denotes_functional dBo' dBo
  obtain rfl := Denotes_functional dBo'' dBo
  obtain rfl := Denotes_functional dX' dX
  obtain rfl := Denotes_functional dY' dY
  -- the stored statement is `∀ _ : false = true, False`
  obtain ⟨ms, hms, ec⟩ := Bridge.Real.piD_inv [eqT L1 boolTy (boolC false) (boolC true)] (b := falseC)
    (fun T hT => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT; subst hT
      simp [BF, eqT, Engine.apps, boolTy, boolC]) trivial tc
  obtain ⟨m, rfl⟩ : ∃ m, ms = [m] := by
    match ms, hms with
    | [a], _ => exact ⟨a, rfl⟩
  obtain ⟨T, dT, mT⟩ := M.mem c (find?_mem fc) φ ρ
  rw [ec] at dT
  obtain ⟨A, B, dA, dB, h0, rfl⟩ := pi_inv dT
  -- the domain is `eqv X Y`, inhabited since `X = Y`
  obtain ⟨F2, R, d2, dR, rfl⟩ := app_inv dA
  obtain ⟨F1, L, d1, dL, rfl⟩ := app_inv d2
  obtain ⟨E, S, dE, dS, rfl⟩ := app_inv d1
  obtain rfl := Denotes_functional dS dBo
  obtain rfl := Denotes_functional dL dX
  obtain rfl := Denotes_functional dR dY
  have hBo1 : S ∈ˢ univ (Level.eval φ L1) := hBoU
  have hpt : (pt : V) ∈ˢ app (app (app E S) L) R := by
    rw [M.eq_equality L1 φ ρ E S L R dE hBo1 hX hY, hXY]; exact pt_mem_eqv_self R
  -- the codomain is `⟦False⟧ = ∅`
  have hB : ∀ x, x ∈ˢ app (app (app E S) L) R → B x = empty := fun x hx =>
    M.false_empty φ _ _ (by simpa [piN, falseC, falseName, nm] using dB x hx)
  have hm := app_mem_piR mT hpt (fun hr x hx => univ_zero (V := V) ▸ h0 hr x hx)
  rw [hB _ hpt] at hm
  exact not_mem_empty _ hm

end

end Bridge.Close
