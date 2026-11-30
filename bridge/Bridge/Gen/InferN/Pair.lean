import Bridge.Gen.InferN
namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases

set_option maxRecDepth 100000 in
/-- a flat shape's type infers a sort that is `Sort 1` up to `fragEqs` -/
theorem inf_trS {ph : List (Name × Head)} {Γ : List Expr} :
    ∀ s : Sh, flatSh s = true → ∃ T, Inf (fragTab ph) fragEqs Γ (trS s) T ∧
      (T == Expr.sort AddOne.L1 || fragEqs.contains (T, Expr.sort AddOne.L1)) = true
  | .uw, _ => ⟨.sort AddOne.L1, .of (k := 10) rfl, rfl⟩
  | .nt, _ => ⟨.sort AddOne.L1, .of (k := 10) rfl, rfl⟩
  | .bf, _ => ⟨.sort AddOne.L1, .of (k := 10) rfl, rfl⟩
  | .ls, _ => ⟨.sort AddOne.L1, .of (k := 10) rfl, rfl⟩
  | .p a b, h => by
    have hab : flatSh a = true ∧ flatSh b = true := by simpa [flatSh] using h
    obtain ⟨Ta, ha, hTa⟩ := inf_trS (ph := ph) (Γ := Γ) a hab.1
    obtain ⟨Tb, hb, hTb⟩ := inf_trS (ph := ph) (Γ := Γ) b hab.2
    refine ⟨.sort (.max (.succ .zero) (.succ .zero)), ?_, by decide +kernel⟩
    rw [GenIte.trS_p]
    refine inf_apps (h := _) rfl rfl ?_ rfl
    refine chk_consB ha hTa ?_
    refine chk_consB hb hTb ?_
    exact chk_nil

set_option maxRecDepth 100000 in
theorem case_pair {ph : List (Name × Head)} {Γ : List Sh} {sa sb : Sh} {a b : X}
    (hfa : flatSh sa = true) (hfb : flatSh sb = true) (ha : IH ph Γ a sa) (hb : IH ph Γ b sb) :
    IH ph Γ (ExprSpec.apps (.c "Prod.mk" [0, 0]) [shTy sa, shTy sb, a, b]) (.p sa sb) := by
  unfold IH
  rw [N_spine (by decide) _ (.c "Prod.mk" [0, 0]) rfl]
  obtain ⟨Ta, hTa, hTa'⟩ := inf_trS (ph := ph) (Γ := Γ.map trS) sa hfa
  obtain ⟨Tb, hTb, hTb'⟩ := inf_trS (ph := ph) (Γ := Γ.map trS) sb hfb
  show Inf _ _ _ (Engine.apps (N Γ (.c "Prod.mk" [0, 0])) [N Γ (shTy sa), N Γ (shTy sb), N Γ a, N Γ b]) _
  rw [GenIte.N_shTy hfa, GenIte.N_shTy hfb]
  refine inf_apps (h := _) rfl rfl ?_ ?_
  · refine chk_consB hTa hTa' ?_
    refine chk_consB hTb hTb' ?_
    refine chk_consB ha ?_ ?_
    · have e : substB [trS sb, trS sa] (inst GenIte.prodMkHead.ps (List.map trLevel [0, 0]) (Expr.bvar 1)) = trS sa := rfl
      rw [e]; simp
    refine chk_consB hb ?_ ?_
    · have e : substB [N Γ a, trS sb, trS sa] (inst GenIte.prodMkHead.ps (List.map trLevel [0, 0]) (Expr.bvar 1)) = trS sb := rfl
      rw [e]; simp
    exact chk_nil
  · rw [GenIte.trS_p]; rfl
end Bridge.Gen.InferN
