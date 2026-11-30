import Bridge.Gen.InferN
namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases

set_option maxRecDepth 100000 in
theorem case_ofNatU {ph : List (Name × Head)} {Γ : List Sh} {k : Nat} (hk : k < 18446744073709551616) :
    IH ph Γ (ExprSpec.apps (.c "OfNat.ofNat" [0]) [.c "UInt64" [], .nat k, .app (.c "UInt64.instOfNat" []) (.nat k)]) .uw := by
  unfold IH
  rw [N_spine (by decide) _ (.c "OfNat.ofNat" [0]) rfl]
  refine inf_apps (h := _) rfl rfl ?_ rfl
  refine chk_consB (.of (k := 10) rfl) rfl ?_
  refine chk_consB inf_lit rfl ?_
  have hI : Inf (fragTab ph) fragEqs (Γ.map trS) (N Γ ((X.c "UInt64.instOfNat" []).app (X.nat k)))
      (Engine.apps (.const (NanoDen.nm "OfNat") [Level.zero]) [NanoDen.u64C, .lit (.natVal k)]) := by
    have : N Γ ((X.c "UInt64.instOfNat" []).app (X.nat k)) = Engine.apps (.const (trName "UInt64.instOfNat") []) [.lit (.natVal k)] := by
      have := N_call (Γ := Γ) (n := "UInt64.instOfNat") (as := [.nat k]) (by decide)
      simpa [ExprSpec.apps, N] using this
    rw [this]
    refine inf_apps (h := _) rfl rfl ?_ ?_
    · exact chk_consB inf_lit rfl chk_nil
    · rfl
  refine chk_consB hI ?_ chk_nil
  simp [N, inst, substB, Engine.apps, trLevel, trName_u64, NanoDen.pu, NanoDen.u64C, NanoDen.nm]
  left; rfl

set_option maxRecDepth 100000 in
theorem case_ofNatN {ph : List (Name × Head)} {Γ : List Sh} {k : Nat} :
    IH ph Γ (ExprSpec.apps (.c "OfNat.ofNat" [0]) [.c "Nat" [], .nat k, .app (.c "instOfNatNat" []) (.nat k)]) .nt := by
  unfold IH
  rw [N_spine (by decide) _ (.c "OfNat.ofNat" [0]) rfl]
  refine inf_apps (h := _) rfl rfl ?_ rfl
  refine chk_consB (.of (k := 10) rfl) rfl ?_
  refine chk_consB inf_lit rfl ?_
  have hI : Inf (fragTab ph) fragEqs (Γ.map trS) (N Γ ((X.c "instOfNatNat" []).app (X.nat k)))
      (Engine.apps (.const (NanoDen.nm "OfNat") [Level.zero]) [Tiny.natC, .lit (.natVal k)]) := by
    have : N Γ ((X.c "instOfNatNat" []).app (X.nat k)) = Engine.apps (.const (trName "instOfNatNat") []) [.lit (.natVal k)] := by
      have := N_call (Γ := Γ) (n := "instOfNatNat") (as := [.nat k]) (by decide)
      simpa [ExprSpec.apps, N] using this
    rw [this]
    refine inf_apps (h := _) rfl rfl ?_ ?_
    · exact chk_consB inf_lit rfl chk_nil
    · rfl
  refine chk_consB hI ?_ chk_nil
  simp [N, inst, Engine.apps, trLevel, trName_nat, NanoDen.pu, NanoDen.nm, natName]
  left; rfl

set_option maxRecDepth 100000 in
theorem case_nil {ph : List (Name × Head)} {Γ : List Sh} :
    IH ph Γ (ExprSpec.apps (.c "List.nil" [0]) [.c "UInt8" []]) .ls := by
  unfold IH
  have : ExprSpec.apps (.c "List.nil" [0]) [.c "UInt8" []] = .app (.c "List.nil" [0]) (.c "UInt8" []) := rfl
  rw [this, N_nil]
  exact .of (k := 10) rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case_bin {ph : List (Name × Head)} {Γ : List Sh} {n i j : String} (hn : binInst n = some (i, j)) {a b : X}
    (ha : IH ph Γ a .uw) (hb : IH ph Γ b .uw) :
    IH ph Γ (ExprSpec.apps (.c n [0, 0, 0]) [U, U, U, ExprSpec.apps (.c i [0]) [U, .c j []], a, b]) .uw := by
  unfold IH at ha hb ⊢
  unfold binInst at hn
  split at hn <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
  (try obtain ⟨rfl, rfl⟩ := hn) <;>
  (rw [N_spine (by decide) _ _ rfl]
   refine inf_apps (h := _) rfl rfl ?_ rfl
   refine chk_consB (.of (k := 10) rfl) rfl ?_
   refine chk_consB (.of (k := 10) rfl) rfl ?_
   refine chk_consB (.of (k := 10) rfl) rfl ?_
   refine chk_consB (.of (k := 10) rfl) rfl ?_
   refine chk_consB ha rfl ?_
   refine chk_consB hb rfl ?_
   exact chk_nil)

end Bridge.Gen.InferN
