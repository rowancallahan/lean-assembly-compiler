import Bridge.Gen.InferN
namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases

set_option maxRecDepth 100000 in
theorem case_ofNatU {ph : List (Name × Head)} {d : Name} {i : Nat} {Γ : List Sh} {k : Nat} :
    IH ph d i Γ (ExprSpec.apps (.c "OfNat.ofNat" [0]) [.c "UInt64" [], .nat k, .app (.c "UInt64.instOfNat" []) (.nat k)]) .uw := by
  unfold IH
  rw [N_spine (by decide) _ (.c "OfNat.ofNat" [0]) rfl]
  refine inf_apps (h := _) rfl rfl ?_ rfl
  refine chk_consB (.of (k := 10) rfl) rfl ?_
  refine chk_consB inf_lit rfl ?_
  have hI : Inf (fragTab ph) fragEqs (Γ.map trS) (N d (i + 1 + size (.app (.app (.c "OfNat.ofNat" [0]) (.c "UInt64" [])) (.nat k))) Γ ((X.c "UInt64.instOfNat" []).app (X.nat k)))
      (Engine.apps (.const (NanoDen.nm "OfNat") [Level.zero]) [NanoDen.u64C, .lit (.natVal k)]) := by
    have : N d (i + 1 + size (.app (.app (.c "OfNat.ofNat" [0]) (.c "UInt64" [])) (.nat k))) Γ ((X.c "UInt64.instOfNat" []).app (X.nat k)) = Engine.apps (.const (trName "UInt64.instOfNat") []) [.lit (.natVal k)] := by
      have := N_call (d := d) (i := i + 1 + size (.app (.app (.c "OfNat.ofNat" [0]) (.c "UInt64" [])) (.nat k))) (Γ := Γ) (n := "UInt64.instOfNat") (as := [.nat k]) (by decide)
      simpa [ExprSpec.apps, N, spArgs] using this
    rw [this]
    refine inf_apps (h := _) rfl rfl ?_ ?_
    · exact chk_consB inf_lit rfl chk_nil
    · rfl
  refine chk_consB hI ?_ chk_nil
  simp [N, inst, Engine.apps, trLevel, trName_u64, NanoDen.pu, NanoDen.u64C, NanoDen.nm]
  left; rfl

set_option maxRecDepth 100000 in
theorem case_ofNatN {ph : List (Name × Head)} {d : Name} {i : Nat} {Γ : List Sh} {k : Nat} :
    IH ph d i Γ (ExprSpec.apps (.c "OfNat.ofNat" [0]) [.c "Nat" [], .nat k, .app (.c "instOfNatNat" []) (.nat k)]) .nt := by
  unfold IH
  rw [N_spine (by decide) _ (.c "OfNat.ofNat" [0]) rfl]
  refine inf_apps (h := _) rfl rfl ?_ rfl
  refine chk_consB (.of (k := 10) rfl) rfl ?_
  refine chk_consB inf_lit rfl ?_
  have hI : Inf (fragTab ph) fragEqs (Γ.map trS) (N d (i + 1 + size (.app (.app (.c "OfNat.ofNat" [0]) (.c "Nat" [])) (.nat k))) Γ ((X.c "instOfNatNat" []).app (X.nat k)))
      (Engine.apps (.const (NanoDen.nm "OfNat") [Level.zero]) [Tiny.natC, .lit (.natVal k)]) := by
    have : N d (i + 1 + size (.app (.app (.c "OfNat.ofNat" [0]) (.c "Nat" [])) (.nat k))) Γ ((X.c "instOfNatNat" []).app (X.nat k)) = Engine.apps (.const (trName "instOfNatNat") []) [.lit (.natVal k)] := by
      have := N_call (d := d) (i := i + 1 + size (.app (.app (.c "OfNat.ofNat" [0]) (.c "Nat" [])) (.nat k))) (Γ := Γ) (n := "instOfNatNat") (as := [.nat k]) (by decide)
      simpa [ExprSpec.apps, N, spArgs] using this
    rw [this]
    refine inf_apps (h := _) rfl rfl ?_ ?_
    · exact chk_consB inf_lit rfl chk_nil
    · rfl
  refine chk_consB hI ?_ chk_nil
  simp [N, inst, Engine.apps, trLevel, trName_nat, NanoDen.pu, NanoDen.nm]
  left; rfl

set_option maxRecDepth 100000 in
theorem case_nil {ph : List (Name × Head)} {d : Name} {i : Nat} {Γ : List Sh} :
    IH ph d i Γ (ExprSpec.apps (.c "List.nil" [0]) [.c "UInt8" []]) .ls := by
  unfold IH
  have : ExprSpec.apps (.c "List.nil" [0]) [.c "UInt8" []] = .app (.c "List.nil" [0]) (.c "UInt8" []) := rfl
  rw [this, N_nil]
  exact .of (k := 10) rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case_bin {ph : List (Name × Head)} {d : Name} {p : Nat} {Γ : List Sh} {n i j : String} (hn : binInst n = some (i, j)) {a b : X}
    (ha : IH ph d (p + 2 + size (ExprSpec.apps (.c n [0, 0, 0]) [U, U, U, ExprSpec.apps (.c i [0]) [U, .c j []]])) Γ a .uw)
    (hb : IH ph d (p + 1 + size (ExprSpec.apps (.c n [0, 0, 0]) [U, U, U, ExprSpec.apps (.c i [0]) [U, .c j []], a])) Γ b .uw) :
    IH ph d p Γ (ExprSpec.apps (.c n [0, 0, 0]) [U, U, U, ExprSpec.apps (.c i [0]) [U, .c j []], a, b]) .uw := by
  unfold IH at ha hb ⊢
  unfold binInst at hn
  split at hn <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
  (try obtain ⟨rfl, rfl⟩ := hn) <;>
  (rw [N_spine (by decide) _ _ rfl]
   refine inf_apps (h := _) rfl rfl ?_ rfl
   refine chk_consE (.of (k := 10) rfl) rfl ?_
   refine chk_consE (.of (k := 10) rfl) rfl ?_
   refine chk_consB (.of (k := 10) rfl) rfl ?_
   refine chk_consE (.of (k := 10) rfl) rfl ?_
   refine chk_consE ha rfl ?_
   refine chk_consE hb rfl ?_
   exact chk_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem case_binN {ph : List (Name × Head)} {d : Name} {p : Nat} {Γ : List Sh} {n i j : String} (hn : natInst n = some (i, j)) {a b : X}
    (ha : IH ph d (p + 2 + size (ExprSpec.apps (.c n [0, 0, 0]) [.c "Nat" [], .c "Nat" [], .c "Nat" [], ExprSpec.apps (.c i [0]) [.c "Nat" [], .c j []]])) Γ a .nt)
    (hb : IH ph d (p + 1 + size (ExprSpec.apps (.c n [0, 0, 0]) [.c "Nat" [], .c "Nat" [], .c "Nat" [], ExprSpec.apps (.c i [0]) [.c "Nat" [], .c j []], a])) Γ b .nt) :
    IH ph d p Γ (ExprSpec.apps (.c n [0, 0, 0]) [.c "Nat" [], .c "Nat" [], .c "Nat" [], ExprSpec.apps (.c i [0]) [.c "Nat" [], .c j []], a, b]) .nt := by
  unfold IH at ha hb ⊢
  unfold natInst at hn
  split at hn <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hn <;>
  (try obtain ⟨rfl, rfl⟩ := hn) <;>
  (rw [N_spine (by decide) _ _ rfl]
   refine inf_apps (h := _) rfl rfl ?_ rfl
   refine chk_consE (.of (k := 10) rfl) rfl ?_
   refine chk_consE (.of (k := 10) rfl) rfl ?_
   refine chk_consB (.of (k := 10) rfl) rfl ?_
   refine chk_consE (.of (k := 10) rfl) rfl ?_
   refine chk_consE ha rfl ?_
   refine chk_consE hb rfl ?_
   exact chk_nil)

end Bridge.Gen.InferN
