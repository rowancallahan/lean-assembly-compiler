import Bridge.Gen.InferN
namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases

theorem ite_substB_inst (done : List Expr) (s : Sh) : substB done (inst [] [] (trS s)) = trS s := by
  rw [inst_nil (k := 0) (GenIte.sc_trS s), GenIte.trS_sub]

/-- the env arguments `bvarsE m` check against the (closed) context types, then the rest -/
theorem chk_bvars {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Sh} :
    ∀ m, m ≤ Γ.length → ∀ (Ts as done : List Expr),
      Chk tab eqs (Γ.map trS) [] [] Ts as ((bvarsE m).reverse ++ done) →
      Chk tab eqs (Γ.map trS) [] [] (((Γ.map trS).take m).reverse ++ Ts) (bvarsE m ++ as) done
  | 0, _, Ts, as, done, h => by simpa [bvarsE] using h
  | m + 1, hm, Ts, as, done, h => by
    have hl : m < Γ.length := hm
    have hg : (Γ.map trS)[m]? = some (trS Γ[m]) := by simp [hl]
    rw [List.take_add_one, hg]
    simp only [bvarsE, Option.toList, List.reverse_append, List.reverse_singleton,
      List.cons_append]
    refine chk_consB (Ta := trS Γ[m]) (inf_bvar hg) ?_ (chk_bvars m (by omega) Ts as _ ?_)
    · rw [ite_substB_inst]; simp
    · simpa [bvarsE] using h


/-- the sort a flat shape's type infers at -/
def sortOf : Sh → Expr
  | .p _ _ => .sort (.max (.succ .zero) (.succ .zero))
  | _ => .sort AddOne.L1

theorem sortOk (s : Sh) : (sortOf s == Expr.sort AddOne.L1 || fragEqs.contains (sortOf s, Expr.sort AddOne.L1)) = true := by
  cases s <;> simp only [sortOf] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem ite_inf_trS {ph : List (Name × Head)} {Γ' : List Expr} :
    ∀ s : Sh, flatSh s = true → Inf (fragTab ph) fragEqs Γ' (trS s) (sortOf s)
  | .uw, _ => .of (k := 10) rfl
  | .nt, _ => .of (k := 10) rfl
  | .ls, _ => .of (k := 10) rfl
  | .bf, _ => .of (k := 10) rfl
  | .p a b, h => by
    have hab : flatSh a = true ∧ flatSh b = true := by simpa [flatSh] using h
    rw [GenIte.trS_p]
    refine inf_apps (h := _) rfl rfl ?_ ?_
    · refine chk_consB (ite_inf_trS a hab.1) ?_ (chk_consB (ite_inf_trS b hab.2) ?_ chk_nil)
      · exact sortOk _
      · exact sortOk _
    · simp only [sortOf]; rfl

theorem inf_kb {ph : List (Name × Head)} {Γ : List Sh} {s : Sh} {n : Name}
    (hk : fragTab ph n = some ⟨[], (Γ.map trS).reverse, trS s⟩) :
    Inf (fragTab ph) fragEqs (Γ.map trS) (Engine.apps (.const n []) (bvarsE Γ.length)) (trS s) := by
  refine inf_apps hk rfl ?_ ?_
  · have := chk_bvars (tab := fragTab ph) (eqs := fragEqs) (Γ := Γ) Γ.length (Nat.le_refl _) [] [] []
      (by simpa using chk_nil)
    simpa [List.take_of_length_le] using this
  · exact ite_substB_inst _ _

set_option maxRecDepth 100000 in
theorem ite_core {ph : List (Name × Head)} {Γ : List Sh} {s : Sh} {nc nd : Expr} {nT nF : Name}
    (hfl : flatSh s = true) (hc : Inf (fragTab ph) fragEqs (Γ.map trS) nc (.sort .zero))
    (hd : Inf (fragTab ph) fragEqs (Γ.map trS) nd (.app (.const (NanoDen.nm "Decidable") []) nc))
    (hkT : fragTab ph nT = some ⟨[], (Γ.map trS).reverse, trS s⟩)
    (hkF : fragTab ph nF = some ⟨[], (Γ.map trS).reverse, trS s⟩) :
    Inf (fragTab ph) fragEqs (Γ.map trS)
      (Engine.apps (.const (trName "ite") [trLevel 1]) [trS s, nc, nd, Engine.apps (.const nT []) (bvarsE Γ.length),
        Engine.apps (.const nF []) (bvarsE Γ.length)]) (trS s) := by
  refine inf_apps (h := _) rfl rfl ?_ ?_
  · refine chk_consB (ite_inf_trS s hfl) (sortOk s) ?_
    refine chk_consB hc rfl ?_
    refine chk_consB hd (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    refine chk_consB (inf_kb hkT) (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    refine chk_consB (inf_kb hkF) (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    exact chk_nil
  · rfl

set_option maxRecDepth 100000 in
/-- `Q p x`: an abstract predicate on (position, term) pairs; `hQ` pushes it from a call node to its arguments (at the
`spArgs` positions), `hQc` gives it at the condition's position; `hr` types the operands that satisfy it -/
theorem case_ite {ph Γ} {ls : List Nat} {T c dd t f : X} {s : Sh} {d : Name} {i : Nat} (r : X → Option Sh)
    (Q : Nat → X → Prop)
    (hr : ∀ (p : Nat) x s', r x = some s' → Q p x → IH ph d p Γ x s')
    (hQ : ∀ (p : Nat) (g : X) (as : List X) (n : String) (ls : List Nat), n ≠ "Prod.casesOn" ∧ n ≠ "ite" →
      (ExprSpec.spine g).1 = .c n ls → Q p (ExprSpec.apps g as) → ∀ q ∈ spArgs p g as, Q q.2 q.1)
    (hQc : Q (i + 4 + size (.app (.c "ite" ls) T)) c) (hls : ls = [1]) (hT : T = shTy s) (hfl : flatSh s = true)
    (hc : iteCond r c dd = true)
    (hkT : fragTab ph (kbname d i true) =
      some ⟨[], (Γ.map trS).reverse, trS s⟩)
    (hkF : fragTab ph (kbname d i false) =
      some ⟨[], (Γ.map trS).reverse, trS s⟩) :
    IH ph d i Γ (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f) s := by
  unfold IH
  rw [N]
  subst hls hT
  unfold iteCond at hc
  split at hc
  · rename_i ls' T' I A B hsp
    simp only [decide_eq_true_eq] at hc
    rcases hc with ⟨rfl, rfl, rfl, hd, hA, hB⟩ | ⟨rfl, rfl, rfl, hd, hA, hB⟩
    · obtain ⟨A', B', rfl⟩ := GenIte.decHead_eq hd (by decide)
      have hc : c = ExprSpec.apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B] := by
        rw [← GenIte.apps_spine c, hsp]
      subst hc
      have QA := hQ _ (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], A, B] "LT.lt" [0] (by decide) rfl hQc
      rw [N_spine (by decide) _ (.c "LT.lt" [0]) rfl, N_spine (by decide) _ (.c "UInt64.decLt" []) rfl]
      simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil, GenIte.N_c, U]
      rw [show decOf _ _ = _ from GenIte.decOf_apps]
      refine ite_core hfl ?_ ?_ hkT hkF
      · refine inf_apps (h := _) rfl rfl ?_ rfl
        refine chk_consB (.of (k := 10) rfl) rfl ?_
        refine chk_consB (.of (k := 10) rfl) rfl ?_
        refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U]))) rfl ?_
        refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U]))) rfl ?_
        exact chk_nil
      · refine inf_apps (h := _) rfl rfl ?_ rfl
        refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U]))) rfl ?_
        refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U]))) rfl ?_
        exact chk_nil
    · obtain ⟨A', B', rfl⟩ := GenIte.decHead_eq hd (by decide)
      have hc : c = ExprSpec.apps (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B] := by
        rw [← GenIte.apps_spine c, hsp]
      subst hc
      have QA := hQ _ (.c "LT.lt" [0]) [.c "Nat" [], .c "instLTNat" [], A, B] "LT.lt" [0] (by decide) rfl hQc
      rw [N_spine (by decide) _ (.c "LT.lt" [0]) rfl, N_spine (by decide) _ (.c "Nat.decLt" []) rfl]
      simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil, GenIte.N_c]
      rw [show decOf _ _ = _ from GenIte.decOf_apps]
      refine ite_core hfl ?_ ?_ hkT hkF
      · refine inf_apps (h := _) rfl rfl ?_ rfl
        refine chk_consB (.of (k := 10) rfl) rfl ?_
        refine chk_consB (.of (k := 10) rfl) rfl ?_
        refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U]))) rfl ?_
        refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U]))) rfl ?_
        exact chk_nil
      · refine inf_apps (h := _) rfl rfl ?_ rfl
        refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U]))) rfl ?_
        refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U]))) rfl ?_
        exact chk_nil
  · rename_i ls' Bo q tt hsp
    split at hc
    · rename_i ls2 T2 I A B hsq
      simp only [decide_eq_true_eq] at hc
      obtain ⟨rfl, rfl, rfl, rfl, hd, hc⟩ := hc
      obtain ⟨A', B', rfl⟩ := GenIte.decHead_eq hd (by decide)
      have hq : q = ExprSpec.apps (.c "BEq.beq" [0]) [T2, I, A, B] := by rw [← GenIte.apps_spine q, hsq]
      subst hq
      have hc' : c = ExprSpec.apps (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [T2, I, A, B],
          .c "Bool.true" []] := by rw [← GenIte.apps_spine c, hsp]
      subst hc'
      have QE := hQ _ (.c "Eq" [1]) [.c "Bool" [], ExprSpec.apps (.c "BEq.beq" [0]) [T2, I, A, B], .c "Bool.true" []]
        "Eq" [1] (by decide) rfl hQc
      have QA := hQ _ (.c "BEq.beq" [0]) [T2, I, A, B] "BEq.beq" [0] (by decide) rfl
        (QE (ExprSpec.apps (.c "BEq.beq" [0]) [T2, I, A, B],
          (i + 4 + size (.app (.c "ite" [1]) (shTy s))) + 2 + size (.app (.c "Eq" [1]) (.c "Bool" []))) (by simp [spArgs, U]))
      rcases hc with ⟨rfl, rfl, hA, hB⟩ | ⟨rfl, rfl, hA, hB⟩
      · rw [N_spine (by decide) _ (.c "Eq" [1]) rfl, N_spine (by decide) _ (.c "instDecidableEqBool" []) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil]
        rw [N_spine (by decide) _ (.c "BEq.beq" [0]) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil]
        rw [show ExprSpec.beqInstU = ExprSpec.apps (.c "Std.PreorderPackage.toBEq" [0]) [U,
            ExprSpec.apps (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) [U,
              ExprSpec.apps (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) [U,
                .c "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64" []]]] from rfl]
        rw [N_spine (by decide) _ (.c "Std.PreorderPackage.toBEq" [0]) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil, GenIte.N_c, U]
        rw [N_spine (by decide) _ (.c "Std.LinearPreorderPackage.toPreorderPackage" [0]) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil, GenIte.N_c, U]
        rw [N_spine (by decide) _ (.c "Std.LinearOrderPackage.toLinearPreorderPackage" [0]) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil, GenIte.N_c, U]
        rw [GenIte.decOf_eqU rfl]
        refine ite_core hfl ?_ ?_ hkT hkF
        · refine inf_apps (h := _) rfl rfl ?_ rfl
          refine chk_consB (.of (k := 10) rfl) rfl ?_
          refine chk_consB (Ta := Expr.const (trName "Bool") []) ?_ rfl ?_
          · refine inf_apps (h := _) rfl rfl ?_ rfl
            refine chk_consB (.of (k := 10) rfl) rfl ?_
            refine chk_consB (.of (k := 40) rfl) rfl ?_
            refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U, ExprSpec.beqInstU, ExprSpec.apps, size]))) rfl ?_
            refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U, ExprSpec.beqInstU, ExprSpec.apps, size]))) rfl ?_
            exact chk_nil
          refine chk_consB (.of (k := 10) rfl) rfl ?_
          exact chk_nil
        · refine inf_apps (h := _) rfl rfl ?_ rfl
          refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U, ExprSpec.beqInstU, ExprSpec.apps, size]))) rfl ?_
          refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U, ExprSpec.beqInstU, ExprSpec.apps, size]))) rfl ?_
          exact chk_nil
      · rw [N_spine (by decide) _ (.c "Eq" [1]) rfl, N_spine (by decide) _ (.c "instDecidableEqBool" []) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil]
        rw [N_spine (by decide) _ (.c "BEq.beq" [0]) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil]
        rw [N_spine (by decide) _ (.c "instBEqOfDecidableEq" [0]) rfl]
        simp only [List.map_cons, List.map_nil, spArgs, List.length_cons, List.length_nil, GenIte.N_c]
        rw [GenIte.decOf_eqN rfl]
        refine ite_core hfl ?_ ?_ hkT hkF
        · refine inf_apps (h := _) rfl rfl ?_ rfl
          refine chk_consB (.of (k := 10) rfl) rfl ?_
          refine chk_consB (Ta := Expr.const (trName "Bool") []) ?_ rfl ?_
          · refine inf_apps (h := _) rfl rfl ?_ rfl
            refine chk_consB (.of (k := 10) rfl) rfl ?_
            refine chk_consB (.of (k := 10) rfl) rfl ?_
            refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U]))) rfl ?_
            refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U]))) rfl ?_
            exact chk_nil
          refine chk_consB (.of (k := 10) rfl) rfl ?_
          exact chk_nil
        · refine inf_apps (h := _) rfl rfl ?_ rfl
          refine chk_consB (hr _ _ _ hA (QA (A, _) (by simp [spArgs, U]))) rfl ?_
          refine chk_consB (hr _ _ _ hB (QA (B, _) (by simp [spArgs, U]))) rfl ?_
          exact chk_nil
    · cases hc
  · exact absurd hc (by simp)

end Bridge.Gen.InferN
