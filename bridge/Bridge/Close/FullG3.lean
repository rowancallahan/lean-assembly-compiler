import Bridge.Close.FullTy

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Gen.InferN (consts)

theorem shOfE_trS : ∀ s : ParSpec.Sh, shOfE (trS s) = some s
  | .uw => by decide +kernel
  | .nt => by decide +kernel
  | .ls => by decide +kernel
  | .bf => by decide +kernel
  | .p a b => by
    have e : trS (.p a b) = .app (.app (.const (nm "Prod") [.zero, .zero]) (trS a)) (trS b) := rfl
    rw [e]
    simp only [shOfE, beq_self_eq_true, ite_true, shOfE_trS a, shOfE_trS b]
    rfl

theorem inhE_trS (s : ParSpec.Sh) : inhE (trS s) = inhS s := by
  simp [inhE, shOfE_trS s]


set_option linter.deprecated false in
theorem infer_mk {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr} {A B a b TA TB : Expr} {n : Nat}
    (ht : tab (nm2 "Prod" "mk") = some GenIte.prodMkHead)
    (hA : infer tab eqs Γ (n + 4) A = some TA) (hB : infer tab eqs Γ (n + 3) B = some TB)
    (ha : infer tab eqs Γ (n + 2) a = some A) (hb : infer tab eqs Γ (n + 1) b = some B)
    (hTA : ((TA == Expr.sort (.succ .zero)) || eqs.contains (TA, Expr.sort (.succ .zero))) = true)
    (hTB : ((TB == Expr.sort (.succ .zero)) || eqs.contains (TB, Expr.sort (.succ .zero))) = true) :
    infer tab eqs Γ (n + 6) (mkTe A B a b) = some (.app (.app (.const (nm "Prod") [.zero, .zero]) A) B) := by
  show infer tab eqs Γ (n + 5 + 1) _ = _
  unfold infer
  simp only [mkTe, Engine.apps, Engine.spine, List.nil_append, ht]
  have hc : chkArgs tab eqs Γ (n + 5) GenIte.prodMkHead.ps [.zero, .zero] GenIte.prodMkHead.Ts [A, B, a, b] [] = true := by
    simp only [GenIte.prodMkHead, chkArgs, hA, hB, ha, hb]
    have e1 : substB [] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.sort (Level.param (nm "u")).succ)) =
        .sort (.succ .zero) := by decide +kernel
    have e2 : substB [A] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.sort (Level.param (nm "v")).succ)) =
        .sort (.succ .zero) := rfl
    have e3 : substB [B, A] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.bvar 1)) = A := rfl
    have e4 : substB [a, B, A] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.bvar 1)) = B := rfl
    rw [e1, e2, e3, e4, hTA, hTB]; simp
  have hcond : zz.length = GenIte.prodMkHead.ps.length ∧
      chkArgs tab eqs Γ (n + 5) GenIte.prodMkHead.ps zz GenIte.prodMkHead.Ts ([A] ++ [B] ++ [a] ++ [b]) [] = true :=
    ⟨rfl, hc⟩
  rw [if_pos hcond]
  rfl

def gF : ParSpec.Sh → Nat
  | .p a b => gF a + gF b + 6
  | _ => 8

theorem pc_le_gF : ∀ s : ParSpec.Sh, 3 * pc s + 4 ≤ gF s
  | .p a b => by have := pc_le_gF a; have := pc_le_gF b; simp only [pc, gF]; omega
  | .uw | .nt | .ls | .bf => by simp [pc, gF]

theorem infer_inhS : ∀ (s : ParSpec.Sh) (K : Nat), gF s ≤ K →
    infer (closeTab []) Gen.fragEqs [] K (inhS s) = some (trS s)
  | .uw, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 8 (inhS .uw) = some (trS .uw) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [gF] at hK; omega)
  | .nt, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 8 (inhS .nt) = some (trS .nt) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [gF] at hK; omega)
  | .ls, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 8 (inhS .ls) = some (trS .ls) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [gF] at hK; omega)
  | .bf, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 8 (inhS .bf) = some (trS .bf) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [gF] at hK; omega)
  | .p a b, K, hK => by
    simp only [gF] at hK
    obtain ⟨n, rfl⟩ : ∃ n, K = n + 6 := ⟨K - 6, by omega⟩
    have pa := pc_le_gF a
    have pb := pc_le_gF b
    have ha := infer_inhS a (n + 2) (by omega)
    have hb := infer_inhS b (n + 1) (by omega)
    have hA := infer_trS a (n + 4) (by omega)
    have hB := infer_trS b (n + 3) (by omega)
    have ht : closeTab [] (nm2 "Prod" "mk") = some GenIte.prodMkHead := by decide +kernel
    exact infer_mk ht hA hB ha hb (shT_ok a) (shT_ok b)

theorem consts_inhS : ∀ s : ParSpec.Sh, ∀ n ∈ consts (inhS s), goodN n = true
  | .uw, n, h => by
    have h6 : (consts (inhS .uw)).all goodN = true := by decide +kernel
    exact List.all_eq_true.mp h6 n h
  | .nt, n, h => by
    have h6 : (consts (inhS .nt)).all goodN = true := by decide +kernel
    exact List.all_eq_true.mp h6 n h
  | .ls, n, h => by
    have h6 : (consts (inhS .ls)).all goodN = true := by decide +kernel
    exact List.all_eq_true.mp h6 n h
  | .bf, n, h => by
    have h6 : (consts (inhS .bf)).all goodN = true := by decide +kernel
    exact List.all_eq_true.mp h6 n h
  | .p a b, n, h => by
    have hm : goodN (nm2 "Prod" "mk") = true := by decide +kernel
    have e : inhS (.p a b) = mkTe (trS a) (trS b) (inhS a) (inhS b) := rfl
    rw [e] at h
    simp only [mkTe, Engine.apps, consts, List.mem_append, List.mem_singleton] at h
    rcases h with ((((rfl | h) | h) | h) | h)
    · exact hm
    · exact goodN_trS a n h
    · exact goodN_trS b n h
    · exact consts_inhS a n h
    · exact consts_inhS b n h

theorem tyOk_inhS (ph : List (Name × Head)) : ∀ s : ParSpec.Sh, ∃ K0, ∀ K, K0 ≤ K →
    Engine.tyOk (closeTab ph) Gen.fragEqs [] K (inhS s) (trS s) = true := by
  intro s
  refine ⟨gF s, fun K hK => ?_⟩
  have h : Engine.tyOk (closeTab []) Gen.fragEqs [] K (inhS s) (trS s) = true := by
    simp only [Engine.tyOk, infer_inhS s K hK]; simp
  refine Bridge.Gen.InferN.tyOk_tab_local (tab := closeTab []) h fun n hn => ?_
  have := tab_good ph [] (by simp [recNames]) (consts_inhS s n hn)
  rwa [tabB_nil] at this

end Bridge.Close
