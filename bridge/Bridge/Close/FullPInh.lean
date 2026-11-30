import Bridge.Close.ItTab
import Bridge.Close.Gen
namespace Bridge.Close.P
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Gen.InferN (consts)

/-- fuel needed to infer `inhS s` -/
def nI : Sh → Nat
  | .p a b => nI a + nI b + 6
  | _ => 4

theorem pc_le_nI : ∀ s : Sh, 4 ≤ nI s ∧ 3 * pc s ≤ nI s
  | .uw => by simp [pc, nI]
  | .nt => by simp [pc, nI]
  | .ls => by simp [pc, nI]
  | .bf => by simp [pc, nI]
  | .p a b => by
    have := pc_le_nI a; have := pc_le_nI b
    simp only [pc, nI]; omega

set_option linter.deprecated false in
theorem infer_mk {tab : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr} {A B a b TA TB Ta Tb : Expr} {i : Nat}
    (ht : tab (nm2 "Prod" "mk") = some GenIte.prodMkHead)
    (hA : infer tab eqs Γ (i + 4) A = some TA) (hB : infer tab eqs Γ (i + 3) B = some TB)
    (ha : infer tab eqs Γ (i + 2) a = some Ta) (hb : infer tab eqs Γ (i + 1) b = some Tb)
    (hTA : ((TA == Expr.sort (.succ .zero)) || eqs.contains (TA, Expr.sort (.succ .zero))) = true)
    (hTB : ((TB == Expr.sort (.succ .zero)) || eqs.contains (TB, Expr.sort (.succ .zero))) = true)
    (hTa : ((Ta == A) || eqs.contains (Ta, A)) = true)
    (hTb : ((Tb == B) || eqs.contains (Tb, B)) = true) :
    infer tab eqs Γ (i + 6) (mkTe A B a b) = some (Engine.apps (.const (nm "Prod") [.zero, .zero]) [A, B]) := by
  show infer tab eqs Γ (i + 5 + 1) _ = _
  unfold infer
  simp only [mkTe, Engine.apps, Engine.spine, ht]
  have hc : chkArgs tab eqs Γ (i + 5) GenIte.prodMkHead.ps [.zero, .zero] GenIte.prodMkHead.Ts [A, B, a, b] [] = true := by
    simp only [GenIte.prodMkHead, chkArgs, hA, hB, ha, hb]
    have e1 : substB [] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.sort (Level.param (nm "u")).succ)) =
        .sort (.succ .zero) := by decide +kernel
    have e2 : ∀ X, substB [X] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.sort (Level.param (nm "v")).succ)) =
        .sort (.succ .zero) := fun X => rfl
    have e3 : ∀ X Y, substB [Y, X] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.bvar 1)) = X := fun X Y => rfl
    have e4 : ∀ X Y Z, substB [Z, Y, X] (inst [nm "u", nm "v"] [Level.zero, Level.zero] (Expr.bvar 1)) = Y := fun X Y Z => rfl
    rw [e1, e2, e3, e4, hTA, hTB, hTa, hTb]; rfl
  have hcond : [Level.zero, Level.zero].length = GenIte.prodMkHead.ps.length ∧
      chkArgs tab eqs Γ (i + 5) GenIte.prodMkHead.ps [Level.zero, Level.zero] GenIte.prodMkHead.Ts [A, B, a, b] [] = true :=
    ⟨rfl, hc⟩
  exact (if_pos hcond).trans rfl

theorem infer_inhS : ∀ (s : Sh) (K : Nat), nI s ≤ K →
    infer (closeTab []) Gen.fragEqs [] K (inhS s) = some (trS s)
  | .uw, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (inhS .uw) = some (trS .uw) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [nI] at hK; omega)
  | .nt, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (inhS .nt) = some (trS .nt) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [nI] at hK; omega)
  | .ls, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (inhS .ls) = some (trS .ls) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [nI] at hK; omega)
  | .bf, K, hK => by
    have : infer (closeTab []) Gen.fragEqs [] 4 (inhS .bf) = some (trS .bf) := by decide +kernel
    exact Bridge.Gen.InferN.infer_mono this (by simp [nI] at hK; omega)
  | .p a b, K, hK => by
    simp only [nI] at hK
    obtain ⟨i, rfl⟩ : ∃ i, K = i + 6 := ⟨K - 6, by omega⟩
    have pa := pc_le_nI a
    have pb := pc_le_nI b
    have hA := infer_trS a (i + 4) (by omega)
    have hB := infer_trS b (i + 3) (by omega)
    have ha := infer_inhS a (i + 2) (by omega)
    have hb := infer_inhS b (i + 1) (by omega)
    have ht : closeTab [] (nm2 "Prod" "mk") = some GenIte.prodMkHead := by decide +kernel
    have h := infer_mk ht hA hB ha hb (shT_ok a) (shT_ok b) (by simp) (by simp)
    exact h

theorem inhS_tab0 (s : Sh) (K : Nat) (hK : nI s ≤ K) :
    Engine.tyOk (closeTab []) Gen.fragEqs [] K (inhS s) (trS s) = true := by
  simp [Engine.tyOk, infer_inhS s K hK]

theorem goodN_inhS : ∀ s : Sh, ∀ n ∈ consts (inhS s), goodN n = true
  | .uw => by
    have h : ((consts (inhS .uw)).all goodN) = true := by decide +kernel
    exact fun n hn => List.all_eq_true.mp h n hn
  | .nt => by
    have h : ((consts (inhS .nt)).all goodN) = true := by decide +kernel
    exact fun n hn => List.all_eq_true.mp h n hn
  | .ls => by
    have h : ((consts (inhS .ls)).all goodN) = true := by decide +kernel
    exact fun n hn => List.all_eq_true.mp h n hn
  | .bf => by
    have h : ((consts (inhS .bf)).all goodN) = true := by decide +kernel
    exact fun n hn => List.all_eq_true.mp h n hn
  | .p a b => by
    intro n hn
    have e : inhS (.p a b) = .app (.app (.app (.app (.const (nm2 "Prod" "mk") [.zero, .zero]) (trS a)) (trS b)) (inhS a)) (inhS b) := rfl
    rw [e] at hn
    simp only [consts, List.mem_append, List.mem_singleton] at hn
    rcases hn with ((((h | h) | h) | h) | h)
    · subst h; decide +kernel
    · exact goodN_trS a n h
    · exact goodN_trS b n h
    · exact goodN_inhS a n h
    · exact goodN_inhS b n h

theorem inhS_tyOk (ph : List (Name × Head)) (s : Sh) :
    ∃ K0, ∀ K, K0 ≤ K → Engine.tyOk (closeTab ph) Gen.fragEqs [] K (inhS s) (trS s) = true := by
  refine ⟨nI s, fun K hK => ?_⟩
  exact Bridge.Gen.InferN.tyOk_tab_local (tab := closeTab []) (inhS_tab0 s K hK)
    fun n hn => by
      have hn' := goodN_inhS s n hn
      simp only [goodN, Bool.and_eq_true, Bool.not_eq_true'] at hn'
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn'.2
      show List.lookup n ((Gen.fragPre ++ deqHeads) ++ ph) = List.lookup n ((Gen.fragPre ++ deqHeads) ++ [])
      have h1 := List.lookup_append (l₁ := Gen.fragPre ++ deqHeads) (l₂ := ph) (k := n)
      have h2 := List.lookup_append (l₁ := Gen.fragPre ++ deqHeads) (l₂ := []) (k := n)
      rw [h1, h2, hv]; rfl

end Bridge.Close.P
