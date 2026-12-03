import Bridge.Close.NGood
import Bridge.Close.FullWf
import Bridge.Real.TySubst

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem wfk_eapps (k : Nat) : ∀ (as : List Expr) (f : Expr),
    EngineLam.wfk k (Engine.apps f as) = (EngineLam.wfk k f && as.all (EngineLam.wfk k))
  | [], f => by simp [Engine.apps]
  | a :: as, f => by
    rw [show Engine.apps f (a :: as) = Engine.apps (.app f a) as from rfl, wfk_eapps k as]
    simp [EngineLam.wfk, Bool.and_assoc]

theorem wfk_bvarsE {n : Nat} : ∀ m, m ≤ n → ∀ e ∈ bvarsE m, EngineLam.wfk n e = true
  | 0, _, e, he => by simp [bvarsE] at he
  | m + 1, hm, e, he => by
    simp only [bvarsE, List.mem_cons] at he
    rcases he with rfl | he
    · simp [EngineLam.wfk]; omega
    · exact wfk_bvarsE m (by omega) e he

theorem wfk_bvarsE2 {n : Nat} : ∀ m, m + 2 ≤ n → ∀ e ∈ bvarsE2 m, EngineLam.wfk n e = true
  | 0, _, e, he => by simp [bvarsE2] at he
  | m + 1, hm, e, he => by
    simp only [bvarsE2, List.mem_cons] at he
    rcases he with rfl | he
    · simp [EngineLam.wfk]; omega
    · exact wfk_bvarsE2 m (by omega) e he

/-- S and lhs part of the wfk facts -/
def WSL (t : Thm) : Prop :=
  EngineLam.wfk 0 t.S = true ∧ EngineLam.wfk t.Ts.length t.lhs = true

theorem WSL_auxThm (name : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) : WSL (auxThm name Ts S rhs) := by
  refine ⟨wfk_trS 0 S, ?_⟩
  simp only [auxThm, List.length_reverse, List.length_map]
  rw [wfk_eapps]; simp only [EngineLam.wfk, Bool.true_and, List.all_eq_true]
  exact wfk_bvarsE _ (Nat.le_refl _)

theorem WSL_casesThm (name : Name) (Γ : List Sh) (l r S : Sh) (rhs : Expr) :
    WSL (casesThm name Γ l r S rhs) := by
  refine ⟨wfk_trS 0 S, ?_⟩
  simp only [casesThm, List.length_reverse, List.length_map, List.length_cons]
  rw [wfk_eapps]; simp only [EngineLam.wfk, Bool.true_and, List.all_eq_true, List.mem_append, List.mem_singleton]
  rintro a (h | rfl)
  · exact wfk_bvarsE2 _ (by omega) a h
  · simp only [pmkC]; rw [wfk_eapps]
    simp only [EngineLam.wfk, Bool.true_and, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl | rfl)
    · exact wfk_trS _ _
    · exact wfk_trS _ _
    · simp [EngineLam.wfk]
    · simp [EngineLam.wfk]

theorem WSL_iteThms (s : Sh) : ∀ t ∈ iteThms s, WSL t := by
  intro t ht
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  have hw : ∀ k, EngineLam.wfk k (trS s) = true := (fun k => wfk_trS k s)
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_⟩
    all_goals
      simp [WSL, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, iteTC, condTC, ltNC, decNC, eqBC, beqUC, beqNatC, instBC,
        deqUC, deqNC, natBeqC, instBU, AddOne.L1, Engine.apps, hw,
        Bridge.Real.NanoLDen.ltC, Bridge.Real.NanoLDen.decC, Bridge.Real.NanoLDen.bleC, Bridge.Real.NanoLDen.natModC,
        Bridge.Real.NanoLDen.litC, Bridge.Real.NanoLDen.u64ofC, Bridge.Real.NanoLDen.boolC, Bridge.Real.NanoLDen.boolTy,
        Bridge.Real.NanoDen.ofNatNatC, Bridge.Real.NanoDen.u64C, Bridge.Real.Tiny.natC, Bridge.Real.NanoDen.ofNatC,
        Bridge.Real.NanoDen.u64C, EngineLam.wfk]

theorem auxEqs_WSL (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X) :
    ∀ t ∈ auxEqs sig k d i Γ x, WSL t := by
  fun_induction auxEqs sig k d i Γ x
  case case1 =>
    rename_i ih2 ih1; intro t ht; rw [List.mem_append] at ht
    rcases ht with h | h
    · exact ih2 t h
    · split at h
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact WSL_auxThm _ _ _ _
          · exact ih1 _ t h
        · simp at h
      · simp at h
  case case2 =>
    rename_i ih2 ih1; intro t ht; rw [List.mem_append] at ht
    rcases ht with h | h
    · exact ih2 t h
    · split at h
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact WSL_casesThm _ _ _ _ _ _
          · exact ih1 _ _ t h
        · simp at h
      · simp at h
  case case3 =>
    rename_i ih3 ih2 ih1; intro t ht; rw [List.mem_append] at ht
    rcases ht with h | h
    · exact ih3 t h
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact WSL_auxThm _ _ _ _
        rcases List.mem_cons.1 h with rfl | h
        · exact WSL_auxThm _ _ _ _
        simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · exact WSL_iteThms _ t h
        · exact ih2 t h
        · exact ih1 t h
      · simp at h
  case case4 =>
    rename_i ih2 ih1; intro t ht; rw [List.mem_append] at ht
    rcases ht with h | h
    · exact ih2 t h
    · exact ih1 t h
  case case5 => intro t ht; simp at ht

/-- the wfk facts `auxStepB` needs; the rhs scope is the one input not derivable from NGood (it is `wfk_N`
at every aux node, which needs the `XOK` of that node's subterm). -/
theorem auxEqs_wfk (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X)
    (hR : ∀ t ∈ auxEqs sig k d i Γ x, EngineLam.wfk t.Ts.length t.rhs = true) :
    ∀ t ∈ auxEqs sig k d i Γ x, EngineLam.wfk 0 t.S = true ∧ EngineLam.wfk t.Ts.length t.lhs = true ∧
      EngineLam.wfk t.Ts.length t.rhs = true :=
  fun t ht => ⟨(auxEqs_WSL sig k d i Γ x t ht).1, (auxEqs_WSL sig k d i Γ x t ht).2, hR t ht⟩

end Bridge.Close

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine

/-- rhs / lhs / Ts / S scope from `Thm.ok` (which every program eq has at closeTab: `thmOk_close`) -/
theorem wfk_of_thmOk {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} {t : Thm} (h : t.ok tab eqs K = true) :
    EngineLam.wfk t.Ts.length t.rhs = true ∧ EngineLam.wfk t.Ts.length t.lhs = true ∧ EngineLam.wfk 0 t.S = true ∧
      ∀ T ∈ t.Ts, EngineLam.wfk 0 T = true := by
  simp only [Thm.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, hS⟩, hl⟩, hr⟩, -⟩, -⟩, -⟩ := h
  exact ⟨TySubst.sc_wfk hr, TySubst.sc_wfk hl, TySubst.sc_wfk hS, fun T hT' => TySubst.sc_wfk (hT T hT')⟩

end Bridge.Close
