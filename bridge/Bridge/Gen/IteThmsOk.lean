import Bridge.Gen.ThmOk
namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases

theorem itm_subst (done : List Expr) (s : Sh) : substB done (inst [] [] (trS s)) = trS s := by
  rw [inst_nil (k := 0) (GenIte.sc_trS s), GenIte.trS_sub]

def itmSort : Sh → Expr
  | .p _ _ => .sort (.max (.succ .zero) (.succ .zero))
  | _ => .sort AddOne.L1

theorem itmSortOk (s : Sh) :
    (itmSort s == Expr.sort AddOne.L1 || fragEqs.contains (itmSort s, Expr.sort AddOne.L1)) = true := by
  cases s <;> simp only [itmSort] <;> decide +kernel

set_option maxRecDepth 100000 in
theorem itm_inf_trS {ph : List (Name × Head)} {Γ' : List Expr} :
    ∀ s : Sh, flatSh s = true → Inf (fragTab ph) fragEqs Γ' (trS s) (itmSort s)
  | .uw, _ => .of (k := 10) rfl
  | .nt, _ => .of (k := 10) rfl
  | .ls, _ => .of (k := 10) rfl
  | .bf, _ => .of (k := 10) rfl
  | .p a b, h => by
    have hab : flatSh a = true ∧ flatSh b = true := by simpa [flatSh] using h
    rw [GenIte.trS_p]
    refine inf_apps (h := _) rfl rfl ?_ ?_
    · refine chk_consB (itm_inf_trS a hab.1) ?_ (chk_consB (itm_inf_trS b hab.2) ?_ chk_nil)
      · exact itmSortOk _
      · exact itmSortOk _
    · simp only [itmSort]; rfl

set_option maxRecDepth 100000 in
theorem itm_ite {ph : List (Name × Head)} {Γ : List Expr} {s : Sh} {c d t e : Expr}
    (hfl : flatSh s = true) (hc : Inf (fragTab ph) fragEqs Γ c (.sort .zero))
    (hd : Inf (fragTab ph) fragEqs Γ d (.app (.const (NanoDen.nm "Decidable") []) c))
    (ht : Inf (fragTab ph) fragEqs Γ t (trS s)) (he : Inf (fragTab ph) fragEqs Γ e (trS s)) :
    Inf (fragTab ph) fragEqs Γ (GenNorm.iteTC (trS s) c d t e) (trS s) := by
  refine inf_apps (h := _) rfl rfl ?_ ?_
  · refine chk_consB (itm_inf_trS s hfl) (itmSortOk s) ?_
    refine chk_consB hc rfl ?_
    refine chk_consB hd (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    refine chk_consB ht (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    refine chk_consB he (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    exact chk_nil
  · rfl

set_option maxRecDepth 100000 in
theorem itm_cond {ph : List (Name × Head)} {Γ : List Expr} {s : Sh} {c t e : Expr}
    (hfl : flatSh s = true) (hc : Inf (fragTab ph) fragEqs Γ c Real.NanoLDen.boolTy)
    (ht : Inf (fragTab ph) fragEqs Γ t (trS s)) (he : Inf (fragTab ph) fragEqs Γ e (trS s)) :
    Inf (fragTab ph) fragEqs Γ (GenNorm.condTC (trS s) c t e) (trS s) := by
  refine inf_apps (h := _) rfl rfl ?_ ?_
  · refine chk_consB (itm_inf_trS s hfl) (itmSortOk s) ?_
    refine chk_consB hc rfl ?_
    refine chk_consB ht (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    refine chk_consB he (by simp only [Bool.or_eq_true, beq_iff_eq]; left; rfl) ?_
    exact chk_nil
  · rfl

theorem itm_sc (s : Sh) (k : Nat) : sc k (trS s) = true := sc_mono (Nat.zero_le _) (GenIte.sc_trS s)

set_option maxRecDepth 100000 in
theorem iteThms_ok {ph : List (Name × Head)} {s : Sh} (hs : flatSh s = true) :
    ∀ t ∈ iteThms s, ∃ K0, ∀ K, K0 ≤ K → t.ok (fragTab ph) fragEqs K = true := by
  have sc0 := GenIte.sc_trS s
  have sck : ∀ k, sc k (trS s) = true := itm_sc s
  have hT : ∀ Γ', TyE (fragTab ph) fragEqs Γ' (trS s) (.sort AddOne.L1) := fun Γ' =>
    tyE_of (itm_inf_trS s hs) (itmSortOk s)
  have bv : ∀ {Γ : List Expr} {i : Nat} {T : Expr}, Γ[i]? = some T → Inf (fragTab ph) fragEqs Γ (.bvar i) T :=
    fun h => inf_bvar h
  intro t ht
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · refine thmOk_of ?_ ?_ ?_ ?_ (hT _) ?_ ?_
    · simp [iteLtT, sc0, sc]; try decide +kernel
    · simp [iteLtT, sc0]
    · simp [iteLtT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · simp [iteLtT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · exact tyE_exact (itm_ite hs (.of (k := 20) rfl) (.of (k := 20) rfl) (bv rfl) (bv rfl))
    · exact tyE_exact (itm_cond hs (.of (k := 20) rfl) (bv rfl) (bv rfl))
  · refine thmOk_of ?_ ?_ ?_ ?_ (hT _) ?_ ?_
    · simp [condTT, sc0, sc]; try decide +kernel
    · simp [condTT, sc0]
    · simp [condTT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · simp [condTT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · exact tyE_exact (itm_cond hs (.of (k := 20) rfl) (bv rfl) (bv rfl))
    · exact tyE_exact (bv rfl)
  · refine thmOk_of ?_ ?_ ?_ ?_ (hT _) ?_ ?_
    · simp [condFT, sc0, sc]; try decide +kernel
    · simp [condFT, sc0]
    · simp [condFT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · simp [condFT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · exact tyE_exact (itm_cond hs (.of (k := 20) rfl) (bv rfl) (bv rfl))
    · exact tyE_exact (bv rfl)
  · refine thmOk_of ?_ ?_ ?_ ?_ (hT _) ?_ ?_
    · simp [iteLtNT, sc0, sc]; try decide +kernel
    · simp [iteLtNT, sc0]
    · simp [iteLtNT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · simp [iteLtNT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · exact tyE_exact (itm_ite hs (.of (k := 20) rfl) (.of (k := 20) rfl) (bv rfl) (bv rfl))
    · exact tyE_exact (itm_cond hs (.of (k := 20) rfl) (bv rfl) (bv rfl))
  · refine thmOk_of ?_ ?_ ?_ ?_ (hT _) ?_ ?_
    · simp [iteBeqT, sc0, sc]; try decide +kernel
    · simp [iteBeqT, sc0]
    · simp [iteBeqT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · simp [iteBeqT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · exact tyE_exact (itm_ite hs (.of (k := 20) rfl) (.of (k := 20) rfl) (bv rfl) (bv rfl))
    · exact tyE_exact (itm_cond hs (.of (k := 20) rfl) (bv rfl) (bv rfl))
  · refine thmOk_of ?_ ?_ ?_ ?_ (hT _) ?_ ?_
    · simp [iteBeqNT, sc0, sc]; try decide +kernel
    · simp [iteBeqNT, sc0]
    · simp [iteBeqNT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · simp [iteBeqNT, sc, Engine.apps, iteTC, condTC, sck]; try decide +kernel
    · exact tyE_exact (itm_ite hs (.of (k := 20) rfl) (.of (k := 20) rfl) (bv rfl) (bv rfl))
    · exact tyE_exact (itm_cond hs (.of (k := 20) rfl) (bv rfl) (bv rfl))
end Bridge.Gen.InferN
