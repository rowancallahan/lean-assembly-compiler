/- Bridge.Close.NGood (T6, syntactic half): `tr`, `trS`, the normalizer `N` and the aux equations satisfy the
syntactic Bool conditions (`ecl`, `lf`, `letFree`, `wfk`) the CLOSE-B checks ask of them, for all inputs. -/
import Bridge.Close.Kinds
import Bridge.Gen.XshOk

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- the three syntactic conditions together -/
def GP (e : Expr) : Prop := ecl e = true ∧ lf e = true ∧ letFree e = true

theorem GP_app {f a : Expr} : GP (.app f a) ↔ GP f ∧ GP a := by
  simp only [GP, ecl, lf, letFree, Bool.and_eq_true]; grind
theorem GP_bvar (i : Nat) : GP (.bvar i) := by simp [GP, ecl, lf, letFree]
theorem GP_lit (k : Nat) : GP (.lit (.natVal k)) := by simp [GP, ecl, lf, letFree]
theorem GP_const {n : Name} {us : List Level} : GP (.const n us) ↔ us.all lcl = true := by
  simp [GP, ecl, lf, letFree]
theorem GP_lam {t b : Expr} : GP (.lam t b ⟨.never⟩) ↔ GP t ∧ GP b := by
  simp only [GP, ecl, lf, letFree, Bool.and_eq_true]; simp; grind
theorem GP_pi {t b : Expr} : GP (.forallE t b ⟨.never⟩) ↔ GP t ∧ GP b := by
  simp only [GP, ecl, lf, letFree, Bool.and_eq_true]; simp; grind

theorem lcl_trLevel : ∀ k, lcl (trLevel k) = true
  | 0 => rfl
  | k + 1 => by simp [trLevel, lcl, lcl_trLevel k]

theorem GP_tr : ∀ x, GP (tr x)
  | .bv i => GP_bvar i
  | .c n ls => by
    simp only [tr, GP_const, List.all_eq_true, List.mem_map]
    rintro _ ⟨k, _, rfl⟩; exact lcl_trLevel k
  | .app f a => by simp only [tr, GP_app]; exact ⟨GP_tr f, GP_tr a⟩
  | .lam t b => by simp only [tr, GP_lam]; exact ⟨GP_tr t, GP_tr b⟩
  | .pi t b => by simp only [tr, GP_pi]; exact ⟨GP_tr t, GP_tr b⟩
  | .lt _ t v b => by simp only [tr, GP_app, GP_lam]; exact ⟨⟨GP_tr t, GP_tr b⟩, GP_tr v⟩
  | .nat k => GP_lit k

theorem ecl_tr (x : X) : ecl (tr x) = true := (GP_tr x).1
theorem lfE_tr (x : X) : lf (tr x) = true := (GP_tr x).2.1
theorem letFree_tr (x : X) : letFree (tr x) = true := (GP_tr x).2.2

theorem GP_trS (s : Sh) : GP (trS s) := GP_tr _
theorem ecl_trS (s : Sh) : ecl (trS s) = true := (GP_trS s).1
theorem lfE_trS (s : Sh) : lf (trS s) = true := (GP_trS s).2.1
theorem letFree_trS (s : Sh) : letFree (trS s) = true := (GP_trS s).2.2

theorem wfk_trS : ∀ (k : Nat) (s : Sh), EngineLam.wfk k (trS s) = true
  | k, .uw => by simp [trS, shTy, tr, trName, splitDots, EngineLam.wfk, ExprSpec.U]
  | k, .bf => by simp [trS, shTy, tr, EngineLam.wfk]
  | k, .ls => by simp [trS, shTy, tr, EngineLam.wfk]
  | k, .nt => by simp [trS, shTy, tr, EngineLam.wfk]
  | k, .p a b => by
    have := wfk_trS k a; have := wfk_trS k b
    simp_all [trS, shTy, tr, EngineLam.wfk, ExprSpec.apps]

/-! ### closure lemmas -/

theorem GP_apps : ∀ (as : List Expr) (f : Expr), GP (Engine.apps f as) ↔ GP f ∧ ∀ a ∈ as, GP a
  | [], f => by simp [Engine.apps]
  | a :: as, f => by
    rw [show Engine.apps f (a :: as) = Engine.apps (.app f a) as from rfl, GP_apps as, GP_app]
    simp; grind

theorem GP_piV : ∀ (Ts : List Expr) (B : Expr), GP (piV Ts B) ↔ (∀ T ∈ Ts, GP T) ∧ GP B
  | [], B => by simp [piV, piN, nev]
  | T :: Ts, B => by
    have := GP_piV Ts B
    have e : piV (T :: Ts) B = .forallE T (piV Ts B) ⟨.never⟩ := rfl
    rw [e, GP_pi, this]; simp; grind

theorem GP_lamV : ∀ (Ts : List Expr) (B : Expr), GP (Gen.lamV Ts B) ↔ (∀ T ∈ Ts, GP T) ∧ GP B
  | [], B => by simp [Gen.lamV]
  | T :: Ts, B => by
    have := GP_lamV Ts B
    rw [show Gen.lamV (T :: Ts) B = .lam T (Gen.lamV Ts B) ⟨.never⟩ from rfl, GP_lam, this]; simp; grind

theorem GP_bvarsE : ∀ n, ∀ e ∈ bvarsE n, GP e
  | 0, e, h => by simp [bvarsE] at h
  | n + 1, e, h => by
    simp only [bvarsE, List.mem_cons] at h
    rcases h with rfl | h
    · exact GP_bvar _
    · exact GP_bvarsE n e h

theorem GP_bvarsE2 : ∀ n, ∀ e ∈ bvarsE2 n, GP e
  | 0, e, h => by simp [bvarsE2] at h
  | n + 1, e, h => by
    simp only [bvarsE2, List.mem_cons] at h
    rcases h with rfl | h
    · exact GP_bvar _
    · exact GP_bvarsE2 n e h


theorem GP_decOf {nc nd : Expr} (hc : GP nc) (hd : GP nd) : GP (decOf nc nd) := by
  unfold decOf
  split
  · simp_all [GP_app]
  · simp_all [GP_app, GP_const]
  · exact hd

theorem GP_N (d : Name) (i : Nat) (Γ : List Sh) (x : X) : GP (N d i Γ x) := by
  fun_induction N d i Γ x
  case case1 => exact GP_bvar _
  case case2 =>
    simp only [GP_const, List.all_eq_true, List.mem_map]
    rintro _ ⟨k, _, rfl⟩; exact lcl_trLevel k
  case case3 => exact GP_lit _
  case case4 => rename_i t b; rw [GP_lam]; exact ⟨GP_tr t, GP_tr b⟩
  case case5 => rename_i t b; rw [GP_pi]; exact ⟨GP_tr t, GP_tr b⟩
  case case6 =>
    rename_i ih
    simp only [GP_apps, GP_const, List.all_nil, List.mem_append, List.mem_singleton, true_and]
    rintro a (h | rfl)
    · exact GP_bvarsE _ a h
    · exact ih
  case case7 =>
    rename_i ih
    simp only [GP_apps, GP_const, List.all_nil, List.mem_append, List.mem_singleton, true_and]
    rintro a (h | rfl)
    · exact GP_bvarsE _ a h
    · exact ih
  case case8 =>
    rename_i T c dd t a ih2 ih1
    simp only [GP_apps, GP_const, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_⟩
    · simp only [List.all_eq_true, List.mem_map]; rintro _ ⟨k, _, rfl⟩; exact lcl_trLevel k
    · rintro a (rfl | rfl | rfl | rfl | rfl)
      · exact GP_tr _
      · exact ih2
      · exact GP_decOf ih2 ih1
      · rw [GP_apps]; exact ⟨GP_const.2 rfl, GP_bvarsE _⟩
      · rw [GP_apps]; exact ⟨GP_const.2 rfl, GP_bvarsE _⟩
  case case9 => rename_i ih2 ih1; rw [GP_app]; exact ⟨ih2, ih1⟩

theorem ecl_N (d : Name) (i : Nat) (Γ : List Sh) (x : X) : ecl (N d i Γ x) = true := (GP_N d i Γ x).1
theorem lfE_N (d : Name) (i : Nat) (Γ : List Sh) (x : X) : lf (N d i Γ x) = true := (GP_N d i Γ x).2.1
theorem letFree_N (d : Name) (i : Nat) (Γ : List Sh) (x : X) : letFree (N d i Γ x) = true := (GP_N d i Γ x).2.2

/-- scope of the normal form, from the emitter's `XOK` -/
theorem wfk_N {sig : String → Option (List Sh × Sh)} {Γ : List Sh} {x : X} {s : Sh}
    (h : Bridge.Gen.XshOk.XOK sig Γ x s) (d : Name) (i : Nat) : EngineLam.wfk Γ.length (N d i Γ x) = true :=
  Bridge.Real.TySubst.sc_wfk (h.2.2 d i)


/-! ### the aux equations -/

/-- what the CLOSE-B checks ask of a stored equation -/
def QT (t : Thm) : Prop :=
  GP t.rhs ∧ (∀ T ∈ t.Ts, GP T ∧ ∀ k, EngineLam.wfk k T = true) ∧ GP t.S ∧ GP t.stmt

theorem GP_eqE {u : Level} {S a b : Expr} (hu : lcl u = true) (hS : GP S) (ha : GP a) (hb : GP b) :
    GP (eqE u S a b) := by
  simp only [eqE, GP_app, GP_const]; simp [hu, hS, ha, hb]

theorem QT_mk {t : Thm} (hu : lcl t.u = true) (hl : GP t.lhs) (hr : GP t.rhs)
    (hT : ∀ T ∈ t.Ts, GP T ∧ ∀ k, EngineLam.wfk k T = true) (hS : GP t.S) : QT t :=
  ⟨hr, hT, hS, by unfold Thm.stmt; rw [GP_piV]; exact ⟨fun T h => (hT T h).1, GP_eqE hu hS hl hr⟩⟩

theorem QT_auxThm (name : Name) (Ts : List Sh) (S : Sh) {rhs : Expr} (h : GP rhs) : QT (auxThm name Ts S rhs) := by
  refine QT_mk (by simp [auxThm, AddOne.L1, lcl]) ?_ h ?_ (GP_trS S)
  · simp only [auxThm]; rw [GP_apps]; exact ⟨GP_const.2 rfl, GP_bvarsE _⟩
  · simp only [auxThm, List.mem_reverse, List.mem_map]
    rintro _ ⟨s, _, rfl⟩; exact ⟨GP_trS s, fun k => wfk_trS k s⟩

theorem QT_casesThm (name : Name) (Γ : List Sh) (l r S : Sh) {rhs : Expr} (h : GP rhs) :
    QT (casesThm name Γ l r S rhs) := by
  refine QT_mk (by simp [casesThm, AddOne.L1, lcl]) ?_ h ?_ (GP_trS S)
  · simp only [casesThm]; rw [GP_apps]
    refine ⟨GP_const.2 rfl, ?_⟩
    simp only [List.mem_append, List.mem_singleton]
    rintro a (h | rfl)
    · exact GP_bvarsE2 _ a h
    · simp only [pmkC]; rw [GP_apps]
      refine ⟨GP_const.2 rfl, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl | rfl)
      · exact GP_trS _
      · exact GP_trS _
      · exact GP_bvar _
      · exact GP_bvar _
  · simp only [casesThm, List.mem_reverse, List.mem_map]
    rintro _ ⟨s, _, rfl⟩; exact ⟨GP_trS s, fun k => wfk_trS k s⟩

theorem QT_iteThms (s : Sh) : ∀ t ∈ iteThms s, QT t := by
  intro t ht
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  have h := GP_trS s
  have hw : ∀ k, EngineLam.wfk k (trS s) = true := (fun k => wfk_trS k s)
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine QT_mk ?_ ?_ ?_ ?_ h
    all_goals
      simp [iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, iteTC, condTC, ltNC, decNC, eqBC, beqUC, beqNatC, instBC, instBU,
        deqUC, deqNC, natBeqC, GP, ecl, lf, letFree, lcl, AddOne.L1, Engine.apps, hw,
        Bridge.Real.NanoLDen.ltC, Bridge.Real.NanoLDen.decC, Bridge.Real.NanoLDen.bleC, Bridge.Real.NanoLDen.natModC,
        Bridge.Real.NanoLDen.litC, Bridge.Real.NanoLDen.u64ofC, Bridge.Real.NanoLDen.boolC, Bridge.Real.NanoLDen.boolTy,
        Bridge.Real.NanoDen.ofNatNatC, Bridge.Real.NanoDen.u64C, Bridge.Real.Tiny.natC, Bridge.Real.NanoDen.ofNatC,
        Bridge.Real.NanoDen.u64C, EngineLam.wfk, ecl_trS, lfE_trS, letFree_trS]

theorem QT_auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X) :
    ∀ t ∈ auxEqs sig k d i Γ x, QT t := by
  fun_induction auxEqs sig k d i Γ x
  case case1 =>
    rename_i ih2 ih1; intro t ht; rw [List.mem_append] at ht
    rcases ht with h | h
    · exact ih2 t h
    · split at h
      · split at h
        · rcases List.mem_cons.1 h with rfl | h
          · exact QT_auxThm _ _ _ (GP_N ..)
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
          · exact QT_casesThm _ _ _ _ _ (GP_N ..)
          · exact ih1 _ _ t h
        · simp at h
      · simp at h
  case case3 =>
    rename_i ih3 ih2 ih1; intro t ht; rw [List.mem_append] at ht
    rcases ht with h | h
    · exact ih3 t h
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact QT_auxThm _ _ _ (GP_N ..)
        rcases List.mem_cons.1 h with rfl | h
        · exact QT_auxThm _ _ _ (GP_N ..)
        simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · exact QT_iteThms _ t h
        · exact ih2 t h
        · exact ih1 t h
      · simp at h
  case case4 =>
    rename_i ih2 ih1; intro t ht; rw [List.mem_append] at ht
    rcases ht with h | h
    · exact ih2 t h
    · exact ih1 t h
  case case5 => intro t ht; simp at ht

/-- **the aux equations satisfy the syntactic side of the CLOSE-B checks** -/
theorem auxEqs_good (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) (i : Nat) (Γ : List Sh) (x : X) :
    ∀ t ∈ auxEqs sig k d i Γ x, ecl t.rhs = true ∧ lf t.rhs = true ∧ letFree t.rhs = true ∧
      (∀ T ∈ t.Ts, ecl T = true ∧ letFree T = true ∧ ∀ k, EngineLam.wfk k T = true) ∧
      ecl t.S = true ∧ letFree t.S = true ∧ ecl t.stmt = true ∧ letFree t.stmt = true := by
  intro t ht
  obtain ⟨hr, hT, hS, hst⟩ := QT_auxEqs sig k d i Γ x t ht
  exact ⟨hr.1, hr.2.1, hr.2.2, fun T h => ⟨(hT T h).1.1, (hT T h).1.2.2, (hT T h).2⟩, hS.1, hS.2.2, hst.1, hst.2.2⟩

end Bridge.Close
