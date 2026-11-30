/- Bridge.Close.FullCsSyn: scope (`wfk`) and level-closedness (`ecl`) of the three terms of a `cases` record. -/
import Bridge.Close.FullAux
import Bridge.Close.FullAuxCs

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem wfk_apps_cs : ∀ (as : List Expr) (f : Expr) (k : Nat),
    EngineLam.wfk k (Engine.apps f as) = true ↔ EngineLam.wfk k f = true ∧ ∀ a ∈ as, EngineLam.wfk k a = true
  | [], f, k => by simp [Engine.apps]
  | a :: as, f, k => by
    rw [show Engine.apps f (a :: as) = Engine.apps (.app f a) as from rfl, wfk_apps_cs as]
    simp [EngineLam.wfk]; grind

theorem wfk_liftE_cs (d : Nat) : ∀ (e : Expr) (c n : Nat), EngineLam.wfk n e = true →
    EngineLam.wfk (n + d) (Gen.liftE d c e) = true
  | .bvar i, c, n, h => by
    simp only [EngineLam.wfk, decide_eq_true_eq] at h
    simp only [Gen.liftE, EngineLam.wfk, decide_eq_true_eq]; split <;> omega
  | .app f a, c, n, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h
    simp only [Gen.liftE, EngineLam.wfk, Bool.and_eq_true]
    exact ⟨wfk_liftE_cs d f c n h.1, wfk_liftE_cs d a c n h.2⟩
  | .lam t b m, c, n, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h
    simp only [Gen.liftE, EngineLam.wfk, Bool.and_eq_true]
    refine ⟨wfk_liftE_cs d t c n h.1, ?_⟩
    have := wfk_liftE_cs d b (c + 1) (n + 1) h.2
    rwa [show n + 1 + d = n + d + 1 by omega] at this
  | .forallE t b m, c, n, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h
    simp only [Gen.liftE, EngineLam.wfk, Bool.and_eq_true]
    refine ⟨wfk_liftE_cs d t c n h.1, ?_⟩
    have := wfk_liftE_cs d b (c + 1) (n + 1) h.2
    rwa [show n + 1 + d = n + d + 1 by omega] at this
  | .proj _ _ e, c, n, h => by
    simp only [Gen.liftE]; exact wfk_mono (by omega) h
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .lit (.natVal _), _, _, _ => rfl
  | .fvar .., _, _, h => by simp [EngineLam.wfk] at h
  | .letE .., _, _, h => by simp [EngineLam.wfk] at h
  | .lit (.strVal _), _, _, h => by simp [EngineLam.wfk] at h

theorem GP_liftE_cs (d : Nat) : ∀ (e : Expr) (c : Nat), GP e → GP (Gen.liftE d c e)
  | .bvar i, c, _ => by simp only [Gen.liftE]; exact GP_bvar _
  | .app f a, c, h => by
    rw [GP_app] at h; simp only [Gen.liftE]; rw [GP_app]
    exact ⟨GP_liftE_cs d f c h.1, GP_liftE_cs d a c h.2⟩
  | .lam t b m, c, h => by
    have hm : m.pw = .never := by
      have := h.1; simp only [ecl, Bool.and_eq_true] at this; simpa using this.2
    have hm' : m = ⟨.never⟩ := by cases m; simp_all
    subst hm'
    rw [GP_lam] at h; simp only [Gen.liftE]; rw [GP_lam]
    exact ⟨GP_liftE_cs d t c h.1, GP_liftE_cs d b (c + 1) h.2⟩
  | .forallE t b m, c, h => by
    have hm : m.pw = .never := by
      have := h.1; simp only [ecl, Bool.and_eq_true] at this; simpa using this.2
    have hm' : m = ⟨.never⟩ := by cases m; simp_all
    subst hm'
    rw [GP_pi] at h; simp only [Gen.liftE]; rw [GP_pi]
    exact ⟨GP_liftE_cs d t c h.1, GP_liftE_cs d b (c + 1) h.2⟩
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .lit (.natVal _), _, h => h
  | .fvar .., _, h => by simp [GP, ecl] at h
  | .letE .., _, h => by simp [GP, ecl] at h
  | .lit (.strVal _), _, h => by simp [GP, ecl] at h
  | .proj .., _, h => by simp [GP, ecl] at h

theorem wfk_bvarsE2_cs : ∀ n, ∀ e ∈ bvarsE2 n, EngineLam.wfk (n + 2) e = true
  | 0, e, h => by simp [bvarsE2] at h
  | n + 1, e, h => by
    simp only [bvarsE2, List.mem_cons] at h
    rcases h with rfl | h
    · simp [EngineLam.wfk]
    · exact wfk_mono (by omega) (wfk_bvarsE2_cs n e h)

theorem cs_syn {envTs : List Expr} {A B S rhs : Expr} (k : Name)
    (hT : ∀ T ∈ envTs, GP T ∧ ∀ j, EngineLam.wfk j T = true)
    (hA : GP A ∧ ∀ j, EngineLam.wfk j A = true) (hB : GP B ∧ ∀ j, EngineLam.wfk j B = true)
    (hS : GP S ∧ ∀ j, EngineLam.wfk j S = true)
    (hr : GP rhs) (hwr : EngineLam.wfk (envTs.length + 2) rhs = true) :
    EngineLam.wfk 0 (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true ∧
    EngineLam.wfk 0 (piV (envTs ++ [PTe A B]) S) = true ∧
    EngineLam.wfk 0 (csStmt envTs A B S rhs k) = true ∧
    ecl (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true ∧
    ecl (piV (envTs ++ [PTe A B]) S) = true ∧
    ecl (csStmt envTs A B S rhs k) = true := by
  have hzz : zz.all lcl = true := by decide
  have hpc : pcL.all lcl = true := by decide
  have hL1 : lcl L1 = true := by decide
  have hGPT : GP (PTe A B) := by
    unfold PTe; rw [GP_apps]
    exact ⟨GP_const.2 hzz, by intro a ha; simp at ha; rcases ha with rfl | rfl <;> first | exact hA.1 | exact hB.1⟩
  have hwPT : ∀ j, EngineLam.wfk j (PTe A B) = true := by
    intro j; unfold PTe; rw [wfk_apps_cs]
    refine ⟨rfl, ?_⟩
    intro a ha; simp at ha; rcases ha with rfl | rfl <;> first | exact hA.2 j | exact hB.2 j
  have hGPTs : ∀ T ∈ envTs ++ [PTe A B], GP T := by
    intro T h; rcases List.mem_append.1 h with h | h
    · exact (hT T h).1
    · simp at h; subst h; exact hGPT
  have hwTs : ∀ T ∈ envTs ++ [PTe A B], ∀ j, EngineLam.wfk j T = true := by
    intro T h; rcases List.mem_append.1 h with h | h
    · exact (hT T h).2
    · simp at h; subst h; exact hwPT
  have hlen : (envTs ++ [PTe A B]).length = envTs.length + 1 := by simp
  have hGPlift : GP (Gen.liftE 1 2 rhs) := GP_liftE_cs 1 rhs 2 hr
  have hGPcb : GP (caseBody A B S rhs) := by
    unfold caseBody; rw [GP_apps]
    refine ⟨GP_const.2 hpc, ?_⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hA.1
    · exact hB.1
    · rw [GP_lam]; exact ⟨hGPT, hS.1⟩
    · exact GP_bvar _
    · rw [GP_lam, GP_lam]; exact ⟨hA.1, hB.1, hGPlift⟩
  have hwcb : EngineLam.wfk (0 + (envTs ++ [PTe A B]).length) (caseBody A B S rhs) = true := by
    rw [hlen]
    have hw := wfk_liftE_cs 1 rhs 2 _ hwr
    unfold caseBody; rw [wfk_apps_cs]
    refine ⟨rfl, ?_⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hA.2 _
    · exact hB.2 _
    · simp only [EngineLam.wfk, Bool.and_eq_true]; exact ⟨hwPT _, hS.2 _⟩
    · simp [EngineLam.wfk]
    · simp only [EngineLam.wfk, Bool.and_eq_true]
      refine ⟨hA.2 _, hB.2 _, ?_⟩
      have := hw; rwa [show envTs.length + 2 + 1 = 0 + (envTs.length + 1) + 2 by omega] at this
  have hGPst : GP (csStmt envTs A B S rhs k) := by
    unfold csStmt; rw [GP_piV]
    refine ⟨?_, ?_⟩
    · intro T h; rcases List.mem_append.1 h with h | h
      · exact (hT T h).1
      · simp at h; rcases h with rfl | rfl <;> first | exact hA.1 | exact hB.1
    · refine GP_eqE hL1 hS.1 ?_ hr
      rw [GP_apps]
      refine ⟨GP_const.2 (by decide), ?_⟩
      intro a ha; rcases List.mem_append.1 ha with ha | ha
      · exact GP_bvarsE2 _ a ha
      · simp at ha; subst ha
        unfold mkTe; rw [GP_apps]
        refine ⟨GP_const.2 hzz, ?_⟩
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          first | exact hA.1 | exact hB.1 | exact GP_bvar _ | exact GP_bvar _
  have hwst : EngineLam.wfk 0 (csStmt envTs A B S rhs k) = true := by
    unfold csStmt
    refine wfk_piVk _ 0 ?_ ?_
    · intro T h; rcases List.mem_append.1 h with h | h
      · exact (hT T h).2
      · simp at h; rcases h with rfl | rfl <;> first | exact hA.2 | exact hB.2
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have hlen2 : 0 + (envTs.length + (0 + 1 + 1)) = envTs.length + 2 := by omega
      simp only [eqE, EngineLam.wfk, Bool.and_eq_true]
      rw [hlen2]
      refine ⟨⟨⟨trivial, hS.2 _⟩, ?_⟩, hwr⟩
      rw [wfk_apps_cs]
      refine ⟨rfl, ?_⟩
      intro a ha; rcases List.mem_append.1 ha with ha | ha
      · exact wfk_bvarsE2_cs _ a ha
      · simp at ha; subst ha
        unfold mkTe; rw [wfk_apps_cs]
        refine ⟨rfl, ?_⟩
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact hA.2 _
        · exact hB.2 _
        · simp [EngineLam.wfk]
        · simp [EngineLam.wfk]
  refine ⟨wfk_lamVk _ 0 hwTs hwcb, ?_, hwst, ((GP_lamV _ _).2 ⟨hGPTs, hGPcb⟩).1,
    ((GP_piV _ _).2 ⟨hGPTs, hS.1⟩).1, hGPst.1⟩
  exact wfk_piVk _ 0 hwTs (by rw [hlen]; exact wfk_mono (by omega) (hS.2 0))

end Bridge.Close
