import Bridge.Close.FullWf
import Bridge.Close.Kinds

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

theorem wfk_liftE (d : Nat) : ∀ (e : Expr) (c k : Nat), EngineLam.wfk k e = true →
    EngineLam.wfk (k + d) (Gen.liftE d c e) = true
  | .bvar i, c, k, h => by
    simp only [EngineLam.wfk, decide_eq_true_eq] at h
    simp only [Gen.liftE]; split <;> simp [EngineLam.wfk] <;> omega
  | .app f a, c, k, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h
    simp only [Gen.liftE, EngineLam.wfk, Bool.and_eq_true]
    exact ⟨wfk_liftE d f c k h.1, wfk_liftE d a c k h.2⟩
  | .lam t b m, c, k, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h
    simp only [Gen.liftE, EngineLam.wfk, Bool.and_eq_true]
    refine ⟨wfk_liftE d t c k h.1, ?_⟩
    have := wfk_liftE d b (c + 1) (k + 1) h.2
    rwa [show k + 1 + d = k + d + 1 by omega] at this
  | .forallE t b m, c, k, h => by
    simp only [EngineLam.wfk, Bool.and_eq_true] at h
    simp only [Gen.liftE, EngineLam.wfk, Bool.and_eq_true]
    refine ⟨wfk_liftE d t c k h.1, ?_⟩
    have := wfk_liftE d b (c + 1) (k + 1) h.2
    rwa [show k + 1 + d = k + d + 1 by omega] at this
  | .sort _, _, _, h => by simp [Gen.liftE, EngineLam.wfk]
  | .const _ _, _, _, h => by simp [Gen.liftE, EngineLam.wfk]
  | .lit (.natVal _), _, _, h => by simp [Gen.liftE, EngineLam.wfk]
  | .proj _ _ e, c, k, h => by
    simp only [Gen.liftE]
    exact wfk_mono (Nat.le_add_right k d) h
  | e@(.lit (.strVal _)), _, _, h => by simp [EngineLam.wfk] at h
  | e@(.letE ..), _, _, h => by simp [EngineLam.wfk] at h

theorem ecl_liftE (d : Nat) : ∀ (e : Expr) (c : Nat), ecl e = true → ecl (Gen.liftE d c e) = true
  | .bvar i, c, _ => by simp [Gen.liftE, ecl]
  | .app f a, c, h => by
    simp only [ecl, Bool.and_eq_true] at h
    simp only [Gen.liftE, ecl, Bool.and_eq_true]
    exact ⟨ecl_liftE d f c h.1, ecl_liftE d a c h.2⟩
  | .lam t b m, c, h => by
    simp only [ecl, Bool.and_eq_true] at h
    simp only [Gen.liftE, ecl, Bool.and_eq_true]
    exact ⟨⟨ecl_liftE d t c h.1.1, ecl_liftE d b (c + 1) h.1.2⟩, h.2⟩
  | .forallE t b m, c, h => by
    simp only [ecl, Bool.and_eq_true] at h
    simp only [Gen.liftE, ecl, Bool.and_eq_true]
    exact ⟨⟨ecl_liftE d t c h.1.1, ecl_liftE d b (c + 1) h.1.2⟩, h.2⟩
  | .sort _, _, h => by simpa [Gen.liftE] using h
  | .const _ _, _, h => by simpa [Gen.liftE] using h
  | .lit (.natVal _), _, h => by simp [Gen.liftE, ecl]
  | .lit (.strVal _), _, h => by simp [ecl] at h
  | .letE .., _, h => by simp [ecl] at h
  | .proj .., _, h => by simp [ecl] at h

theorem wfk_apps (k : Nat) : ∀ (l : List Expr) (f : Expr), EngineLam.wfk k f = true →
    (∀ x ∈ l, EngineLam.wfk k x = true) → EngineLam.wfk k (Engine.apps f l) = true
  | [], f, hf, _ => hf
  | a :: l, f, hf, h => wfk_apps k l (.app f a)
      (by simp [EngineLam.wfk, hf, h a List.mem_cons_self])
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem ecl_apps : ∀ (l : List Expr) (f : Expr), ecl f = true →
    (∀ x ∈ l, ecl x = true) → ecl (Engine.apps f l) = true
  | [], f, hf, _ => hf
  | a :: l, f, hf, h => ecl_apps l (.app f a)
      (by simp [ecl, hf, h a List.mem_cons_self])
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem wfk_bvarsE2 (n : Nat) : ∀ x ∈ GenNorm.bvarsE2 n, EngineLam.wfk (n + 2) x = true := by
  induction n with
  | zero => simp [GenNorm.bvarsE2]
  | succ n ih =>
    intro x hx
    simp only [GenNorm.bvarsE2, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [EngineLam.wfk]
    · exact wfk_mono (by omega) (ih x hx)

theorem ecl_bvarsE2 (n : Nat) : ∀ x ∈ GenNorm.bvarsE2 n, ecl x = true := by
  induction n with
  | zero => simp [GenNorm.bvarsE2]
  | succ n ih =>
    intro x hx
    simp only [GenNorm.bvarsE2, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [ecl]
    · exact ih x hx

section cs
variable {envTs : List Expr} {A B S rhs : Expr}

theorem wfk_PTe (hA : EngineLam.wfk 0 A = true) (hB : EngineLam.wfk 0 B = true) :
    EngineLam.wfk 0 (PTe A B) = true := by
  simp [PTe, Engine.apps, EngineLam.wfk, hA, hB]

theorem ecl_PTe (hA : ecl A = true) (hB : ecl B = true) : ecl (PTe A B) = true := by
  simp [PTe, Engine.apps, ecl, hA, hB, zz, lcl]

theorem wfk_caseBody (hA : EngineLam.wfk 0 A = true) (hB : EngineLam.wfk 0 B = true)
    (n : Nat) (hS : EngineLam.wfk (n + 1) S = true) (hr : EngineLam.wfk (n + 2) rhs = true) :
    EngineLam.wfk (n + 1) (caseBody A B S rhs) = true := by
  have hP := wfk_PTe hA hB
  have hlr := wfk_liftE 1 rhs 2 (n + 2) hr
  unfold caseBody
  refine wfk_apps _ _ _ (by simp [EngineLam.wfk]) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact wfk_mono (Nat.zero_le _) hA
  · exact wfk_mono (Nat.zero_le _) hB
  · simp only [EngineLam.wfk, Bool.and_eq_true]
    exact ⟨wfk_mono (Nat.zero_le _) hP, wfk_mono (by omega) hS⟩
  · simp [EngineLam.wfk]
  · simp only [EngineLam.wfk, Bool.and_eq_true]
    refine ⟨wfk_mono (Nat.zero_le _) hA, wfk_mono (Nat.zero_le _) hB, ?_⟩
    exact hlr

theorem ecl_caseBody (hA : ecl A = true) (hB : ecl B = true) (hS : ecl S = true) (hr : ecl rhs = true) :
    ecl (caseBody A B S rhs) = true := by
  have hP := ecl_PTe hA hB
  have hlr := ecl_liftE 1 rhs 2 hr
  unfold caseBody
  refine ecl_apps _ _ (by simp [ecl, lcl, pcL, L1]) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact hA
  · exact hB
  · simp [ecl, hP, hS]
  · simp [ecl]
  · simp [ecl, hA, hB, hlr]

end cs

section cs2
variable {envTs : List Expr} {A B S rhs : Expr} {k : Name}

theorem wfk_cs_lam (hE : ∀ T ∈ envTs, EngineLam.wfk 0 T = true)
    (hA : EngineLam.wfk 0 A = true) (hB : EngineLam.wfk 0 B = true)
    (hS : EngineLam.wfk (envTs.length + 1) S = true) (hr : EngineLam.wfk (envTs.length + 2) rhs = true) :
    EngineLam.wfk 0 (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true := by
  refine wfk_lamV_aux _ 0 ?_ ?_
  · intro T hT
    rcases List.mem_append.1 hT with h | h
    · exact hE T h
    · simp only [List.mem_singleton] at h; subst h; exact wfk_PTe hA hB
  · simpa [Nat.add_comm, Nat.add_assoc] using wfk_caseBody hA hB envTs.length hS hr

theorem wfk_cs_pi (hE : ∀ T ∈ envTs, EngineLam.wfk 0 T = true)
    (hA : EngineLam.wfk 0 A = true) (hB : EngineLam.wfk 0 B = true)
    (hS : EngineLam.wfk (envTs.length + 1) S = true) :
    EngineLam.wfk 0 (piV (envTs ++ [PTe A B]) S) = true := by
  refine wfk_piV_aux _ 0 ?_ ?_
  · intro T hT
    rcases List.mem_append.1 hT with h | h
    · exact hE T h
    · simp only [List.mem_singleton] at h; subst h; exact wfk_PTe hA hB
  · simpa [Nat.add_comm, Nat.add_assoc] using hS

theorem wfk_cs_stmt (hE : ∀ T ∈ envTs, EngineLam.wfk 0 T = true)
    (hA : EngineLam.wfk 0 A = true) (hB : EngineLam.wfk 0 B = true)
    (hS : EngineLam.wfk (envTs.length + 1) S = true) (hr : EngineLam.wfk (envTs.length + 2) rhs = true) :
    EngineLam.wfk 0 (csStmt envTs A B S rhs k) = true := by
  unfold csStmt
  refine wfk_piV_aux _ 0 ?_ ?_
  · intro T hT
    rcases List.mem_append.1 hT with h | h
    · exact hE T h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
  · have hn : 0 + (envTs ++ [A, B]).length = envTs.length + 2 := by simp
    rw [hn]
    have hlhs : EngineLam.wfk (envTs.length + 2)
        (Engine.apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)])) = true := by
      refine wfk_apps _ _ _ (by simp [EngineLam.wfk]) ?_
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact wfk_bvarsE2 _ x h
      · simp only [List.mem_singleton] at h; subst h
        simp [mkTe, Engine.apps, EngineLam.wfk, wfk_mono (Nat.zero_le (envTs.length + 2)) hA,
          wfk_mono (Nat.zero_le (envTs.length + 2)) hB]
    simp [eqE, EngineLam.wfk, hlhs, hr, wfk_mono (by omega : envTs.length + 1 ≤ envTs.length + 2) hS]

theorem ecl_cs_lam (hE : ∀ T ∈ envTs, ecl T = true) (hA : ecl A = true) (hB : ecl B = true)
    (hS : ecl S = true) (hr : ecl rhs = true) :
    ecl (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true := by
  refine ecl_lamV _ ?_ (ecl_caseBody hA hB hS hr)
  intro T hT
  rcases List.mem_append.1 hT with h | h
  · exact hE T h
  · simp only [List.mem_singleton] at h; subst h; exact ecl_PTe hA hB

theorem ecl_cs_pi (hE : ∀ T ∈ envTs, ecl T = true) (hA : ecl A = true) (hB : ecl B = true)
    (hS : ecl S = true) : ecl (piV (envTs ++ [PTe A B]) S) = true := by
  refine ecl_piV _ ?_ hS
  intro T hT
  rcases List.mem_append.1 hT with h | h
  · exact hE T h
  · simp only [List.mem_singleton] at h; subst h; exact ecl_PTe hA hB

theorem ecl_cs_stmt (hE : ∀ T ∈ envTs, ecl T = true) (hA : ecl A = true) (hB : ecl B = true)
    (hS : ecl S = true) (hr : ecl rhs = true) : ecl (csStmt envTs A B S rhs k) = true := by
  unfold csStmt
  refine ecl_piV _ ?_ ?_
  · intro T hT
    rcases List.mem_append.1 hT with h | h
    · exact hE T h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
  · have hlhs : ecl (Engine.apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)])) = true := by
      refine ecl_apps _ _ (by simp [ecl]) ?_
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact ecl_bvarsE2 _ x h
      · simp only [List.mem_singleton] at h; subst h
        simp [mkTe, Engine.apps, ecl, hA, hB, zz, lcl]
    simp [eqE, ecl, hlhs, hr, hS, L1, lcl]

/-- the six conjuncts of `csB` (as Bool `&&`), from component hypotheses -/
theorem cs_wf_all (hE : ∀ T ∈ envTs, EngineLam.wfk 0 T = true ∧ ecl T = true)
    (hAw : EngineLam.wfk 0 A = true) (hAe : ecl A = true)
    (hBw : EngineLam.wfk 0 B = true) (hBe : ecl B = true)
    (hSw : EngineLam.wfk (envTs.length + 1) S = true) (hSe : ecl S = true)
    (hrw : EngineLam.wfk (envTs.length + 2) rhs = true) (hre : ecl rhs = true) :
    EngineLam.wfk 0 (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true ∧
    EngineLam.wfk 0 (piV (envTs ++ [PTe A B]) S) = true ∧
    EngineLam.wfk 0 (csStmt envTs A B S rhs k) = true ∧
    ecl (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true ∧
    ecl (piV (envTs ++ [PTe A B]) S) = true ∧
    ecl (csStmt envTs A B S rhs k) = true :=
  ⟨wfk_cs_lam (fun T h => (hE T h).1) hAw hBw hSw hrw, wfk_cs_pi (fun T h => (hE T h).1) hAw hBw hSw,
   wfk_cs_stmt (fun T h => (hE T h).1) hAw hBw hSw hrw,
   ecl_cs_lam (fun T h => (hE T h).2) hAe hBe hSe hre, ecl_cs_pi (fun T h => (hE T h).2) hAe hBe hSe,
   ecl_cs_stmt (fun T h => (hE T h).2) hAe hBe hSe hre⟩

end cs2

end Bridge.Close
