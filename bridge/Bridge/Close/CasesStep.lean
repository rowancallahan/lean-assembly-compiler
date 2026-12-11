/- Bridge.Close.CasesStep (CLOSE-B): the generator's two records for a `Prod.casesOn` aux equation `t`
(`GenNorm.casesThm`), checker-free:
* the def `kc := λ env (p : A × B). Prod.casesOn A B (λ _. S) p (λ a b. rhs↑)` (`Gen.auxValue`), and
* the theorem `kc.eq : ∀ env a b, kc env (Prod.mk a b) = rhs`, true by `pc_iota_at`.

This file holds the semantic lemmas. The model step is `cases_step` (DefThm.lean). -/
import Bridge.Close.PairAt
import Bridge.Close.StepB

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- the env variables shifted past two binders read back the env -/
theorem den_bvarsE2 {M : Model V env} {φ : LevelParam → Nat} (a b : V) :
    ∀ (xs : List V) (ρ : BVarIdx → V),
      DenL M φ (push b (push a (pushAll xs.reverse ρ))) (GenNorm.bvarsE2 xs.length) xs
  | [], _ => .nil
  | x :: xs, ρ => by
    rw [pushAll_cons]
    show DenL M φ _ (.bvar (xs.length + 2) :: GenNorm.bvarsE2 xs.length) (x :: xs)
    refine .cons ?_ (den_bvarsE2 a b xs (push x ρ))
    have e := pushAll_len (V := V) x ρ xs.reverse
    rw [List.length_reverse] at e
    have hb := Denotes.bvar (cval := M.cval) (env := env) (φ := φ)
      (ρ := push b (push a (pushAll xs.reverse (push x ρ)))) (i := xs.length + 2)
    simp only [push] at hb
    rwa [e] at hb

/-- **a λ-telescope whose body is semantically typed lies in its ∀-type** (closed binder types, closed result) -/
theorem lamV_mem {M : Model V env} {φ : LevelParam → Nat} {body S : Expr} {SV : V}
    (hS : ∀ ρ, Denotes M.cval env φ ρ S SV) :
    ∀ (Ts : List Expr) (ρ : BVarIdx → V), (∀ T ∈ Ts, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A) →
      (∀ xs, MemL M φ Ts xs → ∃ Y, Denotes M.cval env φ (pushAll xs.reverse ρ) body Y ∧ Y ∈ˢ SV) →
      ∃ X P, Denotes M.cval env φ ρ (Gen.lamV Ts body) X ∧ Denotes M.cval env φ ρ (piV Ts S) P ∧ X ∈ˢ P
  | [], ρ, _, hb => by
    obtain ⟨Y, dY, hY⟩ := hb [] .nil
    exact ⟨Y, SV, dY, hS ρ, hY⟩
  | T :: Ts, ρ, hT, hb => by
    obtain ⟨A, hA⟩ := hT T List.mem_cons_self
    have ih : ∀ x, x ∈ˢ A → ∃ X P, Denotes M.cval env φ (push x ρ) (Gen.lamV Ts body) X ∧
        Denotes M.cval env φ (push x ρ) (piV Ts S) P ∧ X ∈ˢ P := fun x hx =>
      lamV_mem hS Ts (push x ρ) (fun T' h => hT T' (List.mem_cons_of_mem _ h))
        (fun xs h => by have := hb (x :: xs) (.cons hA hx h); rwa [pushAll_cons] at this)
    classical
    let F : V → V := fun x => if h : x ∈ˢ A then Classical.choose (ih x h) else empty
    let G : V → V := fun x => if h : x ∈ˢ A then Classical.choose (Classical.choose_spec (ih x h)) else empty
    have hFG : ∀ x (h : x ∈ˢ A), Denotes M.cval env φ (push x ρ) (Gen.lamV Ts body) (F x) ∧
        Denotes M.cval env φ (push x ρ) (piV Ts S) (G x) ∧ F x ∈ˢ G x := fun x h => by
      simp only [F, G, h, dite_true]; exact Classical.choose_spec (Classical.choose_spec (ih x h))
    have hr : regime φ (⟨.never⟩ : BinderMeta).pw ≠ 0 := by rw [EngineLam.regime_never]; exact Nat.one_ne_zero
    refine ⟨_, _, Denotes.lam (m := ⟨.never⟩) (hA ρ) (fun x h => (hFG x h).1) (fun h0 => absurd h0 hr),
      Denotes.pi (m := ⟨.never⟩) (hA ρ) (fun x h => (hFG x h).2.1) (fun h0 => absurd h0 hr), ?_⟩
    exact lamR_mem (fun x h => (hFG x h).2.2)

theorem MemL.append {M : Model V env} {φ : LevelParam → Nat} :
    ∀ {Ts Us : List Expr} {xs ys : List V}, MemL M φ Ts xs → MemL M φ Us ys → MemL M φ (Ts ++ Us) (xs ++ ys)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hA hx h, h' => .cons hA hx (MemL.append h h')

theorem MemL.split2 {M : Model V env} {φ : LevelParam → Nat} {A B : Expr} :
    ∀ {Ts : List Expr} {zs : List V}, MemL M φ (Ts ++ [A, B]) zs →
      ∃ xs a b AV BV, zs = xs ++ [a, b] ∧ MemL M φ Ts xs ∧ (∀ ρ, Denotes M.cval env φ ρ A AV) ∧ a ∈ˢ AV ∧
        (∀ ρ, Denotes M.cval env φ ρ B BV) ∧ b ∈ˢ BV
  | [], _, .cons hA ha (.cons hB hb .nil) => ⟨[], _, _, _, _, rfl, .nil, hA, ha, hB, hb⟩
  | _ :: _, _, .cons hT hx h => by
    obtain ⟨xs, a, b, AV, BV, rfl, hm, hA, ha, hB, hb⟩ := MemL.split2 h
    exact ⟨_ :: xs, a, b, AV, BV, rfl, .cons hT hx hm, hA, ha, hB, hb⟩

omit [SetTheory V] in
theorem pushAll_app2 (xs : List V) (a b : V) (ρ : BVarIdx → V) :
    pushAll (xs ++ [a, b]).reverse ρ = push b (push a (pushAll xs.reverse ρ)) := by
  simp [pushAll]

omit [SetTheory V] in
theorem pushAll_app1 (xs : List V) (a : V) (ρ : BVarIdx → V) :
    pushAll (xs ++ [a]).reverse ρ = push a (pushAll xs.reverse ρ) := by
  simp [pushAll]

omit [SetTheory V] in
theorem insAt2 (p x y : V) (E : BVarIdx → V) : insAt 2 p (push y (push x E)) = push y (push x (push p E)) := by
  funext i
  match i with
  | 0 => simp [insAt, push]
  | 1 => simp [insAt, push]
  | 2 => simp [insAt, push]
  | k + 3 => simp [insAt, push]; intro h; exact absurd h (by simp)

def PTe (A B : Expr) : Expr := Engine.apps (.const (nm "Prod") zz) [A, B]
def mkTe (A B a b : Expr) : Expr := Engine.apps (.const (nm2 "Prod" "mk") zz) [A, B, a, b]
/-- the body of the generator's casesOn aux value (`Gen.auxValue`) -/
def caseBody (A B S rhs : Expr) : Expr :=
  Engine.apps (.const (nm2 "Prod" "casesOn") pcL)
    [A, B, .lam (PTe A B) S ⟨.never⟩, .bvar 0, .lam A (.lam B (Gen.liftE 1 2 rhs) ⟨.never⟩) ⟨.never⟩]

/-- **the casesOn aux body's denotation** -/
theorem caseBody_den {M : Model V env} (hprH : HeadSem M (nm "Prod") GenIte.prodHead) {cC : ConstantInfo}
    (hfC : env.find? (nm2 "Prod" "casesOn") = some cC) (hlpC : cC.toConstantVal.levelParams = pcN)
    (φ : LevelParam → Nat) (E0 : BVarIdx → V) {A B S rhs : Expr} {AV BV SV p : V}
    (dA : ∀ ρ, Denotes M.cval env φ ρ A AV) (dB : ∀ ρ, Denotes M.cval env φ ρ B BV)
    (dS : ∀ ρ, Denotes M.cval env φ ρ S SV) (hlf : lf rhs = true) (R : V → V → V)
    (dR : ∀ x, x ∈ˢ AV → ∀ y, y ∈ˢ BV → Denotes M.cval env φ (push y (push x E0)) rhs (R x y)) :
    Denotes M.cval env φ (push p E0) (caseBody A B S rhs)
      (app (app (app (app (app (CsV M φ) AV) BV) (lamR 1 (PAB M φ AV BV) (fun _ => SV))) p)
        (lamR 1 AV (fun x => lamR 1 BV (fun y => R x y)))) := by
  have hr : regime φ (⟨.never⟩ : BinderMeta).pw = 1 := EngineLam.regime_never φ
  have dC : Denotes M.cval env φ (push p E0) (.const (nm2 "Prod" "casesOn") pcL) (CsV M φ) := by
    have := Denotes.const (cval := M.cval) (φ := φ) (ρ := push p E0) (us := pcL) hfC (by rw [hlpC]; rfl)
    rwa [hlpC] at this
  have dPT : ∀ ρ, Denotes M.cval env φ ρ (PTe A B) (PAB M φ AV BV) := fun ρ =>
    .app (.app (dPr hprH φ ρ) (dA ρ)) (dB ρ)
  have dMot : Denotes M.cval env φ (push p E0) (.lam (PTe A B) S ⟨.never⟩) (lamR 1 (PAB M φ AV BV) (fun _ => SV)) := by
    have := Denotes.lam (cval := M.cval) (env := env) (φ := φ) (ρ := push p E0) (m := ⟨.never⟩) (F := fun _ => SV)
      (dPT _) (fun x _ => dS _) (fun h0 => by rw [hr] at h0; cases h0)
    rwa [hr] at this
  have dF : Denotes M.cval env φ (push p E0) (.lam A (.lam B (Gen.liftE 1 2 rhs) ⟨.never⟩) ⟨.never⟩)
      (lamR 1 AV (fun x => lamR 1 BV (fun y => R x y))) := by
    have := Denotes.lam (cval := M.cval) (env := env) (φ := φ) (ρ := push p E0) (m := ⟨.never⟩)
      (F := fun x => lamR 1 BV (fun y => R x y)) (dA _) (fun x hx => by
        have := Denotes.lam (cval := M.cval) (env := env) (φ := φ) (ρ := push x (push p E0)) (m := ⟨.never⟩)
          (F := fun y => R x y) (dB _) (fun y hy => by
            have := den_liftE (c := 2) (x := p) hlf (dR x hx y hy)
            rwa [insAt2] at this) (fun h0 => by rw [hr] at h0; cases h0)
        rwa [hr] at this) (fun h0 => by rw [hr] at h0; cases h0)
    rwa [hr] at this
  exact .app (.app (.app (.app (.app dC (dA _)) (dB _)) dMot) .bvar) dF

theorem const_rho {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {n : Name} {us : List Level}
    {ρ : BVarIdx → V} {X : V} (h : Denotes cval env φ ρ (.const n us) X) (ρ' : BVarIdx → V) :
    Denotes cval env φ ρ' (.const n us) X := by
  cases h with | const hf hl => exact .const hf hl

/-- **a casesOn aux equation is true** where its aux def is valued by its stored value -/
theorem cases_eq_true {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (hprH : HeadSem M (nm "Prod") GenIte.prodHead) (hmkH : HeadSem M (nm2 "Prod" "mk") GenIte.prodMkHead)
    {cC cM : ConstantInfo} (hfC : env.find? (nm2 "Prod" "casesOn") = some cC)
    (hrmC : cC.toConstantVal.type.resetMeta = pcasesTyD) (hlpC : cC.toConstantVal.levelParams = pcN)
    (hfM : env.find? (nm "pcases_mk") = some cM) (hrmM : cM.toConstantVal.type.resetMeta = pcasesMkStmt)
    (hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [L1]) E)
    (envTs : List Expr) (A B S rhs lhs : Expr) (k : Name) (K : (LevelParam → Nat) → V)
    (hk : ∀ φ ρ, Denotes M.cval env φ ρ (.const k []) (K φ))
    (hv : ∀ φ ρ, Denotes M.cval env φ ρ (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) (K φ))
    (hlhs : lhs = apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)]))
    (hTs : (envTs ++ [A, B]).all (sc 0) = true) (hTy : ∀ T ∈ envTs ++ [A, B], ∃ u, HasTy tab eqs [] T (.sort u))
    (hA1 : HasTy tab eqs [] A (.sort L1)) (hB1 : HasTy tab eqs [] B (.sort L1))
    (hS : HasTy tab eqs (envTs ++ [A, B]).reverse S (.sort L1))
    (hr : HasTy tab eqs (envTs ++ [A, B]).reverse rhs S) (hS0 : sc 0 S = true) (hlf : lf rhs = true) :
    ∀ φ ρ, Inhab M φ ρ (piV (envTs ++ [A, B]) (eqE L1 S lhs rhs)) := by
  intro φ ρ
  have hcl : ∀ T ∈ envTs ++ [A, B], ∃ AV, ∀ ρ, Denotes M.cval env φ ρ T AV := fun T hT => by
    obtain ⟨u, hu⟩ := hTy T hT
    obtain ⟨AV, -, dA, -, -⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) hu
    exact ⟨AV, fun ρ' => closed_move (List.all_eq_true.mp hTs T hT) dA⟩
  refine inhab_piV (envTs ++ [A, B]) ρ hcl (fun zs hm => ?_)
  obtain ⟨xs, a, b, AV, BV, rfl, hmx, dA, ha, dB, hb⟩ := MemL.split2 hm
  let E0 := pushAll xs.reverse ρ
  have hΓ := hm.gamma (ρ := ρ)
  rw [pushAll_app2] at hΓ ⊢
  obtain ⟨SV, U, dS, dU, hSU⟩ := sound hP hnat htab heqs hΓ hS
  cases dU
  have dSall : ∀ ρ', Denotes M.cval env φ ρ' S SV := fun ρ' => closed_move hS0 dS
  obtain ⟨Y, SY, dY, dSY, hY⟩ := sound hP hnat htab heqs hΓ hr
  obtain rfl := Denotes_functional dS dSY
  have hAu : AV ∈ˢ univ 1 := by
    obtain ⟨X, U', dX, dU', hX⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) hA1
    cases dU'; rw [Denotes_functional (dA ρ) dX]; simpa [Level.eval, L1] using hX
  have hBu : BV ∈ˢ univ 1 := by
    obtain ⟨X, U', dX, dU', hX⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) hB1
    cases dU'; rw [Denotes_functional (dB ρ) dX]; simpa [Level.eval, L1] using hX
  -- the rhs at every point of A × B
  have hR : ∀ x, x ∈ˢ AV → ∀ y, y ∈ˢ BV → ∃ Z, Denotes M.cval env φ (push y (push x E0)) rhs Z ∧ Z ∈ˢ SV := by
    intro x hx y hy
    have hm' : MemL M φ (envTs ++ [A, B]) (xs ++ [x, y]) := MemL.append hmx (.cons dA hx (.cons dB hy .nil))
    have hΓ' := hm'.gamma (ρ := ρ)
    rw [pushAll_app2] at hΓ'
    obtain ⟨Z, SZ, dZ, dSZ, hZ⟩ := sound hP hnat htab heqs hΓ' hr
    exact ⟨Z, dZ, by rw [Denotes_functional dSZ (dSall _)] at hZ; exact hZ⟩
  classical
  let R : V → V → V := fun x y => if h : x ∈ˢ AV ∧ y ∈ˢ BV then Classical.choose (hR x h.1 y h.2) else empty
  have hRs : ∀ x (hx : x ∈ˢ AV) y (hy : y ∈ˢ BV), Denotes M.cval env φ (push y (push x E0)) rhs (R x y) ∧ R x y ∈ˢ SV :=
    fun x hx y hy => by simp only [R, hx, hy, and_self, dite_true]; exact Classical.choose_spec (hR x hx y hy)
  let F : V := lamR 1 AV (fun x => lamR 1 BV (fun y => R x y))
  have hF : F ∈ˢ piR 1 AV (fun _ => piR 1 BV (fun _ => SV)) :=
    lamR_mem fun x hx => lamR_mem fun y hy => (hRs x hx y hy).2
  -- the aux def at the constructor
  have hmk := mk_mem hP hprH hmkH φ hAu hBu ha hb
  have hmk' : MemL M φ (envTs ++ [PTe A B]) (xs ++ [MK M φ AV BV a b]) :=
    MemL.append hmx (.cons (fun ρ' => .app (.app (dPr hprH φ ρ') (dA ρ')) (dB ρ')) hmk .nil)
  have dK := app_lamV hmk' (hv φ ρ)
  rw [pushAll_app1] at dK
  have dB' := caseBody_den hprH hfC hlpC φ E0 (p := MK M φ AV BV a b) dA dB dSall hlf R
    (fun x hx y hy => (hRs x hx y hy).1)
  obtain ⟨E, dE⟩ := hEq φ ρ
  have hι := pc_iota_at hP hprH hmkH hfC hrmC hlpC hfM hrmM φ (E := E) (const_rho dE) hAu hBu
    (by simpa [Level.eval, L1] using hSU) ha hb hF
  have hFab : app (app F a) b = R a b := by
    simp only [F]; rw [app_lamR_pos Nat.one_ne_zero ha, app_lamR_pos Nat.one_ne_zero hb]
  have eY : R a b = Y := Denotes_functional (hRs a ha b hb).1 dY
  have hl : envTs.length = xs.length := hmx.length
  have dL : Denotes M.cval env φ (push b (push a E0)) lhs
      (appN (K φ) (xs ++ [MK M φ AV BV a b])) := by
    rw [hlhs, hl]
    exact den_apps (hk φ _) (DenL.append (den_bvarsE2 a b xs ρ)
      (.cons (.app (.app (.app (.app (dMk hmkH φ _) (dA _)) (dB _)) .bvar) .bvar) .nil))
  rw [Denotes_functional dK dB', hι, hFab, eY] at dL
  have he := M.eq_equality L1 φ ρ E _ _ _ (const_rho dE ρ) hSU hY hY
  refine ⟨_, .app (.app (.app (const_rho dE _) dS) dL) dY, pt, ?_⟩
  rw [he]; exact pt_mem_eqv_self _

end Bridge.Close
