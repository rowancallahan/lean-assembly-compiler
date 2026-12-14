/- Bridge.Close.DefThm (CLOSE-B): the generic checker-free step for a definition followed by a theorem about it.

* The definition `k : T := v`, with a level-free name, is valued by `v`'s denotation (chosen once; φ-independent by
  `den_phi`).
* The theorem `n : stmt` is added once `stmt` is shown true in the intermediate model, through the caller's
  `htruth`, which may use the definition's δ.

The result keeps CvalParams, natLit, TabOk and EqsOk, with δ for `k`, transport and unchanged-elsewhere clauses.
`aux_step` is this for let/kb aux defs; `cases_step` for casesOn aux defs. -/
import Bridge.Close.CasesStep

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

theorem defthm_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (k n : Name) (T v stmt : Expr) (hint : ReducibilityHint)
    (hfk : env.find? k = none) (hfn : env.find? n = none) (hkn : n ≠ k)
    (hkF : k ≠ falseName) (hkE : k ≠ eqName) (hnF : n ≠ falseName) (hnE : n ≠ eqName)
    (hw : EngineLam.wfk 0 v = true) (hwT : EngineLam.wfk 0 T = true) (hwS : EngineLam.wfk 0 stmt = true)
    (he : ecl v = true) (heT : ecl T = true) (heS : ecl stmt = true)
    (hnoC : ∀ p ∈ eqs, noC k p.1 = true ∧ noC n p.1 = true)
    (hty : ∃ X P, Denotes M.cval env (fun _ => 0) (fun _ => empty) v X ∧
      Denotes M.cval env (fun _ => 0) (fun _ => empty) T P ∧ X ∈ˢ P)
    (htruth : ∀ M1 : Model V (ext env (.defnInfo ⟨k, [], T⟩ v hint)), CvalParams M1 →
      natLitSupported (ext env (.defnInfo ⟨k, [], T⟩ v hint)) = true → TabOk M1 tab → EqsOk M1 eqs →
      (∀ φ ρ, Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ (.const k []) (M1.cval k φ)) →
      (∀ φ ρ, Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ v (M1.cval k φ)) →
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ e x) →
      (∀ m, m ≠ k → M1.cval m = M.cval m) →
      ∀ φ ρ, Inhab M1 φ ρ stmt) :
    ∃ M2 : Model V (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)),
      CvalParams M2 ∧ natLitSupported (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) = true ∧
      TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ m, m ≠ k → m ≠ n → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x →
        Denotes M2.cval (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) φ ρ e x) ∧
      ∀ φ ρ, Denotes M2.cval (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) φ ρ v
        (M2.cval k φ) := by
  let cK : ConstantInfo := .defnInfo ⟨k, [], T⟩ v hint
  let cT : ConstantInfo := .thmInfo ⟨n, [], stmt⟩
  have hnK : cK.name = k := rfl
  have hnT : cT.name = n := rfl
  have hnpK : ∀ tbl, cK ≠ .projInfo tbl := fun _ h => nomatch h
  have hnpT : ∀ tbl, cT ≠ .projInfo tbl := fun _ h => nomatch h
  let ρ0 : BVarIdx → V := fun _ => empty
  let φ0 : LevelParam → Nat := fun _ => 0
  obtain ⟨X, A, dX, dA, hXA⟩ := hty
  have mv : ∀ {e : Expr} {Y : V}, EngineLam.wfk 0 e = true → ecl e = true →
      Denotes M.cval env φ0 ρ0 e Y → ∀ φ ρ, Denotes M.cval env φ ρ e Y := fun hw he h φ ρ =>
    den_phi hP (EngineLam.den_move hw (fun i hi => absurd hi (Nat.not_lt_zero i)) h) he
  have hXk : ∀ φ ρ, ∃ P, Denotes (upd M.cval cK.name (fun _ => X)) (ext env cK) φ ρ cK.toConstantVal.type P ∧
      X ∈ˢ P := fun φ ρ => ⟨A, den_ext hfk hnpK _ (mv hwT heT dA φ ρ), hXA⟩
  let M1 := Model.extend M cK hfk hnpK hkF hkE (fun _ => X) hXk
  have hP1 : CvalParams M1 := Model.extend_params M hP cK hfk hnpK hkF hkE _ hXk (fun _ _ _ => rfl)
  have hnat1 := natLit_ext (c := cK) hfk hnat
  have htab1 : TabOk M1 tab := tabOk_ext M cK hfk hnpK hkF hkE _ hXk htab
  have heqs1 : EqsOk M1 eqs := eqsOk_ext M cK hfk hnpK hkF hkE _ hXk hnat heqs fun p hp => (hnoC p hp).1
  have hk1v : ∀ ψ, M1.cval k ψ = X := fun ψ => by
    show upd M.cval cK.name (fun _ => X) k ψ = X
    rw [hnK]; simp [upd]
  have hk1 : ∀ φ ρ, Denotes M1.cval (ext env cK) φ ρ (.const k []) (M1.cval k φ) := by
    intro φ ρ
    have := Denotes.const (cval := M1.cval) (φ := φ) (ρ := ρ) (us := [])
      (show (ext env cK).find? k = some cK by rw [find_ext, hnK]; simp) rfl
    rw [hk1v] at this; rw [hk1v]; exact this
  have hv1 : ∀ φ ρ, Denotes M1.cval (ext env cK) φ ρ v (M1.cval k φ) := fun φ ρ => by
    rw [hk1v]; exact den_ext hfk hnpK _ (mv hw he dX φ ρ)
  have hi := htruth M1 hP1 hnat1 htab1 heqs1 hk1 hv1 (fun φ ρ e x h => den_ext hfk hnpK _ h) (fun m hm => by
    have hb : (m == k) = false := by simpa [beq_iff_eq] using hm
    show upd M.cval cK.name (fun _ => X) m = M.cval m
    rw [hnK]; simp [upd, hb])
  have hft1 : (ext env cK).find? cT.name = none := by
    rw [find_ext_ne (show cT.name ≠ k from hkn)]; exact hfn
  obtain ⟨P0, dP0, y, hy⟩ := hi φ0 ρ0
  have mv1 : ∀ φ ρ, Denotes M1.cval (ext env cK) φ ρ stmt P0 := fun φ ρ =>
    den_phi hP1 (EngineLam.den_move hwS (fun i hi => absurd hi (Nat.not_lt_zero i)) dP0) heS
  have hXt : ∀ φ ρ, ∃ P, Denotes (upd M1.cval cT.name (fun _ => y)) (ext (ext env cK) cT) φ ρ
      cT.toConstantVal.type P ∧ y ∈ˢ P := fun φ ρ => ⟨P0, den_ext hft1 hnpT _ (mv1 φ ρ), hy⟩
  let M2 := Model.extend M1 cT hft1 hnpT hnF hnE (fun _ => y) hXt
  have hb : (k == n) = false := by simpa [beq_iff_eq] using Ne.symm hkn
  refine ⟨M2, Model.extend_params M1 hP1 cT hft1 hnpT hnF hnE _ hXt (fun _ _ _ => rfl),
    natLit_ext (c := cT) hft1 hnat1, tabOk_ext M1 cT hft1 hnpT hnF hnE _ hXt htab1,
    eqsOk_ext M1 cT hft1 hnpT hnF hnE _ hXt hnat1 heqs1 fun p hp => (hnoC p hp).2, fun m h1 h2 => ?_,
    fun φ ρ e x h => den_ext hft1 hnpT _ (den_ext hfk hnpK _ h), fun φ ρ => ?_⟩
  · have b1 : (m == n) = false := by simpa [beq_iff_eq] using h2
    have b2 : (m == k) = false := by simpa [beq_iff_eq] using h1
    show upd (upd M.cval cK.name (fun _ => X)) cT.name (fun _ => y) m = M.cval m
    rw [hnK, hnT]; simp [upd, b1, b2]
  · have e : M2.cval k = M1.cval k := by
      show upd M1.cval cT.name (fun _ => y) k = M1.cval k
      rw [hnT]; simp [upd, hb]
    rw [e]; exact den_ext hft1 hnpT _ (hv1 φ ρ)

theorem MemL.split1 {M : Model V env} {φ : LevelParam → Nat} {P : Expr} :
    ∀ {Ts : List Expr} {zs : List V}, MemL M φ (Ts ++ [P]) zs →
      ∃ xs p PV, zs = xs ++ [p] ∧ MemL M φ Ts xs ∧ (∀ ρ, Denotes M.cval env φ ρ P PV) ∧ p ∈ˢ PV
  | [], _, .cons hP hp .nil => ⟨[], _, _, rfl, .nil, hP, hp⟩
  | _ :: _, _, .cons hT hx h => by
    obtain ⟨xs, p, PV, rfl, hm, hP, hp⟩ := MemL.split1 h
    exact ⟨_ :: xs, p, PV, rfl, .cons hT hx hm, hP, hp⟩

/-- **the casesOn aux def's value is typed** (the def half of `cases_step`) -/
theorem cases_val_typed {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (hprH : HeadSem M (nm "Prod") GenIte.prodHead) (hmkH : HeadSem M (nm2 "Prod" "mk") GenIte.prodMkHead)
    {cC : ConstantInfo} (hfC : env.find? (nm2 "Prod" "casesOn") = some cC)
    (hrmC : cC.toConstantVal.type.resetMeta = pcasesTyD) (hlpC : cC.toConstantVal.levelParams = pcN)
    (envTs : List Expr) (A B S rhs a0 b0 : Expr)
    (hTs : (envTs ++ [A, B]).all (sc 0) = true) (hTy : ∀ T ∈ envTs ++ [A, B], ∃ u, HasTy tab eqs [] T (.sort u))
    (hA1 : HasTy tab eqs [] A (.sort L1)) (hB1 : HasTy tab eqs [] B (.sort L1))
    (ha0 : HasTy tab eqs [] a0 A) (hb0 : HasTy tab eqs [] b0 B)
    (hSc : HasTy tab eqs [] S (.sort L1))
    (hr : HasTy tab eqs (envTs ++ [A, B]).reverse rhs S) (hS0 : sc 0 S = true) (hlf : lf rhs = true)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X P, Denotes M.cval env φ ρ (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) X ∧
      Denotes M.cval env φ ρ (piV (envTs ++ [PTe A B]) S) P ∧ X ∈ˢ P := by
  have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
  have hcl : ∀ T ∈ envTs ++ [A, B], ∃ AV, ∀ ρ, Denotes M.cval env φ ρ T AV := fun T hT => by
    obtain ⟨u, hu⟩ := hTy T hT
    obtain ⟨AV, -, dA, -, -⟩ := sound hP hnat htab heqs h0 hu
    exact ⟨AV, fun ρ' => closed_move (List.all_eq_true.mp hTs T hT) dA⟩
  have hsc : ∀ T, T ∈ envTs ++ [A, B] → sc 0 T = true := fun T hT => List.all_eq_true.mp hTs T hT
  obtain ⟨AV, AU, dA0, dAU, hAU⟩ := sound hP hnat htab heqs h0 hA1
  obtain ⟨BV, BU, dB0, dBU, hBU⟩ := sound hP hnat htab heqs h0 hB1
  cases dAU; cases dBU
  have dA : ∀ ρ', Denotes M.cval env φ ρ' A AV := fun ρ' => closed_move (hsc A (by simp)) dA0
  have dB : ∀ ρ', Denotes M.cval env φ ρ' B BV := fun ρ' => closed_move (hsc B (by simp)) dB0
  have hAu : AV ∈ˢ univ 1 := by simpa [Level.eval, L1] using hAU
  have hBu : BV ∈ˢ univ 1 := by simpa [Level.eval, L1] using hBU
  obtain ⟨a0v, A', da0, dA', ha0v⟩ := sound hP hnat htab heqs h0 ha0
  obtain ⟨b0v, B', db0, dB', hb0v⟩ := sound hP hnat htab heqs h0 hb0
  rw [Denotes_functional dA' (dA ρ)] at ha0v
  rw [Denotes_functional dB' (dB ρ)] at hb0v
  obtain ⟨SV, SU, dS0, dSU, hSU⟩ := sound hP hnat htab heqs h0 hSc
  cases dSU
  have dSall : ∀ ρ', Denotes M.cval env φ ρ' S SV := fun ρ' => closed_move hS0 dS0
  have dPT : ∀ ρ', Denotes M.cval env φ ρ' (PTe A B) (PAB M φ AV BV) := fun ρ' =>
    .app (.app (dPr hprH φ ρ') (dA ρ')) (dB ρ')
  refine lamV_mem dSall (envTs ++ [PTe A B]) ρ (fun T hT => ?_) (fun zs hm => ?_)
  · rcases List.mem_append.mp hT with hT | hT
    · exact hcl T (List.mem_append_left _ hT)
    · simp at hT; subst hT; exact ⟨_, dPT⟩
  obtain ⟨xs, p, PV, rfl, hmx, dP, hp⟩ := MemL.split1 hm
  rw [Denotes_functional (dP ρ) (dPT ρ)] at hp
  rw [pushAll_app1]
  let E0 := pushAll xs.reverse ρ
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
  have hF : lamR 1 AV (fun x => lamR 1 BV (fun y => R x y)) ∈ˢ piR 1 AV (fun _ => piR 1 BV (fun _ => SV)) :=
    lamR_mem fun x hx => lamR_mem fun y hy => (hRs x hx y hy).2
  exact ⟨_, caseBody_den hprH hfC hlpC φ E0 dA dB dSall hlf R (fun x hx y hy => (hRs x hx y hy).1),
    pc_typed_at hP hprH hmkH hfC hrmC φ hAu hBu (by simpa [Level.eval, L1] using hSU) ha0v hb0v hp hF⟩

/-- **the casesOn aux step**: the generator's `kc` def and `kc.eq` theorem extend the model, checker-free -/
theorem cases_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (htabPr : tab (nm "Prod") = some GenIte.prodHead) (htabMk : tab (nm2 "Prod" "mk") = some GenIte.prodMkHead)
    {cC cM : ConstantInfo} (hfC : env.find? (nm2 "Prod" "casesOn") = some cC)
    (hrmC : cC.toConstantVal.type.resetMeta = pcasesTyD) (hlpC : cC.toConstantVal.levelParams = pcN)
    (hfM : env.find? (nm "pcases_mk") = some cM) (hrmM : cM.toConstantVal.type.resetMeta = pcasesMkStmt)
    (hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [L1]) E)
    (envTs : List Expr) (A B S rhs a0 b0 : Expr) (k n : Name) (hint : ReducibilityHint)
    (hfk : env.find? k = none) (hfn : env.find? n = none) (hkn : n ≠ k)
    (hkF : k ≠ falseName) (hkE : k ≠ eqName) (hnF : n ≠ falseName) (hnE : n ≠ eqName)
    (hkC : nm2 "Prod" "casesOn" ≠ k) (hnC : nm2 "Prod" "casesOn" ≠ n)
    (hkM : nm "pcases_mk" ≠ k) (hnM : nm "pcases_mk" ≠ n)
    (hTs : (envTs ++ [A, B]).all (sc 0) = true) (hTy : ∀ T ∈ envTs ++ [A, B], ∃ u, HasTy tab eqs [] T (.sort u))
    (hA1 : HasTy tab eqs [] A (.sort L1)) (hB1 : HasTy tab eqs [] B (.sort L1))
    (ha0 : HasTy tab eqs [] a0 A) (hb0 : HasTy tab eqs [] b0 B) (hSc : HasTy tab eqs [] S (.sort L1))
    (hS : HasTy tab eqs (envTs ++ [A, B]).reverse S (.sort L1))
    (hr : HasTy tab eqs (envTs ++ [A, B]).reverse rhs S) (hS0 : sc 0 S = true) (hlf : lf rhs = true)
    (hw : EngineLam.wfk 0 (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true)
    (hwT : EngineLam.wfk 0 (piV (envTs ++ [PTe A B]) S) = true)
    (hwS : EngineLam.wfk 0 (piV (envTs ++ [A, B]) (eqE L1 S
      (apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)])) rhs)) = true)
    (he : ecl (Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)) = true)
    (heT : ecl (piV (envTs ++ [PTe A B]) S) = true)
    (heS : ecl (piV (envTs ++ [A, B]) (eqE L1 S
      (apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)])) rhs)) = true)
    (hnoC : ∀ p ∈ eqs, noC k p.1 = true ∧ noC n p.1 = true) :
    let v := Gen.lamV (envTs ++ [PTe A B]) (caseBody A B S rhs)
    let T := piV (envTs ++ [PTe A B]) S
    let stmt := piV (envTs ++ [A, B]) (eqE L1 S
      (apps (.const k []) (GenNorm.bvarsE2 envTs.length ++ [mkTe A B (.bvar 1) (.bvar 0)])) rhs)
    ∃ M2 : Model V (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)),
      CvalParams M2 ∧ natLitSupported (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) = true ∧
      TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ m, m ≠ k → m ≠ n → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x →
        Denotes M2.cval (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) φ ρ e x) ∧
      ∀ φ ρ, Denotes M2.cval (ext (ext env (.defnInfo ⟨k, [], T⟩ v hint)) (.thmInfo ⟨n, [], stmt⟩)) φ ρ v
        (M2.cval k φ) := by
  intro v T stmt
  refine defthm_step hP hnat htab heqs k n T v stmt hint hfk hfn hkn hkF hkE hnF hnE hw hwT hwS he heT heS hnoC
    (cases_val_typed hP hnat htab heqs (htab _ _ htabPr) (htab _ _ htabMk) hfC hrmC hlpC envTs A B S rhs a0 b0
      hTs hTy hA1 hB1 ha0 hb0 hSc hr hS0 hlf _ _) ?_
  intro M1 hP1 hnat1 htab1 heqs1 hk1 hv1 htr _
  have hfC1 : (ext env (.defnInfo ⟨k, [], T⟩ v hint)).find? (nm2 "Prod" "casesOn") = some cC := by
    rw [find_ext_ne hkC]; exact hfC
  have hfM1 : (ext env (.defnInfo ⟨k, [], T⟩ v hint)).find? (nm "pcases_mk") = some cM := by
    rw [find_ext_ne hkM]; exact hfM
  exact cases_eq_true hP1 hnat1 htab1 heqs1 (htab1 _ _ htabPr) (htab1 _ _ htabMk) hfC1 hrmC hlpC hfM1 hrmM
    (fun φ ρ => (hEq φ ρ).elim fun E h => ⟨E, htr φ ρ _ _ h⟩) envTs A B S rhs _ k (M1.cval k) hk1 hv1 rfl
    hTs hTy hA1 hB1 hS hr hS0 hlf

end Bridge.Close
