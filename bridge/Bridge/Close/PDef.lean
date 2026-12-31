/- Bridge.Close.PDef (CLOSE-B): **a (loop-free) program def with its original value**, and its equation, checker-free.

The def `n := λ ps. tr b` (its ORIGINAL value) is valued by its denotation, so it is δ-faithful. Its typing, (d),
comes from the N-form's typing through `ntr`. The equation `n.eq : ∀ ps, n ps = N d i b` (`d i`: the position names; the generator uses `d = n`, `i = 0`) is true by β and `ntr`:
that is (e). The aux defs of `b` must already be in the model (`ADel`). -/
import Bridge.Close.NTr

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

theorem Del_mono {M : Model V env} {env' : Env} {M' : Model V env'} {L : List (Name × Expr)}
    (htr : ∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval env' φ ρ e x)
    (hcv : ∀ p ∈ L, M'.cval p.1 = M.cval p.1) (h : Del M L) : Del M' L := fun p hp => by
  obtain ⟨h1, h2⟩ := h p hp
  rw [hcv p hp]
  exact ⟨fun φ ρ => htr φ ρ _ _ (h1 φ ρ), fun φ ρ => htr φ ρ _ _ (h2 φ ρ)⟩

/-- the closed types of a shape list -/
theorem closed_shapes {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) {K : Nat} (φ : LevelParam → Nat)
    (ps : List Sh) (hT : ∀ s ∈ ps, tyOk tab eqs [] K (trS s) (.sort L1) = true) :
    ∀ T ∈ ps.map trS, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A := by
  intro T hT'
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT'
  obtain ⟨A, -, dA, -, -⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := fun _ => empty)
    (fun _ _ h => by simp at h) (tyOk_sound (hT s hs))
  exact ⟨A, closed_trS dA⟩

theorem pdef_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    {ds : Array Declaration} (acc : Stores ds env) (hthms : DeqOk ds tab eqs)
    (htabPr : tab (nm "Prod") = some GenIte.prodHead) {cC : ConstantInfo}
    (hfC : env.find? (nm2 "Prod" "casesOn") = some cC) (hlpC : cC.toConstantVal.levelParams = pcN)
    (hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [L1]) E)
    (sig : String → Option (List Sh × Sh)) (kf K : Nat) (ps : List Sh) (res : Sh) (b : X)
    (n en : Name) (hint : ReducibilityHint) (d : Name) (i : Nat)
    (hfn : env.find? n = none) (hfe : env.find? en = none) (hne : en ≠ n)
    (hnF : n ≠ falseName) (hnE : n ≠ eqName) (heF : en ≠ falseName) (heE : en ≠ eqName)
    (hnC : nm2 "Prod" "casesOn" ≠ n)
    (hok : nok sig kf K tab eqs d i ps.reverse b = true) (hdel : ADel M sig kf d i ps.reverse b)
    (hfa : ∀ p ∈ auxRecs sig kf d i ps.reverse b, p.1 ≠ n)
    (hty : tyOk tab eqs (ps.reverse.map trS) K (N d i ps.reverse b) (trS res) = true)
    (hT : ∀ s ∈ ps, tyOk tab eqs [] K (trS s) (.sort L1) = true)
    (hres : tyOk tab eqs [] K (trS res) (.sort L1) = true)
    (hw : EngineLam.wfk 0 (Gen.lamV (ps.map trS) (tr b)) = true) (hwT : EngineLam.wfk 0 (piV (ps.map trS) (trS res)) = true)
    (hwS : EngineLam.wfk 0 (piV (ps.map trS) (eqE L1 (trS res) (apps (.const n []) (bvarsE ps.length)) (N d i ps.reverse b))) = true)
    (he : ecl (Gen.lamV (ps.map trS) (tr b)) = true) (heT : ecl (piV (ps.map trS) (trS res)) = true)
    (heS : ecl (piV (ps.map trS) (eqE L1 (trS res) (apps (.const n []) (bvarsE ps.length)) (N d i ps.reverse b))) = true)
    (hnoC : ∀ p ∈ eqs, noC n p.1 = true ∧ noC en p.1 = true) :
    let v := Gen.lamV (ps.map trS) (tr b)
    let T := piV (ps.map trS) (trS res)
    let stmt := piV (ps.map trS) (eqE L1 (trS res) (apps (.const n []) (bvarsE ps.length)) (N d i ps.reverse b))
    ∃ M2 : Model V (ext (ext env (.defnInfo ⟨n, [], T⟩ v hint)) (.thmInfo ⟨en, [], stmt⟩)),
      CvalParams M2 ∧ natLitSupported (ext (ext env (.defnInfo ⟨n, [], T⟩ v hint)) (.thmInfo ⟨en, [], stmt⟩)) = true ∧
      TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ m, m ≠ n → m ≠ en → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x →
        Denotes M2.cval (ext (ext env (.defnInfo ⟨n, [], T⟩ v hint)) (.thmInfo ⟨en, [], stmt⟩)) φ ρ e x) ∧
      ∀ φ ρ, Denotes M2.cval (ext (ext env (.defnInfo ⟨n, [], T⟩ v hint)) (.thmInfo ⟨en, [], stmt⟩)) φ ρ v
        (M2.cval n φ) := by
  intro v T stmt
  have hbody : ∀ {env' : Env} {M' : Model V env'}, CvalParams M' → natLitSupported env' = true → TabOk M' tab →
      EqsOk M' eqs → Stores ds env' → ∀ {cC' : ConstantInfo}, env'.find? (nm2 "Prod" "casesOn") = some cC' →
      cC'.toConstantVal.levelParams = pcN → ADel M' sig kf d i ps.reverse b →
      ∀ φ ρ xs, MemL M' φ (ps.map trS) xs → ∃ Y SV, Denotes M'.cval env' φ (pushAll xs.reverse ρ) (N d i ps.reverse b) Y ∧
        Denotes M'.cval env' φ (pushAll xs.reverse ρ) (tr b) Y ∧ Denotes M'.cval env' φ ρ (trS res) SV ∧ Y ∈ˢ SV := by
    intro env' M' hP' hnat' htab' heqs' acc' cC' hfC' hlpC' hdel' φ ρ xs hm
    have hΓ := hm.gamma (ρ := ρ)
    rw [← List.map_reverse] at hΓ
    obtain ⟨Y, SV, dY, dSV, hY⟩ := sound hP' hnat' htab' heqs' hΓ (tyOk_sound hty)
    exact ⟨Y, SV, dY, ntr hP' hnat' htab' heqs' acc' hthms (htab' _ _ htabPr) hfC' hlpC' sig kf K φ d b i ps.reverse _ hok hdel' hΓ _ dY,
      closed_trS dSV ρ, hY⟩
  refine defthm_step hP hnat htab heqs n en T v stmt hint hfn hfe hne hnF hnE heF heE hw hwT hwS he heT heS hnoC
    ?_ ?_
  · -- (d): the original value is typed
    obtain ⟨SV, _, dS0, dU0, hSU0⟩ := sound hP hnat htab heqs (Γ := []) (φ := fun _ => 0) (ρ := fun _ => empty)
      (fun _ _ h => by simp at h) (tyOk_sound hres)
    cases dU0
    refine lamV_mem (closed_trS dS0) (IsTy_of_mem_univ hSU0) (ps.map trS) _ (closed_shapes hP hnat htab heqs _ ps hT) (fun xs hm => ?_)
    obtain ⟨Y, SV', -, dtr, dSV', hY⟩ := hbody hP hnat htab heqs acc hfC hlpC hdel _ _ xs hm
    rw [Denotes_functional dSV' (closed_trS dS0 _)] at hY
    exact ⟨Y, dtr, hY⟩
  · -- (e): the equation is true
    intro M1 hP1 hnat1 htab1 heqs1 hk1 hv1 htr hcv φ ρ
    have hfC1 : (ext env (.defnInfo ⟨n, [], T⟩ v hint)).find? (nm2 "Prod" "casesOn") = some cC := by
      rw [find_ext_ne hnC]; exact hfC
    have hdel1 : ADel M1 sig kf d i ps.reverse b := Del_mono htr (fun p hp => hcv p.1 (hfa p hp)) hdel
    refine inhab_piV (ps.map trS) ρ (closed_shapes hP1 hnat1 htab1 heqs1 φ ps hT) (fun xs hm => ?_)
    obtain ⟨Y, SV, dY, dtr, dSV, hY⟩ := hbody hP1 hnat1 htab1 heqs1 (stores_keep acc hfn) hfC1 hlpC hdel1 φ ρ xs hm
    have dB := app_lamV hm (hv1 φ ρ)
    have eY : appN (M1.cval n φ) xs = Y := Denotes_functional dB dtr
    have hl : ps.length = xs.length := by have := hm.length; simpa using this
    have dL : Denotes M1.cval (ext env (.defnInfo ⟨n, [], T⟩ v hint)) φ (pushAll xs.reverse ρ) (apps (.const n []) (bvarsE ps.length)) Y := by
      rw [← eY, hl]; exact den_apps (hk1 φ _) (den_bvarsE xs ρ)
    obtain ⟨E, dE⟩ := hEq φ ρ
    have dE1 := htr φ _ _ _ dE
    have dSV' := closed_trS dSV (pushAll xs.reverse ρ)
    have hSU : SV ∈ˢ univ (Level.eval φ L1) := by
      obtain ⟨S', U, dS', dU, hSU⟩ := sound hP1 hnat1 htab1 heqs1 (Γ := []) (φ := φ) (ρ := ρ)
        (fun _ _ h => by simp at h) (tyOk_sound hres)
      cases dU
      rwa [Denotes_functional dS' dSV] at hSU
    have he' := M1.eq_equality L1 φ _ E _ _ _ (const_rho dE1 (pushAll xs.reverse ρ)) hSU hY hY
    refine ⟨_, .app (.app (.app (const_rho dE1 _) dSV') dL) dY, pt, ?_⟩
    rw [he']; exact pt_mem_eqv_self _

end Bridge.Close
