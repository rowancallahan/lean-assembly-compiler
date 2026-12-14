/- Bridge.Close.StepB (CLOSE-B): every side condition of `aux_step` as ONE Bool (`auxStepB`), sound
(`aux_stepB`). The only premises left are the model's (`CvalParams`, `natLitSupported`, `TabOk`, `EqsOk`) and the
names' freshness in the env built so far. -/
import Bridge.Close.LamTy

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- `T` infers to some sort -/
def sortTyB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (T : Expr) : Bool :=
  match infer tab eqs [] K T with
  | some (.sort _) => true
  | _ => false

theorem sortTy_of {tab : Tab} {eqs : List (Expr × Expr)} {K : Nat} {T : Expr} (h : sortTyB tab eqs K T = true) :
    ∃ u, HasTy tab eqs [] T (.sort u) := by
  unfold sortTyB at h
  split at h
  · rename_i u hu; exact ⟨u, infer_sound K _ _ hu⟩
  · cases h

/-- the side conditions of `aux_step` for the aux equation `t` of the aux def `k` -/
def auxStepB (tab : Tab) (eqs : List (Expr × Expr)) (K : Nat) (t : Thm) (k : Name) : Bool :=
  t.Ts.all (sc 0) && tyOk tab eqs t.Ts.reverse K t.S (.sort t.u) && tyOk tab eqs t.Ts.reverse K t.rhs t.S &&
  t.lhs == apps (.const k []) (GenNorm.bvarsE t.Ts.length) &&
  t.Ts.all (fun T => EngineLam.wfk 0 T && sortTyB tab eqs K T) && EngineLam.wfk 0 t.S &&
  EngineLam.wfk 0 (Gen.lamV t.Ts t.rhs) && EngineLam.wfk 0 t.stmt &&
  ecl (Gen.lamV t.Ts t.rhs) && ecl (piV t.Ts t.S) && ecl t.stmt &&
  eqs.all (fun p => noC k p.1 && noC t.n p.1) &&
  t.n != k && k != falseName && k != eqName && t.n != falseName && t.n != eqName &&
  (match tab eqName with | some h => h.ps.length == 1 | none => false)

theorem aux_stepB {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) {K : Nat}
    (t : Thm) (k : Name) (hint : ReducibilityHint) (hB : auxStepB tab eqs K t k = true)
    (hfk : env.find? k = none) (hft : env.find? t.n = none) :
    ∃ M2 : Model V (ext (ext env (auxDefC t k hint)) (auxThmC t)),
      CvalParams M2 ∧ natLitSupported (ext (ext env (auxDefC t k hint)) (auxThmC t)) = true ∧
      TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ n, n ≠ k → n ≠ t.n → M2.cval n = M.cval n) ∧
      (∀ φ ρ e v, Denotes M.cval env φ ρ e v →
        Denotes M2.cval (ext (ext env (auxDefC t k hint)) (auxThmC t)) φ ρ e v) ∧
      ∀ φ ρ, Denotes M2.cval (ext (ext env (auxDefC t k hint)) (auxThmC t)) φ ρ (Gen.lamV t.Ts t.rhs)
        (M2.cval k φ) := by
  simp only [auxStepB, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTs0, hSu⟩, hrt⟩, hlhs⟩, hTs⟩, hS0⟩, hw⟩, hwS⟩, he⟩, heT⟩, heS⟩, hno⟩, hkt⟩, hkF⟩, hkE⟩,
    htF⟩, htE⟩, hEqT⟩ := hB
  have hT : ∀ T ∈ t.Ts, EngineLam.wfk 0 T = true := fun T h => (hTs T h).1
  have hTy : ∀ T ∈ t.Ts, ∃ u, HasTy tab eqs [] T (.sort u) := fun T h => sortTy_of (hTs T h).2
  have hS := tyOk_sound hSu
  have hr := tyOk_sound hrt
  have hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [t.u]) E := by
    intro φ ρ
    cases hq : tab eqName with
    | none => rw [hq] at hEqT; cases hEqT
    | some h =>
      rw [hq] at hEqT
      simp only [beq_iff_eq] at hEqT
      exact ⟨_, (htab _ h hq).den φ ρ [t.u] (by simp [hEqT])⟩
  exact aux_step hP hnat htab heqs t k hint hlhs hfk hft hkt hkF hkE htF htE (List.all_eq_true.mpr hTs0) hTy hS hr
    (aux_hval t hS0 hT hTy hr) hw (wfk_piV t.Ts hT hS0) hwS he heT heS hEq
    hno

end Bridge.Close
