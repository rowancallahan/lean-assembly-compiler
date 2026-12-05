/- Bridge.Close.Step (CLOSE-B): **one generated aux declaration pair, checker-free.**

From a model of `env` satisfying the engine's hypotheses (`CvalParams`, `natLitSupported`, `TabOk`, `EqsOk`), the
two records the generator writes for an aux equation `t` (lhs `k x₁ … xₙ`):
* `k := λ Ts. t.rhs : ∀ Ts, t.S` (a definition), and
* `t.n : ∀ Ts, k Ts = t.rhs` (a theorem)
extend the model. The result again satisfies all four hypotheses, so the step iterates, and it is δ-faithful: `k`'s
stored value denotes `k`'s `cval`. No checker run. The equation's truth is `aux_eq_true` (β). -/
import Bridge.Close.Phi

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- the aux def's record, as stored -/
def auxDefC (t : Thm) (k : Name) (hint : ReducibilityHint) : ConstantInfo :=
  .defnInfo ⟨k, [], piV t.Ts t.S⟩ (Gen.lamV t.Ts t.rhs) hint
/-- the aux equation's record, as stored -/
def auxThmC (t : Thm) : ConstantInfo := .thmInfo ⟨t.n, [], t.stmt⟩

theorem aux_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (t : Thm) (k : Name) (hint : ReducibilityHint)
    (hlhs : t.lhs = apps (.const k []) (GenNorm.bvarsE t.Ts.length))
    (hfk : env.find? k = none) (hft : env.find? t.n = none) (hkt : t.n ≠ k)
    (hkF : k ≠ falseName) (hkE : k ≠ eqName) (htF : t.n ≠ falseName) (htE : t.n ≠ eqName)
    (hTs : t.Ts.all (sc 0) = true) (hTy : ∀ T ∈ t.Ts, ∃ u, HasTy tab eqs [] T (.sort u))
    (hS : HasTy tab eqs t.Ts.reverse t.S (.sort t.u)) (hr : HasTy tab eqs t.Ts.reverse t.rhs t.S)
    (hval : HasTy tab eqs [] (Gen.lamV t.Ts t.rhs) (piV t.Ts t.S))
    (hw : EngineLam.wfk 0 (Gen.lamV t.Ts t.rhs) = true) (hwT : EngineLam.wfk 0 (piV t.Ts t.S) = true)
    (hwS : EngineLam.wfk 0 t.stmt = true)
    (he : ecl (Gen.lamV t.Ts t.rhs) = true) (heT : ecl (piV t.Ts t.S) = true) (heS : ecl t.stmt = true)
    (hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [t.u]) E)
    (hnoC : ∀ p ∈ eqs, noC k p.1 = true ∧ noC t.n p.1 = true) :
    ∃ M2 : Model V (ext (ext env (auxDefC t k hint)) (auxThmC t)),
      CvalParams M2 ∧ natLitSupported (ext (ext env (auxDefC t k hint)) (auxThmC t)) = true ∧
      TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ n, n ≠ k → n ≠ t.n → M2.cval n = M.cval n) ∧
      (∀ φ ρ e v, Denotes M.cval env φ ρ e v →
        Denotes M2.cval (ext (ext env (auxDefC t k hint)) (auxThmC t)) φ ρ e v) ∧
      ∀ φ ρ, Denotes M2.cval (ext (ext env (auxDefC t k hint)) (auxThmC t)) φ ρ (Gen.lamV t.Ts t.rhs)
        (M2.cval k φ) := by
  let cK := auxDefC t k hint
  let cT := auxThmC t
  have hnK : cK.name = k := rfl
  have hnT : cT.name = t.n := rfl
  have hnpK : ∀ tbl, cK ≠ .projInfo tbl := fun _ h => nomatch h
  have hnpT : ∀ tbl, cT ≠ .projInfo tbl := fun _ h => nomatch h
  let ρ0 : BVarIdx → V := fun _ => empty
  let φ0 : LevelParam → Nat := fun _ => 0
  -- step 1: the definition, valued by its value's denotation (chosen once: φ-independent)
  obtain ⟨X, A, dX, dA, hXA⟩ :=
    sound hP hnat htab heqs (Γ := []) (φ := φ0) (ρ := ρ0) (fun _ _ h => by simp at h) hval
  have mv : ∀ {e : Expr} {Y : V}, EngineLam.wfk 0 e = true → ecl e = true →
      Denotes M.cval env φ0 ρ0 e Y → ∀ φ ρ, Denotes M.cval env φ ρ e Y := fun hw he h φ ρ =>
    den_phi hP (EngineLam.den_move hw (fun i hi => absurd hi (Nat.not_lt_zero i)) h) he
  have hXk : ∀ φ ρ, ∃ T, Denotes (upd M.cval cK.name (fun _ => X)) (ext env cK) φ ρ cK.toConstantVal.type T ∧
      X ∈ˢ T := fun φ ρ => ⟨A, den_ext hfk hnpK _ (mv hwT heT dA φ ρ), hXA⟩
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
  have hv1 : ∀ φ ρ, Denotes M1.cval (ext env cK) φ ρ (Gen.lamV t.Ts t.rhs) (M1.cval k φ) := fun φ ρ => by
    rw [hk1v]; exact den_ext hfk hnpK _ (mv hw he dX φ ρ)
  have hEq1 : ∀ φ ρ, ∃ E, Denotes M1.cval (ext env cK) φ ρ (.const eqName [t.u]) E := fun φ ρ =>
    (hEq φ ρ).elim fun E h => ⟨E, den_ext hfk hnpK _ h⟩
  -- step 2: the equation is true there
  have hi := aux_eq_true hP1 hnat1 htab1 heqs1 t k (M1.cval k) hk1 hv1 hlhs hTs hTy hS hr hEq1
  -- step 3: the theorem, valued by a witness chosen once
  have hft1 : (ext env cK).find? cT.name = none := by
    rw [find_ext_ne (show cT.name ≠ k from hkt)]; exact hft
  obtain ⟨P0, dP0, y, hy⟩ := hi φ0 ρ0
  have mv1 : ∀ φ ρ, Denotes M1.cval (ext env cK) φ ρ t.stmt P0 := fun φ ρ =>
    den_phi hP1 (EngineLam.den_move hwS (fun i hi => absurd hi (Nat.not_lt_zero i)) dP0) heS
  have hXt : ∀ φ ρ, ∃ T, Denotes (upd M1.cval cT.name (fun _ => y)) (ext (ext env cK) cT) φ ρ
      cT.toConstantVal.type T ∧ y ∈ˢ T := fun φ ρ => ⟨P0, den_ext hft1 hnpT _ (mv1 φ ρ), hy⟩
  let M2 := Model.extend M1 cT hft1 hnpT htF htE (fun _ => y) hXt
  have hb : (k == t.n) = false := by simpa [beq_iff_eq] using Ne.symm hkt
  refine ⟨M2, Model.extend_params M1 hP1 cT hft1 hnpT htF htE _ hXt (fun _ _ _ => rfl),
    natLit_ext (c := cT) hft1 hnat1, tabOk_ext M1 cT hft1 hnpT htF htE _ hXt htab1,
    eqsOk_ext M1 cT hft1 hnpT htF htE _ hXt hnat1 heqs1 fun p hp => (hnoC p hp).2, fun n h1 h2 => ?_,
    fun φ ρ e v h => den_ext hft1 hnpT _ (den_ext hfk hnpK _ h), fun φ ρ => ?_⟩
  · have b1 : (n == t.n) = false := by simpa [beq_iff_eq] using h2
    have b2 : (n == k) = false := by simpa [beq_iff_eq] using h1
    show upd (upd M.cval cK.name (fun _ => X)) cT.name (fun _ => y) n = M.cval n
    rw [hnK, hnT]; simp [upd, b1, b2]
  · have e : M2.cval k = M1.cval k := by
      show upd M1.cval cT.name (fun _ => y) k = M1.cval k
      rw [hnT]; simp [upd, hb]
    rw [e]; exact den_ext hft1 hnpT _ (hv1 φ ρ)

end Bridge.Close
