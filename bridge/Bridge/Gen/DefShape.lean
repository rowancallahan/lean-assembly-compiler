import Bridge.Gen.XshProg

namespace Bridge.Gen.DefShape
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- lambda telescope over shapes, outermost first -/
def lamS (ps : List Sh) (b : X) : X := ps.foldr (fun s a => .lam (shTy s) a) b

theorem lamX_eq_lamS : ∀ (ps : List Ps) (b : X), lamX ps b = lamS (ps.map psSh) b
  | [], _ => rfl
  | p :: ps, b => by simp [lamX, lamS, List.foldr_map]

theorem piX_tr : ∀ (ps : List Ps) (r : Sh), tr (piX ps (shTy r)) = piV (ps.map (fun p => trS (psSh p))) (trS r)
  | [], r => rfl
  | p :: ps, r => by
    have := piX_tr ps r
    simp only [piX, List.foldr_cons] at this ⊢
    show Expr.forallE _ _ _ = _
    simp [piV, trS, List.map_cons, List.zip_cons_cons, nev] at this ⊢
    rw [this]; rfl

/-- one def: type and value in telescope form -/
theorem emitDef_shape {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X}
    (h : emitDef ds nat di b = some (ty, v)) :
    ∃ bx : X, sigTy ty = some (di.params.map psSh, di.res) ∧ v = lamS (di.params.map psSh) bx ∧
      tr ty = piV ((di.params.map psSh).map trS) (trS di.res) := by
  have hty := emitDef_ty h
  have hv : ∃ bx, v = lamX di.params bx := by
    unfold emitDef at h
    dsimp only at h
    generalize ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
      = cx at h
    split at h
    · rename_i z s
      split at h
      · cases h
      simp only [bind, Option.bind] at h
      rcases hz : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
      · cases h
      rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
        simp only at h
      · cases h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨_, h.2.symm⟩
      · cases h
    · simp only [bind, Option.bind] at h
      rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
      · cases h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨_, h.2.symm⟩
      · cases h
  obtain ⟨bx, hbx⟩ := hv
  refine ⟨bx, ?_, by rw [hbx, lamX_eq_lamS], ?_⟩
  · rw [hty, sigTy_piX]
  · rw [hty, piX_tr, List.map_map]; rfl

/-- the table level: every entry `emitAllL` produces has the telescope shape -/
theorem emitAllL_shape {ds : List DefI} {i : Nat} {ns : List (List Nat)} {as : List DefA} {st : Sd}
    {o : List (String × X × X)} (h : emitAllL ds i ns as st = some o) :
    ∀ e ∈ o, ∃ (ps : List Sh) (res : Sh) (b : X), sigTy e.2.1 = some (ps, res) ∧
      e.2.2 = lamS ps b ∧ tr e.2.1 = piV (ps.map trS) (trS res) := by
  intro e he
  obtain ⟨hl, hspec⟩ := emitAllL_spec h
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he
  obtain ⟨di, ty, v, nat, b, -, e2, e3⟩ := hspec j (by omega)
  have : e = (nameS di.name, ty, v) := by
    rw [List.getElem?_eq_getElem hj, hje] at e2; simpa using e2
  subst this
  obtain ⟨bx, h1, h2, h3⟩ := emitDef_shape e3
  exact ⟨_, _, bx, h1, h2, h3⟩

/-- the program level (`emitAll` = `emitAllL` with the numeral-class lists) -/
theorem emitAll_shape {ds : List DefI} {ks ws : List Nat} {i : Nat} {as : List DefA} {st : Sd}
    {o : List (String × X × X)} (h : emitAll ds ks ws i as st = some o) :
    ∀ e ∈ o, ∃ (ps : List Sh) (res : Sh) (b : X), sigTy e.2.1 = some (ps, res) ∧
      e.2.2 = lamS ps b ∧ tr e.2.1 = piV (ps.map trS) (trS res) :=
  emitAllL_shape h

theorem emitXs_defShape {src : List UInt8} {o : List (String × X × X)} (h : ExprSpec.emitXs src = .ok o) :
    ∀ e ∈ o, ∃ (ps : List Sh) (res : Sh) (b : X), sigTy e.2.1 = some (ps, res) ∧
      e.2.2 = lamS ps b ∧ tr e.2.1 = piV (ps.map trS) (trS res) := by
  unfold emitXs at h
  rcases h1 : lexAll (src.length + 1) src with _ | ws <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : tokens ws with _ | toks <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with _ | ⟨ds, as⟩ <;> rw [hpd] at h <;>
    simp only at h
  · cases h
  by_cases hn : NumSpec.numOkP as = true
  · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rcases he : emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) with _ | o' <;>
      rw [he] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    cases h
    exact emitAll_shape he
  · simp only [hn, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

end Bridge.Gen.DefShape
