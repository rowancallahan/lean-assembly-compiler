/- Bridge.Close.FullLpSelf (PROGCK-ALT-C): `selfOk` of a loop record's succ arm, from `LoopCtx` alone
(glue from GEN-FACTS' `Bridge.Close.emitXs_loop_selfOk`). -/
import Bridge.Close.FullLpS
import Bridge.Close.LoopNsc
import Bridge.Gen.Calls

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Close (renX renN renDom renameProg strip_renX)
open Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg Bridge.Gen.NoFuel Bridge.Gen.EmitScope

open Bridge.Gen.ShapeB in
theorem lpCtx_self {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    selfOk e.1 (Gen.placeOf ps fi) s 0 = true := by
  obtain ⟨src, hsrc⟩ := hc.emit
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 hc.mem
  obtain ⟨hnd, hres⟩ := Bridge.Gen.ProgAll.emitXs_names hsrc
  have hD : ∀ n ∈ renDom o, reserved n = false := fun n hn => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hn).1
    exact hres e he
  obtain ⟨ds, as, st, hw, he, hlen, hsp⟩ := Bridge.Close.emitXs_loop_selfOk hsrc
  obtain ⟨hol, hspec⟩ := emitAll_spec he
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem he0
  obtain ⟨di, ty, v, b, e1, e2, e3, e4⟩ := hsp j (by omega)
  rw [List.getElem?_eq_getElem hj, hje] at e2
  simp only [Option.some.injEq] at e2
  subst e2
  have hty := emitDef_ty e3
  obtain ⟨bx, hv, -⟩ := emitDef_scope e3
  have hsig := hc.sig
  have hbody := hc.body
  simp only [hty, hv] at hsig hbody
  rw [piX_eq, renX_piX' hD, renX_shTy hD, sigTy_piX' _ _ (clean_mv (hw _ (List.mem_of_getElem? e1)))] at hsig
  simp only [Option.some.injEq, Prod.mk.injEq] at hsig
  obtain ⟨rfl, rfl⟩ := hsig
  rw [lamX_eq, renX_lamX' hD] at hbody
  have hst := strip_lamX' (renX (renDom o) bx) (((mv di.cj di.params).map psSh).map shTy)
  rw [List.length_map] at hst
  rw [hst] at hbody
  simp only [Option.some.injEq] at hbody
  by_cases hl : ∀ z s, b ≠ .loop z s
  · have hD2 : ∀ (i : Nat) (d : DefI), ds[i]? = some d →
        nameS d.name ∉ resNames ∧ sigOf o (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res) := by
      intro i d hi
      have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
      obtain ⟨di, ty, v, b, f1, f2, f3⟩ := hspec i hil
      simp only [Nat.zero_add] at f1
      rw [hi] at f1; cases f1
      have hm : (nameS d.name, ty, v) ∈ o := List.mem_of_getElem? f2
      refine ⟨reserved_res (hres _ hm), ?_⟩
      simp [sigOf, lookup_nodup hnd hm, emitDef_ty f3, sigTy_def (hw _ (List.mem_of_getElem? hi))]
    have hP : ∀ n, VType.primSig n ≠ none → sigOf o n = none := by
      intro n hn
      rcases hlk : o.lookup n with _ | ⟨ty, v⟩
      · simp [sigOf, hlk]
      · exact absurd (reserved_prim (hres _ (lookup_mem hlk))) hn
    obtain ⟨bx', hv', hn⟩ := emitDef_plain_noNC hD2 (hD2 _ _ e1) hP hl e3
    rw [hv] at hv'
    rw [← lamX_inj _ hv'] at hn
    have := noNC_renX (D := renDom o) _ hn
    rw [hbody] at this
    simp [noNC, outside] at this
  · obtain ⟨z', s', hb⟩ : ∃ z s, b = .loop z s :=
      Classical.byContradiction fun hc => hl (fun z s hb => hc ⟨z, s, hb⟩)
    obtain ⟨zx, sx, k, hv', hself, hk⟩ := e4 z' s' hb
    rw [hv] at hv'
    have hbx := lamX_inj _ hv'
    subst hbx
    simp only [ExprSpec.apps, List.foldl, renX, renN_res hD (n := "Nat.casesOn") (by decide), renX_shTy hD] at hbody
    simp only [X.app.injEq, X.c.injEq, X.lam.injEq, X.bv.injEq, true_and] at hbody
    obtain ⟨⟨⟨-, rfl⟩, -⟩, -, rfl⟩ := hbody
    have hp : Gen.placeOf ((mv di.cj di.params).map psSh) k = min di.cj (di.params.length - 1) := by
      rw [Gen.placeOf, List.length_map, mv_length, hk]; omega
    rw [hp]; exact hself

end Bridge.Close
