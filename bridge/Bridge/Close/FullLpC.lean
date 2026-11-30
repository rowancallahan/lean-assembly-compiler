/- Bridge.Close.FullLpC (PROGCK-ALT-C): the `LpPartsC` conjuncts of a loop record's `lpB` at the full table. -/
import Bridge.Close.FullLpCtx
import Bridge.Close.LoopNoC
import Bridge.Close.LoopNoCEmit

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem allC_strip {P : String → Bool} : ∀ (k : Nat) (x b : X), strip k x = some b → allC P x = true → allC P b = true
  | 0, x, b, h, hx => by
    have : x = b := by simpa [strip] using h
    subst this; exact hx
  | k + 1, .lam t b', b, h, hx => by
    simp only [allC, Bool.and_eq_true] at hx
    exact allC_strip k b' b (by simpa [strip] using h) hx.2
  | _ + 1, .bv _, _, h, _ | _ + 1, .c _ _, _, h, _ | _ + 1, .app _ _, _, h, _ | _ + 1, .pi _ _, _, h, _
  | _ + 1, .lt _ _ _ _, _, h, _ | _ + 1, .nat _, _, h, _ => by simp [strip] at h

/-- the succ body `s` of a loop context has every constant `nmOk` -/
theorem loopCtx_allC {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    allC nmOk s = true := by
  obtain ⟨src, hsrc⟩ := hc.emit
  have hm := hc.mem
  simp only [renameProg, List.mem_map] at hm
  obtain ⟨e0, he0, rfl⟩ := hm
  have h1 := (emitXs_allC_nmOk hsrc e0 he0).1
  have h2 := allC_strip _ _ _ hc.body h1
  simp only [allC, Bool.and_eq_true] at h2
  exact h2.2.2

/-- the `LpPartsC` conjuncts from `selfOk` of the succ body (the open parser fact `nsc`, see `loop_succ_selfOk_ren`) -/
theorem lpPartsC_of_selfOk {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hself : selfOk e.1 s 0 = true) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsC (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  refine ⟨0, fun K _ => ⟨lp_noC _ _ hself, lp_noCs ?_ _ _ (loopCtx_allC hc)⟩⟩
  intro r hr
  simp only [lpSAux, List.mem_filterMap] at hr
  obtain ⟨a, _, ha⟩ := hr
  exact ⟨a, ha⟩

theorem lpPartsC_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hself : selfOk e.1 s 0 = true) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsC (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  exact lpPartsC_of_selfOk hc hself

end Bridge.Close
