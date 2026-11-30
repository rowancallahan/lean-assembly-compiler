/- Bridge.Close.FullLpT2 (CLOSE-B for PROGCK-ALT-C): the typing conjuncts of a loop record's `lpB` at the full
table (`LpPartsT`): the two arms' normal forms type at `closeTab` of the program heads (`InferN.inferN` moved
along `closeTab_ext`, as `nok_loop` does for `nok`). -/
import Bridge.Close.NokComplete
import Bridge.Close.FullPdIt
import Bridge.Close.LoopGroup
import Bridge.Close.FullLpCtx
import Bridge.Gen.ProgCkFacts
import Bridge.Close.PdNok
import Bridge.Close.AtOk
import Bridge.Close.FullLpAll

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenCases
open Bridge.Gen (fragTab fragEqs)
open Bridge.Gen.InferN (KTab)
open Bridge.GenR (noNC outside)

namespace NokC

/-- **a loop def's two arms type** at `closeTab` of the program heads (the `.lp` record's `tyOk` conjuncts) -/
theorem ty_loop {kf : Nat} {o : List (String × X × X)} (hN : Gen.NamesOk o)
    (hmain : sigOf o "m" = some ([.ls], .ls)) (hsr : sigOf o "Prod.casesOn" = none ∧ sigOf o "ite" = none)
    (hnm : ∀ e ∈ o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool")
    {n : String} {ty v : X} (he : (n, ty, v) ∈ o) (hok : Gen.entryOkB (sigOf o) kf (n, ty, v) = true)
    {ps : List Sh} {res : Sh} {ls : List Nat} {Mo z T s : X} {fi : Nat} (hty : sigTy ty = some (ps, res))
    (hs : strip ps.length v = some (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s])) :
    (Ev fun K => tyOk (closeTab (Gen.progHeadsF kf o)) fragEqs (ps.reverse.map trS) K
      (N (trName n) (loopZPos ls Mo fi) ps.reverse z) (trS res) = true) ∧
    (Ev fun K => tyOk (closeTab (Gen.progHeadsF kf o)) fragEqs ((.nt :: ps.reverse).map trS) K
      (N (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s) (trS res) = true) := by
  obtain ⟨hnd, hinj, hA, -⟩ := hN.parts
  have hdef := Gen.defTab_names (kf := kf) hN (fun p hp => by rw [hmain] at hp; cases hp; rfl)
  have hx := closeTab_ext (progHeads_deq (kf := kf) hnm)
  have hbo : BodyOk (sigOf o) kf (trName n) ps res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s]) := by
    unfold Gen.entryOkB at hok
    simp only [hty, hs, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, hfi, hhd, hncz, hncs, hxz, hxs, -, -⟩
  · simp [ExprSpec.apps, noNC, outside] at hnc
  · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
    simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
    have hd := GenCases.defEqs_loop (sig := sigOf o) (k := kf) (n := n) hty hs hfi hhd
    have hKz : KTab (sigOf o) (Gen.progHeadsF kf o) kf (trName n) (loopZPos ls Mo fi) ps.reverse z :=
      fun t ht m h hh => Gen.fragTab_aux hnd hinj hA t (List.mem_flatMap.2 ⟨_, he, hd.2.2.1 t ht⟩) m h hh
    have hKs : KTab (sigOf o) (Gen.progHeadsF kf o) kf (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s :=
      fun t ht m h hh => Gen.fragTab_aux hnd hinj hA t (List.mem_flatMap.2 ⟨_, he, hd.2.2.2 t ht⟩) m h hh
    exact ⟨tyN hdef hsr hx (Nat.le_refl kf) hxz hncz hKz, tyN hdef hsr hx (Nat.le_refl kf) hxs hncs hKs⟩

end NokC

/-- **the succ arm's aux defs** (`LpPartsT.auxS`): every `auxRecs` entry of the succ arm has a parameterless head in
`closeTab` and is the def of one of the arm's own aux records `sAux` (under `AT`, as `haux_plain`) -/
theorem auxS_loop (kf : Nat) (o : List (String × X × X)) {n : String} {ty v : X} (he : (n, ty, v) ∈ o)
    {ps : List Sh} {res : Sh} {ls : List Nat} {Mo z T s : X} {fi : Nat} (hty : sigTy ty = some (ps, res))
    (hs : strip ps.length v = some (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T s]))
    (hfi : fi + 1 = ps.length) (hhd : ps.head? = some .nt)
    (hAT : AT (sigOf o) kf (.nt :: ps.reverse) s) :
    auxInB (closeTab (Gen.progHeadsF kf o))
      (((auxEqs (sigOf o) kf (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s).reverse.filterMap
        thmRK).map RK.toG)
      (auxRecs (sigOf o) kf (trName n) (loopSPos ls Mo fi z T) (.nt :: ps.reverse) s) = true := by
  unfold auxInB
  apply List.all_eq_true.mpr
  intro p hp
  have hkey := auxRecs_keys (sigOf o) kf (trName n) _ _ s p hp
  obtain ⟨t, ht, y, hy, hm⟩ := auxRecs_defs (sigOf o) kf (trName n) _ _ s hAT p hp
  obtain ⟨k, hk, -⟩ := thmRK_key' hy
  have hpk : p.1 = k := by
    unfold thmRK at hy; rw [hk] at hy; simp only at hy
    split at hy <;> (cases hy; simp [RK.toG, defsOf] at hm; rw [hm])
  obtain ⟨hd, hhd', hps⟩ := auxHead_some hk
  have htA : t ∈ allEqs kf o :=
    List.mem_flatMap.mpr ⟨_, he, (GenCases.defEqs_loop (sig := sigOf o) (k := kf) hty hs hfi hhd).2.2.2 t ht⟩
  have hph : (k, hd) ∈ Gen.progHeadsF kf o := List.mem_append_right _ (List.mem_filterMap.mpr ⟨t, htA, hhd'⟩)
  have hpre : (Gen.fragPre ++ deqHeads).lookup k = none := by
    apply Gen.lookup_none_of
    intro q hq e
    have := List.all_eq_true.mp fragPre_noaux q hq
    rw [e, ← hpk, isAux_of_IsAux hkey] at this; cases this
  obtain ⟨h', hl, hm'⟩ := lookup_some_of_mem hph
  have htab : closeTab (Gen.progHeadsF kf o) p.1 = some h' := by
    show (closeTabL _).lookup p.1 = _
    rw [hpk, closeTabL, Gen.lookup_append_none _ hpre, hl]
  have hps' : h'.ps = [] := progHeads_ps _ hm'
  simp only [Bool.and_eq_true, htab, hps', List.isEmpty_nil, true_and]
  refine List.any_eq_true.mpr ⟨y.toG, List.mem_map.mpr ⟨y, ?_, rfl⟩, List.contains_iff_mem.mpr hm⟩
  exact List.mem_filterMap.mpr ⟨t, List.mem_reverse.mpr ht, hy⟩

/-- the program-level facts `nok_loop` / `ty_loop` need, for the renamed program of an accepted source -/
theorem lpT_prog {o : List (String × X × X)} {src : List UInt8} (h : emitXs src = .ok o) :
    Gen.NamesOk (renameProg o) ∧ sigOf (renameProg o) "m" = some ([.ls], .ls) ∧
    (sigOf (renameProg o) "Prod.casesOn" = none ∧ sigOf (renameProg o) "ite" = none) ∧
    (∀ e ∈ renameProg o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool") := by
  obtain ⟨hnd, hres⟩ := Bridge.Gen.ProgAll.emitXs_names h
  refine ⟨Bridge.Gen.ProgCkFacts.namesOk_ren hnd hres, Bridge.Gen.RenProg.emitXs_main_ren h,
    Bridge.Gen.RenProg.emitXs_sig_res_ren h, fun e he => ?_⟩
  have hm : e.1 ∈ (renameProg o).map (·.1) := List.mem_map_of_mem he
  rw [Bridge.Gen.RenProg.renameProg_names] at hm
  obtain ⟨a, ha, hae⟩ := List.mem_map.1 hm
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ha
  rw [← hae, Bridge.Gen.ProgCkFacts.trName_renS (Bridge.Gen.ProgAll.nodot_of_reserved (hres e0 he0))]
  split
  · rename_i hm'; rw [hm']; decide
  · constructor <;> (intro hq; cases hq)

/-- **`LpPartsT` of a loop record** at the full table, at every large fuel, given the emitter's annotation and
decision-shape facts for the two arms (`annOk`, `DdAll`, stated for the renamed program) and `AT` of the succ arm -/
theorem lpPartsT_full2 {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (haz : Gen.Ann.annOk (sigOf (renameProg o)) kf ps.reverse z = true)
    (has : Gen.Ann.annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true)
    (hddz : NokC.DdAll z) (hdds : NokC.DdAll s) (hAT : AT (sigOf (renameProg o)) kf (.nt :: ps.reverse) s) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsT (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  obtain ⟨src, hsrc⟩ := hc.emit
  obtain ⟨hN, hmain, hsr, hnm⟩ := lpT_prog hsrc
  obtain ⟨n, ty, v⟩ := e
  have he : (n, ty, v) ∈ renameProg o := hc.mem
  have hok : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, v) = true := by
    have hp := hc.prog
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hp
    exact hp.1.1.1 _ he
  have hs : strip ps.length v = some (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := hc.body
  have hty : sigTy ty = some (ps, res) := hc.sig
  obtain ⟨hfi, hhd⟩ := hc.shape
  obtain ⟨⟨K1, hn1⟩, ⟨K2, hn2⟩⟩ := NokC.nok_loop hN hmain hsr hnm he hok hty hs haz has hddz hdds
  obtain ⟨⟨K3, ht1⟩, ⟨K4, ht2⟩⟩ := NokC.ty_loop hN hmain hsr hnm he hok hty hs
  have hax := auxS_loop kf (renameProg o) he hty hs hfi hhd hAT
  cases ps with
  | nil => cases hhd
  | cons p rest =>
    cases hhd
    refine ⟨max (max K1 K2) (max K3 K4), fun K hK => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact hn1 K (by omega)
    · exact hn2 K (by omega)
    · exact ht1 K (by omega)
    · exact ht2 K (by omega)
    · exact hax

/-- `DdAll` of both arms of a loop def of the renamed program (EXPR-1's `ddAllB` post-check, `emitXs_dd_ren`) -/
theorem lpT_dd {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    NokC.DdAll z ∧ NokC.DdAll s := by
  obtain ⟨src, hsrc⟩ := hc.emit
  have hb := NokC.ddAllB_strip _ _ _ hc.body (emitXs_dd_ren hsrc e hc.mem)
  exact ⟨NokC.ddAll_of (NokC.ddAllB_sub (.appL (.appR (.refl z))) hb),
    NokC.ddAll_of (NokC.ddAllB_sub (.appR (.lamB (.refl s))) hb)⟩

/-- `AT` of the succ arm of a loop def of the renamed program (`AT_of_xsh`, from the def's `BodyOk`) -/
theorem lpT_AT {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    AT (sigOf (renameProg o)) kf (.nt :: ps.reverse) s := by
  obtain ⟨src, hsrc⟩ := hc.emit
  obtain ⟨-, -, hsr, -⟩ := lpT_prog hsrc
  obtain ⟨n, ty, v⟩ := e
  have hok : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, v) = true := by
    have hp := hc.prog
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hp
    exact hp.1.1.1 _ hc.mem
  have hs : strip ps.length v = some (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := hc.body
  have hty : sigTy ty = some (ps, res) := hc.sig
  have hbo : BodyOk (sigOf (renameProg o)) kf (trName n) ps res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := by
    unfold Gen.entryOkB at hok
    simp only [hty, hs, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, hfi, hhd, hncz, hncs, hxz, hxs, -, -⟩
  · simp [ExprSpec.apps, GenR.noNC, GenR.outside] at hnc
  · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
    simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
    exact AT_of_xsh ⟨hsr.1, hsr.2⟩ kf _ _ res hxs hncs kf (Nat.le_refl kf)

/-- **`LpPartsT` of a loop record**, the only remaining inputs being the emitter's annotations of the two arms
(renamed program) -/
theorem lpPartsT_ann {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (haz : Gen.Ann.annOk (sigOf (renameProg o)) kf ps.reverse z = true)
    (has : Gen.Ann.annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsT (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) :=
  lpPartsT_full2 hc haz has (lpT_dd hc).1 (lpT_dd hc).2 (lpT_AT hc)

/-- **`LpParts` of a loop def**, as `lpParts_ctx` but with the `T` group from `lpPartsT_ann`: no `AuxIte`, no `DdAll`
hypotheses -/
theorem lpParts_ctx2 {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hself : selfOk e.1 s 0 = true)
    (haz : Gen.Ann.annOk (sigOf (renameProg o)) kf ps.reverse z = true)
    (has : Gen.Ann.annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true)
    (haux : auxInB (lpT o kf) (groupsOf kf (renameProg o))
      (auxRecs (sigOf (renameProg o)) kf (trName e.1) (loopZPos ls Mo fi) (Sh.nt :: ps.tail).reverse z) = true)
    (hz : ∀ n, RDn (trName e.1) (loopZPos ls Mo fi) z n →
      (gNames (RK.lp e.1 ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0)
        (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1)).toG).contains n = false)
    (hkS : ∃ K0, ∀ K, K0 ≤ K → ∀ x ∈ lpSAux o kf e ps ls Mo fi z T0 s,
      kindB (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) x = true)
    (hdBs : ((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG).all (fun g => g.all (hdB (lpT o kf))) = true) :
    ∃ K0, ∀ K, K0 ≤ K → LpParts (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      ps.tail res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  obtain ⟨a, hN⟩ := lpPartsN_full hc
  obtain ⟨b, hS⟩ := lpPartsS_full hc
  obtain ⟨c, hH⟩ := lpPartsH_full hc
  obtain ⟨d, hC⟩ := lpPartsC_full hc hself
  obtain ⟨f, hT'⟩ := lpPartsT_ann hc haz has
  obtain ⟨g, hA⟩ := lpPartsA_full hc ⟨f, hT'⟩ haux hz
  obtain ⟨i, hK⟩ := lpPartsK_full hc hkS hdBs (lpCtx_sA hc) (lpCtx_cl hc)
  refine ⟨a + b + c + d + f + g + i, fun K hK0 => lpParts_of_groups (hN K (by omega)) (hS K (by omega))
    (hH K (by omega)) (hC K (by omega)) (hT' K (by omega)) (hA K (by omega)) (hK K (by omega))⟩

end Bridge.Close
