/- Bridge.Close.FullLpT (CLOSE-B for PROGCK-ALT-C): the typing conjuncts of a loop record's `lpB` at the full
table (`LpPartsT`): the two arms' normal forms type at `closeTab` of the program heads (`InferN.inferN` moved
along `closeTab_ext`, as `nok_loop` does for `nok`). -/
import Bridge.Close.NokComplete
import Bridge.Close.FullPdIt
import Bridge.Close.LoopGroup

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

end Bridge.Close
