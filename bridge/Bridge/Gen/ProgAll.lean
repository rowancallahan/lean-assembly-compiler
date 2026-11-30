/- Bridge.Gen.ProgAll: `progOnlyB` (GenOkF's program-only conjuncts) for EVERY program the front end accepts. -/
import Bridge.Gen.XshProg
import Bridge.Gen.KProg
import Bridge.Gen.DefTab
import Bridge.Gen.AllEqsOk
import Bridge.Gen.PreThmsOk
import Bridge.Gen.HeadsSc

namespace Bridge.Gen.ProgAll
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- the names `emitXs` accepts: distinct and not reserved (hence dot-free) -/
theorem emitXs_names {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    (o.map (·.1)).Nodup ∧ ∀ e ∈ o, reserved e.1 = false := by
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
    rename_i hnm
    cases h
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
    obtain ⟨hdup, hres⟩ := hnm
    refine ⟨nodup_of_eraseDups _ _ (Nat.le_refl _) hdup, fun e hm => ?_⟩
    simp only [List.any_eq_false] at hres
    simpa using hres e.1 (List.mem_map.mpr ⟨e, hm, rfl⟩)
  · simp only [hn, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

theorem nodot_of_reserved {s : String} (h : reserved s = false) : '.' ∉ s.toList := by
  intro hd
  simp only [reserved, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact h.1 '.' hd (by decide)

theorem sigOf_reserved {o : List (String × X × X)} (hr : ∀ e ∈ o, reserved e.1 = false) {n : String}
    (hn : reserved n = true) : sigOf o n = none := by
  unfold sigOf
  cases hl : o.lookup n with
  | none => rfl
  | some p =>
    have := hr _ (Bridge.GenCases.lookup_mem hl)
    simp only at this; rw [hn] at this; cases this

theorem sig_res {o : List (String × X × X)} (hr : ∀ e ∈ o, reserved e.1 = false) :
    sigOf o "Prod.casesOn" = none ∧ sigOf o "ite" = none :=
  ⟨sigOf_reserved hr (by decide), sigOf_reserved hr (by decide)⟩

open Bridge.Gen.InferN in
/-- **`progOnlyB` for every program the front end accepts** (with the main `m : List UInt8 → List UInt8`):
GenOkF's program-only conjuncts hold at some fuels, so they are never run per program. -/
theorem progOnly_all {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hmain : sigOf o "m" = some ([.ls], .ls)) : ∃ K kf, Gen.progOnlyB K kf o = true := by
  obtain ⟨hnd, hres⟩ := emitXs_names h
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => nodot_of_reserved (hres e he)
  obtain ⟨kf, hprog, hflB⟩ := progOk_emitXs h hmain
  have hdef := Gen.defTab_prog (kf := kf) hnd hdot hres (fun p hp => by rw [hmain] at hp; cases hp; rfl)
  have hsr := sig_res hres
  have hsig := GenMain.sigFlat_of hflB
  have hph := Gen.progHeads_sc kf o
  have hK := Gen.fragTab_aux (kf := kf) hnd hdot
  have hent : ∀ e ∈ o, Gen.entryOkB (sigOf o) kf e = true := by
    unfold Gen.progOkB at hprog
    simp only [Bool.and_eq_true] at hprog
    exact List.all_eq_true.1 hprog.1.1.1
  have hE : ∀ t ∈ Gen.fragThms kf o, ThmE (Gen.progHeadsF kf o) t := by
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact thmsAll_ok _ t ht
    · obtain ⟨e, he, ht'⟩ := List.mem_flatMap.1 ht
      obtain ⟨n, ty, v⟩ := e
      have hl : o.lookup n = some (ty, v) := GenNorm.lookup_of_nodup hnd he
      have hsn : sigOf o n = sigTy ty := by unfold sigOf; rw [hl]; rfl
      exact defEqs_all_ok hdef hsr hsig hph hsn (hent _ he)
        (fun t' ht'' m hd hh => hK t' (List.mem_flatMap.2 ⟨_, he, ht''⟩) m hd hh) t ht'
  obtain ⟨K0, hK0⟩ := uniformK _ hE
  refine ⟨K0, kf, ?_⟩
  have hkb : Gen.kbOkB (fragTab (Gen.progHeadsF kf o)) (Gen.fragThms kf o) = true := by
    unfold Gen.fragThms
    have h1 := thmsAll_kb (fragTab (Gen.progHeadsF kf o))
    have h2 := Gen.kbOk_all (kf := kf) hnd hdot
    unfold Gen.kbOkB at h1 h2 ⊢
    rw [List.all_append, h1, h2]; rfl
  unfold Gen.progOnlyB
  rw [hprog, hflB, hkb, List.all_eq_true.2 fun t ht => hK0 K0 (Nat.le_refl _) t ht]; rfl

end Bridge.Gen.ProgAll
