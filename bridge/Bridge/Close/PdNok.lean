/- Bridge.Close.PdNok (ENTRY-SRC): the last input of the `.pd` slice. For every `emitXs`-accepted `o`, `PdNokTy` holds
of `renameProg o` at all large fuels: `nok` by NOK-COMPLETE's `nok_plain` on the renamed program, `tyOk` by `def_hty`
(the def's own equation's `Thm.ok`, part of `fragThms` ok, `ProgCkFacts`). -/
import Bridge.Close.PdFacts
import Bridge.Close.PdInputs
import Bridge.Close.NokComplete
import Bridge.Close.DdRen
import Bridge.Gen.AnnRen

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

theorem plain_of_noNC {b : X} (h : GenR.noNC b = true) :
    ∀ ls Mo fi z T s, b ≠ .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) := by
  rintro ls Mo fi z T s rfl
  simp [GenR.noNC, GenR.outside] at h

/-- the renamed program's names are not `deqHeads` names -/
theorem ren_names_deq {o : List (String × X × X)} (hres : ∀ e ∈ o, reserved e.1 = false) :
    ∀ e ∈ renameProg o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool" := by
  intro e he
  have hm : e.1 ∈ (renameProg o).map (·.1) := List.mem_map_of_mem he
  rw [Gen.RenProg.renameProg_names] at hm
  obtain ⟨a, ha, hae⟩ := List.mem_map.1 hm
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 ha
  have hdot := Gen.ProgAll.nodot_of_reserved (hres e0 he0)
  rw [← hae, Gen.ProgCkFacts.trName_renS hdot]
  split
  · rename_i h0
    have := hres e0 he0
    constructor <;> intro h1 <;> simp [NanoDen.nm] at h1 <;> rw [h0] at h1 <;> exact absurd h1 (by decide)
  · constructor <;> intro h1 <;> simp [NanoDen.nm] at h1

/-- **`PdNokTy` of the renamed program**, from the renamed program's annotations and `ddAllB` -/
theorem emitXs_pdNokTy_of {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hann : ∃ k, ∀ kf, k ≤ kf → ∀ e ∈ renameProg o, Gen.Ann.entryAnn (sigOf (renameProg o)) kf e = true)
    (hdd : ∀ e ∈ renameProg o, ddAllB e.2.2 = true) :
    Ev2 fun K kf => PdNokTy K kf (renameProg o) := by
  obtain ⟨hnd, hres⟩ := Gen.ProgAll.emitXs_names h
  have hN := Gen.ProgCkFacts.namesOk_ren hnd hres
  have hmain := Gen.RenProg.emitXs_main_ren h
  have hsr := Gen.RenProg.emitXs_sig_res_ren h
  have hnm := ren_names_deq hres
  obtain ⟨kfA, hA⟩ := Gen.ProgCkFacts.emitXs_progCk_facts_ev h
  obtain ⟨kfB, hB⟩ := hann
  refine ⟨max kfA kfB, fun kf hkf => ?_⟩
  obtain ⟨K1, hK1⟩ := hA kf (by omega)
  have hprog := (hK1 K1 (Nat.le_refl _)).1
  have hann' := hB kf (by omega)
  -- nok, uniformly over the program's entries
  have hnok : ∃ K0, ∀ K, K0 ≤ K → ∀ e ∈ renameProg o, ∀ (ps : List Sh) (res : Sh) (b : X),
      sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → GenR.noNC b = true →
      nok (sigOf (renameProg o)) kf K (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs (trName e.1) 0
        ps.reverse b = true := by
    refine Gen.InferN.uniformK (P := fun K (e : String × X × X) => ∀ (ps : List Sh) (res : Sh) (b : X),
      sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b → GenR.noNC b = true →
      nok (sigOf (renameProg o)) kf K (closeTab (Gen.progHeadsF kf (renameProg o))) Gen.fragEqs (trName e.1) 0
        ps.reverse b = true) _ fun e he => ?_
    obtain ⟨n, ty, v⟩ := e
    cases hs : sigTy ty with
    | none => exact ⟨0, fun K _ ps res b hs' => by simp_all⟩
    | some p =>
      obtain ⟨ps, res⟩ := p
      cases hb : strip ps.length v with
      | none => exact ⟨0, fun K _ ps' res' b hs' hb' => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'; simp_all⟩
      | some b =>
        by_cases hnc : GenR.noNC b = true
        · have hok : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, v) = true := by
            unfold Gen.progOkB at hprog
            simp only [Bool.and_eq_true, List.all_eq_true] at hprog
            exact hprog.1.1.1 _ he
          have hdd' : NokC.DdAll b := NokC.ddAll_of (NokC.ddAllB_strip _ _ _ hb (hdd _ he))
          obtain ⟨K0, hK0⟩ := NokC.nok_plain hN hmain hsr hnm he hok (hann' _ he) hs hb hnc hdd'
          refine ⟨K0, fun K hK ps' res' b' hs' hb' _ => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'
          simp only [hb, Option.some.injEq] at hb'; subst hb'
          exact hK0 K hK
        · exact ⟨0, fun K _ ps' res' b' hs' hb' hnc' => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'
            simp only [hb, Option.some.injEq] at hb'; subst hb'; exact absurd hnc' hnc⟩
  obtain ⟨K2, hK2⟩ := hnok
  refine ⟨max K1 K2, fun K hK n ty val ps res b he hs hb hnc => ⟨hK2 K (by omega) _ he ps res b hs hb hnc, ?_⟩⟩
  exact def_hty he hs hb (plain_of_noNC hnc) (hK1 K (by omega)).2.2.2

/-- **the `.pd` slice** for every `emitXs`-accepted program, given the renamed program's annotations and `ddAllB` -/
theorem pdSlice_of {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hann : ∃ k, ∀ kf, k ≤ kf → ∀ e ∈ renameProg o, Gen.Ann.entryAnn (sigOf (renameProg o)) kf e = true)
    (hdd : ∀ e ∈ renameProg o, ddAllB e.2.2 = true) :
    Ev2 fun K kf => KindOk K kf (renameProg o) RK.isPd :=
  pdSlice_emit h (emitXs_pdNokTy_of h hann hdd)

/-- the renamed program's values pass `ddAllB` -/
theorem emitXs_dd_ren {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ renameProg o, ddAllB e.2.2 = true := by
  obtain ⟨-, hres⟩ := Gen.ProgAll.emitXs_names h
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  exact ddAllB_ren (Gen.RenProg.hD_of hres) _ (Gen.DdAll.emitXs_dd h e0 he0)

/-- **THE `.pd` SLICE**: for every `emitXs`-accepted program, every `.pd` record of the renamed program passes `kindB`
at the full table, at all large fuels -/
theorem pdSlice_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    Ev2 fun K kf => KindOk K kf (renameProg o) RK.isPd :=
  pdSlice_of h (Gen.AnnRen.emitXs_ann_ren h) (emitXs_dd_ren h)

end Bridge.Close
