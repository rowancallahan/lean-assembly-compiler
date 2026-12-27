/- Bridge.Close.FullLpSzX: `lpCtx_hauxZ`: the zero arm's aux records are in the groups (`auxInB`; `lpParts_ctx`'s `haux`). -/
import Bridge.Close.FullLpA
import Bridge.Close.AvoidX
import Bridge.Close.FullLpT
import Bridge.Close.NokComplete
import Bridge.Gen.RenProg
import Bridge.Gen.ProgAll
import Bridge.Gen.AuxTab
import Bridge.GenNames
import Bridge.Close.AvoidGen

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Gen.InferN (KTab DefTab)
open Bridge.Gen.Ann (annOk)
open Bridge.Close.NokC Bridge.GenCases Bridge.GenR

theorem lpCtx_hauxZ {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s)
    (hite : AuxIte (sigOf (renameProg o)) kf (loopZPos ls Mo fi) (mv (Gen.placeOf ps fi) (Sh.nt :: restOf ps fi)).reverse z) :
    auxInB (lpT o kf) (groupsOf kf (renameProg o))
      (auxRecs (sigOf (renameProg o)) kf (trName e.1) (loopZPos ls Mo fi) (mv (Gen.placeOf ps fi) (Sh.nt :: restOf ps fi)).reverse z) = true := by
  obtain ⟨⟨src, hsrc⟩, hprog, hmem, hsig, hbody, hfi, hhd⟩ := hc
  obtain ⟨n, ty, v⟩ := e
  cases ps with
  | nil => simp at hhd
  | cons a ps' =>
  simp only [List.head?_cons, Option.some.injEq] at hhd
  subst hhd
  obtain ⟨hnd, hres⟩ := Gen.ProgAll.emitXs_names hsrc
  have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
  have hN := namesOk_renameProg hnd hdot
  have hmain := Gen.RenProg.emitXs_main_ren hsrc
  have hnm : ∀ e ∈ renameProg o, trName e.1 ≠ NanoDen.nm "Decidable" ∧ trName e.1 ≠ NanoDen.nm "instDecidableEqBool" := by
    intro e he
    have h := deqHeads_ren hdot e he
    constructor <;> intro h' <;> rw [h'] at h <;> simp [deqHeads] at h
  have hok : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, v) = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog
    exact hprog.1.1.1 _ hmem
  have hbo : BodyOk (sigOf (renameProg o)) kf (trName n) (Sh.nt :: ps') res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := by
    unfold Gen.entryOkB at hok
    simp only [hsig, hbody, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  obtain ⟨hnd', hinj, hA, -⟩ := hN.parts
  have hph := progHeads_deq (kf := kf) hnm
  have hx := closeTab_ext hph
  rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, hfi', hhd', hncz, hncs, hxz, hxs, -, -⟩
  · simp [ExprSpec.apps, noNC, outside] at hnc
  · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
    simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
    have hd := GenCases.defEqs_loop (sig := sigOf (renameProg o)) (k := kf) (n := n) hsig hbody hfi hhd'
    have hKz : KTab (sigOf (renameProg o)) (Gen.progHeadsF kf (renameProg o)) kf (trName n) (loopZPos ls Mo fi)
        (Sh.nt :: ps').reverse z :=
      fun t ht m h hh => Gen.fragTab_aux hnd' hinj hA t (List.mem_flatMap.2 ⟨_, hmem, hd.2.2.1 t ht⟩) m h hh
    have hshape : fi + 1 = (Sh.nt :: ps').length ∧ (Sh.nt :: ps').head? = some Sh.nt := ⟨hfi, rfl⟩
    refine auxInB_of fun p hp => ?_
    obtain ⟨t, ht, r, hd', hr, hpm, hah, hps⟩ := auxRecs_rec _ kf (trName n) _ _ _ hite p hp
    refine ⟨⟨hd', hx _ _ (hKz t ht _ _ hah), hps⟩, ?_⟩
    have hrD : r ∈ defRecs (sigOf (renameProg o)) kf (n, ty, v) := by
      unfold defRecs
      rw [hsig]; simp only; rw [hbody]; simp only
      rw [ite_eq_left hshape]
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      exact List.mem_filterMap.2 ⟨t, List.mem_reverse.2 ht, hr⟩
    have hrF : r ∈ (renameProg o).flatMap (defRecs (sigOf (renameProg o)) kf) :=
      List.mem_flatMap.2 ⟨_, hmem, hrD⟩
    obtain ⟨z', hz', hzg⟩ := dd_cover _ [] r hrF
    refine ⟨z'.toG, ?_, ?_⟩
    · exact List.mem_map.2 ⟨z', by rw [← dedupRK_eq] at hz'; exact hz', rfl⟩
    · rw [hzg]; exact hpm

end Bridge.Close
