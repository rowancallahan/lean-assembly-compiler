/- Bridge.Close.FullLpShd: `lpCtx_hdBs`: `hdB` at the full table for the succ arm's aux records (`lpParts_ctx`'s `hdBs`). -/
import Bridge.Close.AvoidCls
import Bridge.Close.AvoidNames
import Bridge.Close.AvoidDef
import Bridge.Close.FullLpN
import Bridge.Close.FullLpT
import Bridge.Close.Hd

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Gen.InferN (KTab DefTab)
open Bridge.Close.NokC Bridge.GenCases Bridge.GenR
open Bridge.Real.NanoDen (nm nm2)

/-- the entries of an aux record: the def is `piV` of the aux head, the theorem is `t.n = k.str "eq"` -/
theorem thmRK_ent {t : Thm} {r : RK} {k : Name} {h : Head} (hr : thmRK t = some r)
    (hh : Gen.auxHead t = some (k, h)) :
    t.n = k.str "eq" ∧ ∀ en ∈ r.toG, (∃ v hint, en = Ent.d k (piV h.Ts h.B) v hint) ∨ (∃ st pf, en = Ent.t t.n st pf) := by
  have hk := Gen.auxHead_name hh
  have hn : t.n = k.str "eq" := by
    have hk2 : auxNameOf? t.n = some k := hk
    unfold auxNameOf? at hk2
    split at hk2
    · rename_i p hp
      split at hk2
      · cases hk2; exact hp
      · cases hk2
    · cases hk2
  refine ⟨hn, ?_⟩
  unfold thmRK at hr
  unfold Gen.auxHead at hh
  have hk' : Gen.auxName? t.n = some k := hk
  simp only [hk', Option.bind_eq_bind, Option.bind_some] at hr hh
  split at hr
  · rename_i A B hAB
    rw [hAB] at hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hr hh
    cases hr
    obtain ⟨-, rfl⟩ := hh
    intro en hen
    simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
    rcases hen with rfl | rfl
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩
  · rename_i hAB
    rw [hAB] at hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hr hh
    cases hr
    obtain ⟨-, rfl⟩ := hh
    intro en hen
    simp only [RK.toG, List.mem_cons, List.not_mem_nil, or_false] at hen
    rcases hen with rfl | rfl
    · exact Or.inl ⟨_, _, rfl⟩
    · exact Or.inr ⟨_, _, rfl⟩

theorem lpCtx_hdBs {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ((lpSAux o kf e ps ls Mo fi z T0 s).map RK.toG).all (fun g => g.all (hdB (lpT o kf))) = true := by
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
  have hf := tform_prog hdot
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
    have hKs : KTab (sigOf (renameProg o)) (Gen.progHeadsF kf (renameProg o)) kf (trName n)
        (loopSPos ls Mo fi z T0) (.nt :: (Sh.nt :: ps').reverse) s :=
      fun t ht m h hh => Gen.fragTab_aux hnd' hinj hA t (List.mem_flatMap.2 ⟨_, hmem, hd.2.2.2 t ht⟩) m h hh
    refine List.all_eq_true.2 fun g hg => List.all_eq_true.2 fun en hen => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
    have hlf := lfree_auxRec hr en hen
    obtain ⟨t, ht, hrt⟩ := List.mem_filterMap.1 hr
    have ht' := List.mem_reverse.1 ht
    obtain ⟨k, hk⟩ : ∃ k, Gen.auxName? t.n = some k := by
      unfold thmRK at hrt
      cases h : Gen.auxName? t.n with
      | none => rw [h] at hrt; cases hrt
      | some k => exact ⟨k, rfl⟩
    obtain ⟨h, hh⟩ := Gen.auxHead_isSome (t := t) hk
    obtain ⟨hteq, hent⟩ := thmRK_ent hrt hh
    have htab : lpT o kf k = some h := hx _ _ (hKs t ht' k h hh)
    have hdefs := hd.2.2.2 t ht'
    unfold hdB
    rw [hlf, Bool.true_and]
    rcases hent en hen with ⟨v', hint, rfl⟩ | ⟨st, pf, rfl⟩
    · obtain ⟨-, -, -, hps, hsc⟩ := def_heads _ kf n ty v hdefs hh
      simp only [htab, hps, hsc]
      simp
    · -- a theorem: no table entry at `k.str "eq"`
      have hcl : closeName t.n = true := by
        obtain ⟨r0, hr0, hcr⟩ := hD_ren hdot (n, ty, v) hmem
        have hpre := thmRK_pre (sigOf (renameProg o)) kf (trName n) _ _ _ ht' hrt t.n
          (List.mem_map.2 ⟨_, hen, rfl⟩ : t.n ∈ gNames r.toG)
        exact closeName_of ⟨r0, IsPre.root hpre hr0, hcr⟩
      obtain ⟨e'', he'', j0, hj0⟩ := auxKey_isAt hA (k, h)
        (List.mem_filterMap.2 ⟨t, List.mem_flatMap.2 ⟨_, hmem, hdefs⟩, by rw [hh]⟩)
      have hj0' : IsAt (trName e''.1) j0 k := hj0
      obtain ⟨s0, x0, hk0⟩ := isAt_shape hj0'
      have hT := hf e'' he''
      have hm : t.n ≠ nm "m" := by
        rw [hteq, hk0]; intro h'; simp [nm] at h'
      have hnone : lpT o kf t.n = none := by
        refine lpT_none hA hcl hm (fun e' he' h' => ?_) (fun e' he' j h' => ?_)
        · have h2 := hf e' he'
          rw [hteq, hk0] at h'
          rcases h2 with h2 | ⟨y, h2⟩ <;> rw [h2] at h' <;> simp at h'
        · obtain ⟨s1, x1, hk1⟩ := isAt_shape h'
          rw [hteq, hk0] at hk1
          simp only [Name.str.injEq] at hk1
          have h3 := hf e' he'
          rcases hT with hT | ⟨y, hT⟩ <;> rcases h3 with h3 | ⟨y', h3⟩ <;>
            simp_all [Name.str.injEq]
      simp only [hnone]
      rfl

end Bridge.Close
