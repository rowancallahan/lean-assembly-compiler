/- Bridge.Close.Final (CLOSE-B): **the general theorem with ONE prelude acceptance and no per-program checker run.**

Hypotheses: con-leche accepts the fixed prelude stream `pre` (once, `acc`), and the Bool check `CloseOk` holds of the
program `o` and `pre`. The env is the prelude's, extended checker-free by the program's records (`envClose`).
Conclusion: there is a model `M` of that env such that
* (δ) every program def `n := val` of `o` has `Denotes (tr val) (M.cval n)`: `M` interprets the ORIGINAL emitted
  defs by their values;
* every run of `m` is the con-leche denotation of `tr mainX` at the input. -/
import Bridge.Close.Lists

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2 encL)

universe w

/-- the prelude's env extended by the program's records -/
def envClose (envPre : Env) (kf : Nat) (o : List (String × X × X)) : Env := extL envPre (recsOf kf o)

theorem lookup_name {n : Name} {h : Head} : ∀ {L : List (Name × Head)}, L.lookup n = some h → ∃ p ∈ L, p.1 = n
  | [], hl => by simp at hl
  | p :: ps, hl => by
    simp only [List.lookup] at hl
    split at hl
    · rename_i hb; exact ⟨p, List.mem_cons_self, (beq_iff_eq.mp hb).symm⟩
    · obtain ⟨q, hq, e⟩ := lookup_name hl; exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem close_frag (V : Type w) [SetTheory V] (o : List (String × X × X))
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (acc : Cached.checkDecls .verified pins pre = .ok envPre) {K kf : Nat} (hok : CloseOk K kf o pre = true) :
    ∃ M : Model V (envClose envPre kf o), CvalParams M ∧
      (∀ e ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (envClose envPre kf o) φ ρ (tr e.2.2) (M.cval (trName e.1) φ)) ∧
      ∀ (inp out : List UInt8), Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval (envClose envPre kf o) φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval (envClose envPre kf o) φ ρ (encL out) Y →
            Denotes M.cval (envClose envPre kf o) φ (push x ρ) (tr NanoTiny.mainX) Y := by
  simp only [CloseOk, Bool.and_eq_true, and_assoc] at hok
  obtain ⟨hpre, hcas, hfr, hnd, hhd, hall, hheads, hmR, hstored, horig, hthok, hprog, hsf, hkb⟩ := hok
  have hnd' := of_decide_eq_true hnd
  have hpre' := hpre
  simp only [preOkM, Bool.and_eq_true, List.all_eq_true] at hpre'
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpre'.1.1.1.2
  have hnat : natLitSupported envPre = true := NatLit.natLit_of_accepted V acc hb hpin'
  obtain ⟨M0, hP0⟩ := model_exists' V pins pre envPre acc
  have hst0 := stores_of_accepted V acc
  have hfresh : ∀ n ∈ recNames (recsOf kf o), envPre.find? n = none := fun n hn =>
    find_none_of_skel acc (by
      simp only [freshB, List.all_eq_true] at hfr
      simpa using hfr n hn)
  -- the prelude's stored `Prod.casesOn` and `pcases_mk`
  simp only [preCasesB, Bool.and_eq_true] at hcas
  have fC : ∃ cC : ConstantInfo, envPre.find? (nm2 "Prod" "casesOn") = some cC ∧
      cC.toConstantVal.type.resetMeta = pcasesTyD ∧ cC.toConstantVal.levelParams = pcN := by
    obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp hcas.1
    match d, hd, hp with
    | .defnDecl cv v hint, hd, hp =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨c, hf, hlp, han⟩ := hst0 _ hd cv rfl
      refine ⟨c, hp.1.1 ▸ hf, ?_, hlp.trans hp.1.2⟩
      rw [han, hp.2]
  have fM : ∃ cM : ConstantInfo, envPre.find? (nm "pcases_mk") = some cM ∧
      cM.toConstantVal.type.resetMeta = pcasesMkStmt := by
    obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp hcas.2
    match d, hd, hp with
    | .thmDecl cv v, hd, hp =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨c, hf, -, han⟩ := hst0 _ hd cv rfl
      exact ⟨c, hp.1 ▸ hf, by rw [han, hp.2]⟩
  have hEqS : HeadSem M0 (nm "Eq") Gen.eqHead :=
    fragPreSemM acc hnat M0 hpre (nm "Eq", Gen.eqHead) (by decide +kernel) (by decide)
  have hB0 : BB Gen.fragEqs (recsOf kf o) M0 :=
    ⟨⟨hP0, hnat, eqsOk_preM acc hnat M0 hP0 hpre, fC, fM, fun φ ρ => ⟨_, hEqS.den φ ρ [L1] (by decide)⟩⟩,
      fun r hr hf => absurd (hfresh r.k (List.mem_flatMap.mpr ⟨r, hr, by simp⟩)) hf⟩
  -- the table before any record: the prelude's heads
  have htab0 : TabOk M0 (tabB (Gen.fragTab (Gen.progHeadsF kf o)) (recsOf kf o)) := by
    intro n hd hn
    simp only [tabB, tabOff] at hn
    by_cases hc : (recNames (recsOf kf o)).contains n = true
    · rw [if_pos hc] at hn; cases hn
    · rw [if_neg hc] at hn
      have hm : n ≠ nm "m" := fun e => hc (e ▸ hmR)
      simp only [Gen.fragTab, Gen.fragTabL] at hn
      cases hl : Gen.fragPre.lookup n with
      | some h' =>
        rw [Gen.lookup_append_some _ hl] at hn; cases hn
        exact Gen.lookup_sem (P := fun n h => n ≠ nm "m" → HeadSem M0 n h)
          (fun p hp hm' => fragPreSemM acc hnat M0 hpre p hp hm') hl hm
      | none =>
        rw [Gen.lookup_append_none _ hl] at hn
        obtain ⟨p, hp, e⟩ := lookup_name hn
        have := List.all_eq_true.mp hheads p hp
        rw [e] at this
        exact absurd this hc
  have hku := key_uniq hnd'
  obtain ⟨M', hst', hB', htab', -, -, hδ⟩ := rec_fold (Gen.fragTab (Gen.progHeadsF kf o)) (BB Gen.fragEqs (recsOf kf o))
    (recsOf kf o)
    (fun r rs hsuf env M hB htab hk hn => by
      obtain ⟨S, hS, e⟩ := suffix_map RK.toRec hsuf
      match S, hS, e with
      | x :: xs, hS, e =>
        simp only [List.map_cons, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hx := allSuf_at hall hS
        exact bb_step hku.1 hku.2 (hsuf.mem List.mem_cons_self) hB hk hn
          (kind_step x hx hB (by simpa using htab) hk hn))
    (fun r hr => by
      have h := List.all_eq_true.mp hhd r hr
      simp only [hdB, Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨fun hd ht => ?_, h.1.1.2, h.1.2, h.2⟩
      have h1 := h.1.1.1
      rw [ht] at h1
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩)
    (recsOf kf o) (List.suffix_refl _) M0 hst0 hB0 htab0 hfresh hnd'
  have eT : tabB (Gen.fragTab (Gen.progHeadsF kf o)) [] = Gen.fragTab (Gen.progHeadsF kf o) := by
    funext n; simp [tabB, tabOff, recNames]
  rw [eT] at htab'
  have hthms : ThmsOk (recDs pre (recsOf kf o)) (Gen.fragTab (Gen.progHeadsF kf o)) Gen.fragEqs (Gen.fragThms kf o) := by
    intro t ht
    refine ⟨?_, K, List.all_eq_true.mp hthok t ht⟩
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hv⟩ := Gen.of_hasThm (hpre'.1.1.1.1.2 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      exact ⟨v, recDs_mem_ds hv⟩
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hstored t ht) with h | h
      · obtain ⟨v, hv⟩ := Gen.of_hasThm h
        exact ⟨v, recDs_mem_ds hv⟩
      · obtain ⟨r, hr, hrt⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hrt
        have := recDs_mem_t (ds := pre) hr
        simp only [Rec.tD, hrt.1, hrt.2] at this
        exact ⟨r.pf, this⟩
  refine ⟨M', hB'.1.hP, fun e he φ ρ => ?_, GenMain.general_frag_M o hst' hB'.1.hP hB'.1.hnat htab' hB'.1.heqs
    hthms hsf (Gen.progOk_of hprog) (Gen.htabG_frag _) (fun p hp => hp) (fun t ht => List.mem_append_left _ ht)
    (Gen.kbHeads_of hkb) (Gen.main_of hprog)⟩
  obtain ⟨r, hr, hre⟩ := List.any_eq_true.mp (List.all_eq_true.mp horig e he)
  simp only [Bool.and_eq_true, beq_iff_eq] at hre
  have := hδ r hr φ ρ
  rw [hre.1.1, hre.2] at this
  exact this

end Bridge.Close
