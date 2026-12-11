/- Bridge.Close.Final (CLOSE-B): **the general theorem with ONE prelude acceptance and no per-program checker run.**

Hypotheses: con-leche accepts the fixed prelude stream `pre` (once, `acc`), and the Bool check `CloseOk` holds of the
program `o` and `pre`. The env is the prelude's, extended checker-free by the program's records (`envClose`).
Conclusion: there is a model `M` of that env such that
* (δ) every program def `n` of `o` has `Denotes (tr v) (M.cval n)` where `v := (Gen.genDef …).val` is the value the
  generator EMITS: the source value itself for a plain def, and for a fuel loop its `Nat.rec` translation (not the
  source's `Nat.casesOn` + self-call; no Lean theorem relates the two beyond the equations `n.zero`/`n.succ`);
* every byte list's encoding `encL bs` denotes in `M`;
* every run of `m` is the con-leche denotation of `tr mainX` at the input. -/
import Bridge.Close.Lists
import Bridge.Close.Prelude
import Bridge.Close.Names
import Bridge.Close.Sep
import Bridge.Gen.Local

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2 encL)

universe w

/-- the prelude's env extended by the program's records -/
def envClose (envPre : Env) (kf : Nat) (o : List (String × X × X)) : Env := extL envPre (groupsOf kf o)

theorem lookup_name {n : Name} {h : Head} : ∀ {L : List (Name × Head)}, L.lookup n = some h → ∃ p ∈ L, p.1 = n
  | [], hl => by simp at hl
  | p :: ps, hl => by
    simp only [List.lookup] at hl
    split at hl
    · rename_i hb; exact ⟨p, List.mem_cons_self, (beq_iff_eq.mp hb).symm⟩
    · obtain ⟨q, hq, e⟩ := lookup_name hl; exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem thm_stored {pre : Array Declaration} {env : Env} (hst : Stores pre env) {n : Name} {stmt : Expr}
    (h : preThmB pre n stmt = true) : ∃ c, env.find? n = some c ∧ c.toConstantVal.type.resetMeta = stmt := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hd, hp with
  | .thmDecl cv v, hd, hp =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨c, hf, -, han⟩ := hst _ hd cv rfl
    exact ⟨c, hp.1 ▸ hf, by rw [han, hp.2]⟩

theorem def0_stored {pre : Array Declaration} {env : Env} (hst : Stores pre env) {n : Name} {T : Expr}
    (h : preDef0B pre n T = true) :
    ∃ c, env.find? n = some c ∧ c.toConstantVal.levelParams = [] ∧ c.toConstantVal.type.resetMeta = T := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hd, hp with
  | .defnDecl cv v hint, hd, hp =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
    obtain ⟨c, hf, hlp, han⟩ := hst _ hd cv rfl
    exact ⟨c, hp.1.1 ▸ hf, hlp.trans hp.1.2, by rw [han, hp.2]⟩

theorem thm0_stored {pre : Array Declaration} {env : Env} (hst : Stores pre env) {n : Name} {stmt : Expr}
    (h : preThm0B pre n stmt = true) :
    ∃ c, env.find? n = some c ∧ c.toConstantVal.levelParams = [] ∧ c.toConstantVal.type.resetMeta = stmt := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hd, hp with
  | .thmDecl cv v, hd, hp =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hp
    obtain ⟨c, hf, hlp, han⟩ := hst _ hd cv rfl
    exact ⟨c, hp.1.1 ▸ hf, hlp.trans hp.1.2, by rw [han, hp.2]⟩

/-- the pinned Nat block installs `Nat.rec` at its pinned type -/
theorem natRec_of_accepted (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) {block : List ConstantInfo} {nP : Nat}
    (hmem : Declaration.indDecl block nP ∈ ds) (hpin : basisPinHit block = some .natK) :
    ∃ cR, env.find? (nm2 "Nat" "rec") = some cR ∧ cR.toConstantVal.type.resetMeta = nrecTyD (nm "u") ∧
      cR.toConstantVal.levelParams = [nm "u"] := by
  have h := NatLit.checkDecls_step_mem V accepted hmem natRecA (NatLit.natPin_step hpin natRecA (by
    show natRecA ∈ [natA, natZeroA, natSuccA, natRecA]; simp))
  have e := Cached.find?_of_mem_nodup h.2 h.1
  rw [show natRecA.name = nm2 "Nat" "rec" by decide +kernel] at e
  exact ⟨natRecA, e, by decide +kernel, by decide +kernel⟩

theorem close_frag (V : Type w) [SetTheory V] (o : List (String × X × X))
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (acc : Cached.checkDecls .verified pins pre = .ok envPre) (hpreOk : PreOk pre = true)
    {K kf : Nat} (hok : ProgCk K kf o = true) :
    ∃ M : Model V (envClose envPre kf o), CvalParams M ∧
      (∀ e ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (envClose envPre kf o) φ ρ (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) (M.cval (trName e.1) φ)) ∧
      (∀ (inp out : List UInt8), Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval (envClose envPre kf o) φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval (envClose envPre kf o) φ ρ (encL out) Y →
            Denotes M.cval (envClose envPre kf o) φ (push x ρ) (tr NanoTiny.mainX) Y) ∧
      (∀ (bs : List UInt8) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ Y,
        Denotes M.cval (envClose envPre kf o) φ ρ (encL bs) Y) ∧
      ∀ (b b' : List UInt8), b.length < 2 ^ 64 → ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (Y : V),
        Denotes M.cval (envClose envPre kf o) φ ρ (encL b) Y → Denotes M.cval (envClose envPre kf o) φ ρ (encL b') Y →
        b = b' := by
  simp only [PreOk, Bool.and_eq_true, and_assoc] at hpreOk
  obtain ⟨hpre, hcas, hdq, hbase, hdecB, hgen, hideq, hnz0, hns0, hbsep, hskel⟩ := hpreOk
  simp only [ProgCk, ProgCk0, Bool.and_eq_true, and_assoc] at hok
  obtain ⟨hdn, hnd, hall, hshape, hthok, hprog, hsf, hkb⟩ := hok
  have hfr : (recNames (groupsOf kf o)).all closeName = true := close_rec hdn
  have hhd : (groupsOf kf o).all (fun g => g.all (hdB (closeTab (Gen.progHeadsF kf o)))) = true :=
    List.all_eq_true.mpr fun g hg => List.all_eq_true.mpr fun en hen =>
      hd_rec hprog hfr (of_decide_eq_true hnd) g hg en hen
  have hstored : (allEqs kf o).all (fun t => basePreEqs.contains t || thmIn (groupsOf kf o) t) = true :=
    List.all_eq_true.mpr stored_rec
  have hheads : (Gen.progHeadsF kf o).all (fun p => (recNames (groupsOf kf o)).contains p.1) = true :=
    List.all_eq_true.mpr fun p hp => List.contains_iff_mem.mpr (heads_rec hprog p hp)
  have hmR : (recNames (groupsOf kf o)).contains (nm "m") = true := by
    obtain ⟨hd, hm⟩ := m_progHead hprog
    exact List.all_eq_true.mp hheads _ hm
  have hnd' := of_decide_eq_true hnd
  have hpre' := hpre
  simp only [preOkM, Bool.and_eq_true, List.all_eq_true] at hpre'
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpre'.1.1.1.2
  have hnat : natLitSupported envPre = true := NatLit.natLit_of_accepted V acc hb hpin'
  obtain ⟨M0, hP0⟩ := model_exists' V pins pre envPre acc
  have hst0 := stores_of_accepted V acc
  have hfresh : ∀ n ∈ recNames (groupsOf kf o), envPre.find? n = none := fun n hn =>
    find_none_of_skel acc (by
      cases hc : ((Cached.streamSkels pre.toList).map Cached.skelName).contains n with
      | false => rfl
      | true =>
        have h1 := List.all_eq_true.mp hskel n (List.contains_iff_mem.mp hc)
        have h2 := List.all_eq_true.mp hfr n hn
        rw [h2] at h1; cases h1)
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
  have G : GenStored envPre := by
    simp only [preGenB, Bool.and_eq_true] at hgen
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hgen
    exact ⟨thm_stored hst0 h1, thm_stored hst0 h2, thm_stored hst0 h3, thm_stored hst0 h4, thm_stored hst0 h5,
      thm_stored hst0 h6⟩
  have hB0 : BB Gen.fragEqs (groupsOf kf o) M0 :=
    ⟨⟨hP0, hnat, eqsOk_preM acc hnat M0 hP0 hpre, fC, fM, fun φ ρ => ⟨_, hEqS.den φ ρ [L1] (by decide)⟩, G⟩,
      fun g hg p hp hf => absurd (hfresh p.1 (by
        obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
        refine List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨e, he, ?_⟩⟩
        cases e with
        | d k T v hint => simp only [Option.some.injEq] at hep; rw [← hep]; rfl
        | t n s pf => simp at hep)) hf⟩
  -- the deq heads
  have hDec : HeadSem M0 (nm "Decidable") decHead := by
    have hind := IndHeads.indStored_blocks V acc hdecB (by decide +kernel)
    exact Real.NanoDen.headSem_ind M0 (hind _ List.mem_cons_self) (by decide +kernel)
  have hdeqS : ∀ p ∈ deqHeads, HeadSem M0 p.1 p.2 := by
    intro p hp
    simp only [deqHeads, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hDec
    · simp only [preIdeqB, Bool.and_eq_true] at hideq
      obtain ⟨⟨hI, hT⟩, hDE⟩ := hideq
      exact ideq_headSem hP0 hnat (def0_stored hst0 hI) (thm0_stored hst0 hT)
        (headSem_defn hst0 M0 (Gen.of_hasDefn hDE) (by decide +kernel)) hDec
        (fragPreSemM acc hnat M0 hpre (nm "Bool", boolHead) (by decide +kernel) (by decide)) hEqS
  -- the table before any record: the prelude's heads
  have htab0 : TabOk M0 (tabB (closeTab (Gen.progHeadsF kf o)) (groupsOf kf o)) := by
    intro n hd hn
    simp only [tabB, tabOff] at hn
    by_cases hc : (recNames (groupsOf kf o)).contains n = true
    · rw [ite_eq_left hc] at hn; cases hn
    · rw [ite_eq_right hc] at hn
      have hm : n ≠ nm "m" := fun e => hc (e ▸ hmR)
      simp only [closeTab, closeTabL, List.append_assoc] at hn
      cases hl : Gen.fragPre.lookup n with
      | some h' =>
        rw [Gen.lookup_append_some _ hl] at hn; cases hn
        exact Gen.lookup_sem (P := fun n h => n ≠ nm "m" → HeadSem M0 n h)
          (fun p hp hm' => fragPreSemM acc hnat M0 hpre p hp hm') hl hm
      | none =>
        rw [Gen.lookup_append_none _ hl] at hn
        cases hl2 : deqHeads.lookup n with
        | some h' =>
          rw [Gen.lookup_append_some _ hl2] at hn; cases hn
          exact Gen.lookup_sem (P := fun n h => HeadSem M0 n h) hdeqS hl2
        | none =>
          rw [Gen.lookup_append_none _ hl2] at hn
          obtain ⟨p, hp, e⟩ := lookup_name hn
          have := List.all_eq_true.mp hheads p hp
          rw [e] at this
          exact absurd this hc
  have hku := keyUniq_of hnd'
  have hLP0 : LoopPre envPre := ⟨natRec_of_accepted V acc hb hpin', thm_stored hst0 hnz0, thm_stored hst0 hns0⟩
  have hdeq0 : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ pre := fun t ht =>
    Gen.of_hasThm (List.all_eq_true.mp hdq t ht)
  obtain ⟨M', hst', ⟨hB', -⟩, htab', -, -, hδ⟩ := rec_fold (closeTab (Gen.progHeadsF kf o))
    (fun {env} M => BB Gen.fragEqs (groupsOf kf o) M ∧ LoopPre env) (groupsOf kf o) pre
    (fun g gs hsuf ds env M hst hsub hB htab hfr => by
      obtain ⟨hB, hLP⟩ := hB
      obtain ⟨S, hS, e⟩ := suffix_map RK.toG hsuf
      match S, hS, e with
      | x :: xs, hS, e =>
        simp only [List.map_cons, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hx := allSuf_at hall hS
        have hdeq : ∀ t ∈ deqThms, ∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds :=
          fun t ht => let ⟨v, hv⟩ := hdeq0 t ht; ⟨v, hsub _ hv⟩
        have hout : StepOut (tabB (closeTab (Gen.progHeadsF kf o)) (x.toG :: xs.map RK.toG)) Gen.fragEqs M x.toG := by
          match x, hx, htab, hfr with
          | .lp nS rest res z s iz isu sAux hint, hx, htab, hfr =>
            rw [tabB_cons] at htab ⊢
            exact lp_out _ _ nS rest res z s iz isu sAux hint hB hLP hst hdeq htab hfr hx
          | .aux t k hint, hx, htab, hfr => exact kind_step _ hx hst hdeq hB htab hfr
          | .cs envTs A B S rhs a0 b0 k n hint, hx, htab, hfr => exact kind_step _ hx hst hdeq hB htab hfr
          | .pd ps res b n en hint, hx, htab, hfr => exact kind_step _ hx hst hdeq hB htab hfr
          | .it s, hx, htab, hfr => exact kind_step _ hx hst hdeq hB htab hfr
        obtain ⟨M2, h1, h2, h3, h4, h5⟩ := bb_step hku (hsuf.mem List.mem_cons_self) hB hfr hout
        exact ⟨M2, ⟨h1, hLP.extG hfr⟩, h2, h3, h4, h5⟩)
    (fun g hg e he => by
      have h := List.all_eq_true.mp (List.all_eq_true.mp hhd g hg) e he
      simp only [hdB, Bool.and_eq_true] at h
      refine ⟨h.1, ?_⟩
      cases e with
      | d k T v hint =>
        intro hd ht
        have h1 := h.2
        simp only [ht, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      | t n s pf => simpa using h.2)
    (groupsOf kf o) (List.suffix_refl _) M0 hst0 (fun _ h => h) ⟨hB0, hLP0⟩ htab0 hfresh hnd'
  have eT : tabB (closeTab (Gen.progHeadsF kf o)) [] = closeTab (Gen.progHeadsF kf o) := by
    funext n; simp [tabB, tabOff, recNames]
  rw [eT] at htab'
  have hthms : ThmsOk (recDs pre (groupsOf kf o)) (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs (Gen.fragThms kf o) := by
    intro t ht
    refine ⟨?_, K, List.all_eq_true.mp hthok t ht⟩
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨v, hv⟩ := Gen.of_hasThm (hpre'.1.1.1.1.2 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      exact ⟨v, recDs_mem_ds hv⟩
    · rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hstored t ht) with h | h
      · obtain ⟨v, hv⟩ := Gen.of_hasThm (List.all_eq_true.mp hbase t (List.contains_iff_mem.mp h))
        exact ⟨v, recDs_mem_ds hv⟩
      · obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp h
        obtain ⟨e, he, hee⟩ := List.any_eq_true.mp hge
        cases e with
        | t n s pf =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hee
          have := recDs_mem (ds := pre) hg he
          simp only [Ent.decl, hee.1, hee.2] at this
          exact ⟨pf, this⟩
        | d k T v hint => simp at hee
  have htabG : ∀ n hd, GenTabs.tabG n = some hd → closeTab (Gen.progHeadsF kf o) n = some hd := by
    intro n hd h
    have := Gen.htabG_frag [] n hd h
    simp only [Gen.fragTab, Gen.fragTabL, List.append_nil] at this
    simp only [closeTab, closeTabL, List.append_assoc]
    exact Gen.lookup_append_some _ this
  -- every byte list's encoding denotes (typed at the final table)
  have henc : ∀ (bs : List UInt8) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ Y,
      Denotes M'.cval (envClose envPre kf o) φ ρ (encL bs) Y := fun bs φ ρ => by
    have hty := TabMono.hasTy_mono2 (tab := NanoLDen.tab) (tab' := closeTab (Gen.progHeadsF kf o))
      (eqs := NanoLDen.eqs) (eqs' := Gen.fragEqs)
      (fun n hd h => htabG n hd (by simp [GenTabs.tabG, h]))
      (fun p hp => List.mem_append_left _ hp) (NanoLDen.hty_encL bs)
    obtain ⟨Y, -, dY, -, -⟩ := sound hB'.1.hP hB'.1.hnat htab' hB'.1.heqs (Γ := []) (φ := φ) (ρ := ρ)
      (fun _ _ h => by simp at h) hty
    exact ⟨Y, dY⟩
  -- distinct byte lists' encodings denote distinct sets (`Close.Sep`, from the stored `bool_sep`)
  have hsep : ∀ (b b' : List UInt8), b.length < 2 ^ 64 → ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (Y : V),
      Denotes M'.cval (envClose envPre kf o) φ ρ (encL b) Y →
      Denotes M'.cval (envClose envPre kf o) φ ρ (encL b') Y → b = b' := by
    intro b b' hb φ ρ Y d d'
    have hpre_lk : ∀ {n : Name} {h : Head}, (Gen.fragPre ++ deqHeads).lookup n = some h →
        ∀ ph, closeTab ph n = some h := fun hl ph => by
      simp only [closeTab, closeTabL]; exact Gen.lookup_append_some _ hl
    have hite : (GenNorm.iteThms .nt).all (fun t => t.ok (closeTab []) Gen.fragEqs 30) = true := by decide +kernel
    have hcs : (GenNorm.iteThms .nt).all (fun t => (Gen.InferN.consts t.S ++ Gen.InferN.consts t.lhs ++
        Gen.InferN.consts t.rhs).all (fun n => ((Gen.fragPre ++ deqHeads).lookup n).isSome)) = true := by
      decide +kernel
    have hthms' : ThmsOk (recDs pre (groupsOf kf o)) (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs
        (Gen.fragThms kf o ++ GenNorm.iteThms .nt) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hthms t ht
      · refine ⟨?_, 30, Gen.InferN.thmOk_tab_local (List.all_eq_true.mp hite t ht) fun n hn => ?_⟩
        · obtain ⟨v, hv⟩ := Gen.of_hasThm (List.all_eq_true.mp hbase t (by simp [basePreEqs, ht]))
          exact ⟨v, recDs_mem_ds hv⟩
        · obtain ⟨h, hh⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp (List.all_eq_true.mp hcs t ht) n hn)
          rw [hpre_lk hh, hpre_lk hh]
    obtain ⟨c, fc0, tc⟩ := thm_stored hst0 hbsep
    have fc : (envClose envPre kf o).find? (nm "bool_sep") = some c := by
      rw [envClose, find_extL_ne _ _ (fun hm => by
        have := List.all_eq_true.mp hfr _ hm
        rw [show closeName (nm "bool_sep") = false by decide +kernel] at this; cases this)]
      exact fc0
    exact encL_sep hB'.1.hP hB'.1.hnat hst' htab' hB'.1.heqs hthms' htabG
      (fun t ht => List.mem_append_left _ (List.mem_append_left _ ht)) (fun p hp => List.mem_append_left _ hp)
      (hpre_lk (by decide +kernel) _) (fun t ht => List.mem_append_right _ ht) fc tc φ ρ hb d d'
  refine ⟨M', hB'.1.hP, fun e he φ ρ => ?_, GenMain.general_frag_M o hst' hB'.1.hP hB'.1.hnat htab' hB'.1.heqs
    hthms hsf (Gen.progOk_of hprog) htabG (fun p hp => hp) (fun t ht => List.mem_append_left _ ht)
    (Gen.kbHeads_of hkb) (Gen.main_of hprog), henc, hsep⟩
  obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp (orig_rec hprog hshape e he)
  obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hge
  cases x with
  | d k T v hint =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hxe
    have := hδ g hg (k, v) (List.mem_filterMap.mpr ⟨_, hx, rfl⟩) φ ρ
    rw [hxe.1.1, hxe.2] at this
    exact this
  | t n s pf => simp at hxe

/-- **the general theorem with the program in `nanoProg`**: as `close_frag`, for the renamed program
`renameProg o`, and the run of `o`'s `m` is the run of the renamed `m` (`ev_ren`) -/
theorem close_prog (V : Type w) [SetTheory V] (o : List (String × X × X))
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (acc : Cached.checkDecls .verified pins pre = .ok envPre) (hpreOk : PreOk pre = true)
    {K kf : Nat} (hok : ProgCkN K kf o = true) :
    ∃ M : Model V (envClose envPre kf (renameProg o)), CvalParams M ∧
      (∀ e ∈ renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (envClose envPre kf (renameProg o)) φ ρ (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val)
          (M.cval (trName e.1) φ)) ∧
      (∀ (inp out : List UInt8), Ev (progOf o) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval (envClose envPre kf (renameProg o)) φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval (envClose envPre kf (renameProg o)) φ ρ (encL out) Y →
            Denotes M.cval (envClose envPre kf (renameProg o)) φ (push x ρ) (tr NanoTiny.mainX) Y) ∧
      (∀ (bs : List UInt8) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ Y,
        Denotes M.cval (envClose envPre kf (renameProg o)) φ ρ (encL bs) Y) ∧
      ∀ (b b' : List UInt8), b.length < 2 ^ 64 → ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (Y : V),
        Denotes M.cval (envClose envPre kf (renameProg o)) φ ρ (encL b) Y →
        Denotes M.cval (envClose envPre kf (renameProg o)) φ ρ (encL b') Y → b = b' := by
  simp only [ProgCkN, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hb, hok⟩ := hok
  have hok' : ProgCk K kf (renameProg o) = true := by
    simp only [ProgCk, Bool.and_eq_true]; exact ⟨renamed_names o, hok⟩
  obtain ⟨M, hP, hδ, hden, henc, hsep⟩ := close_frag V (renameProg o) acc hpreOk hok'
  refine ⟨M, hP, hδ, fun inp out hev => hden inp out ?_, henc, hsep⟩
  have := ev_ren o (fun n hn h => absurd h (by simpa using hb n hn)) hev
  rwa [show NanoTiny.mainX = .app (.c "m" []) (.bv 0) from rfl, renX_mainX] at this

/-- **the one prelude fact**: con-leche (`.verified`, `closePins`) accepts the prelude declaration list `pre` as
`envPre`, and `pre` contains what the theorem needs (`PreOk`). Any such list will do. The concrete one is
`closePre` of Testing/denotes_real/tinyg.ndjson (Close/Prelude.lean), and check_prelude.sh checks this fact on it once. -/
structure PreludeOk (pre : Array Declaration) (envPre : Env) : Prop where
  acc : Cached.checkDecls .verified closePins pre = .ok envPre
  ok : PreOk pre = true

end Bridge.Close
