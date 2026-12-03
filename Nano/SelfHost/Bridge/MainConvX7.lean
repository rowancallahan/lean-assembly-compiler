/- Nano/SelfHost/Bridge/MainConvX7: the cap half — the program: every def meets the cap contract too, and when `Sem`
stops with `cap`, main's kinded E semantics reports `cap` given enough room (`main_cap`, uniform: `main_capR`). -/
import Nano.SelfHost.Bridge.MainConvX6
import Nano.SelfHost.Bridge.MainSelfGuard

namespace NanoMain
open Templates

set_option maxHeartbeats 1000000 in
/-- **every def meets its contract** (by induction over the program, O's walk accumulating parameter / result kinds) -/
theorem prog_three (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyProg ds sigs) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : P.κ < 2 ^ 40)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true) :
    ∀ n, n ≤ ds.length → ∃ ps rs, ps.length = n ∧ rs.length = n ∧
      OwnSpec.progOk ps rs (Ks.drop n) (ds.drop n) = true ∧
      ∀ i (hi : i < n), ∃ R, rs[i]? = some R ∧ (∀ x ∈ R, x ≤ 1) ∧ R.length = (dA ds i).nres ∧
        ps[i]? = some ((Ks.getD i []).take (dA ds i).npw) ∧
        ∃ f, (means inp P.κ [] ds)[i]? = some f ∧
          DefR P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) R f (semAt P ds i) ∧
          DefEx P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) f (semAt P ds i) ∧
          DefExC P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) f (semAtF P ds i) := by
  obtain ⟨hsl, hts, -⟩ := hTy
  have hC := means_ok inp P.κ ds [] [] sigs ⟨rfl, by simp⟩ hsl (by simpa using hts)
  simp only [List.nil_append] at hC
  intro n
  induction n with
  | zero => intro _; exact ⟨[], [], rfl, rfl, by simpa using hO, fun i hi => absurd hi (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨ps, rs, hl1, hl2, hpo, hall⟩ := ih (by omega)
    have hdn : ds.drop n = ds[n] :: ds.drop (n + 1) := List.drop_eq_getElem_cons (by omega)
    rw [hdn] at hpo
    obtain ⟨K, Ks', hK⟩ : ∃ K Ks', Ks.drop n = K :: Ks' := by
      cases h : Ks.drop n with
      | nil => rw [h] at hpo; simp [OwnSpec.progOk] at hpo
      | cons K Ks' => exact ⟨K, Ks', rfl⟩
    rw [hK] at hpo
    simp only [OwnSpec.progOk] at hpo
    split at hpo
    · rename_i R hd
      have hKn : Ks.getD n [] = K := by
        have := congrArg (·[0]?) hK; simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        simp [List.getD_eq_getElem?_getD, this]
      have hKmem : K ∈ Ks := by
        have := congrArg (·[0]?) hK; simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at this
        exact List.mem_of_getElem? this
      obtain ⟨hKl, hpn, hRl, hR1⟩ := defOk_res hd
      have hda := dA_get ds n (by omega)
      have hsn : n < sigs.length := by omega
      obtain ⟨t1, t2, t3, t4⟩ := hts n ds[n] sigs[n] (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      -- G5: the def's context with self entry `f` (Sem) / `X` (E)
      have hpl : ps.length = rs.length := by rw [hl1, hl2]
      have hmn : ((means inp P.κ [] ds).take n).length = n := by
        rw [List.length_take, means_len]; simp; omega
      have hDt : sigs.take (n + 1) = sigs.take n ++ [sigs[n]] := List.take_succ_eq_append_getElem hsn
      have hT1 : TyDef (sigs.take n ++ [sigs[n]]) ds[n] sigs[n] := hDt ▸ ⟨t1, t2, t3, t4⟩
      let oc : OwnSpec.Cx := ({ ps, rs, K, npw := ds[n].npw } : OwnSpec.Cx).view R
      let low := fun i => if _h : i < n then semAt P ds i else dflt
      let cxf := fun (f : List W → Except Stop (List W)) => (⟨inp, P.κ, (means inp P.κ [] ds).take n ++ [f]⟩ : Ctx)
      have hRs : RsOK oc (sigs.take (n + 1)) := ⟨rfl, fun i R' sg' hr hs => by
        simp only [oc, OwnSpec.Cx.view] at hr
        rcases Nat.lt_or_ge i n with hi | hi
        · rw [List.getElem?_append_left (by omega)] at hr
          obtain ⟨R0, h0, -, hl0, -⟩ := hall i hi
          rw [hr] at h0; cases h0
          rw [List.getElem?_take_of_lt (by omega)] at hs
          obtain ⟨-, -, t3', -⟩ := hts i (dA ds i) sg' (by rw [dA_get ds i (by omega)]; exact List.getElem?_eq_getElem _) hs
          omega
        · have hin : i = n := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
          subst hin
          rw [List.getElem?_append_right (by omega)] at hr; simp [hl2] at hr; subst hr
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
          omega⟩
      have hW : RsW oc := ⟨rfl, fun R' hR' x hx => by
        simp only [oc, OwnSpec.Cx.view, List.mem_append, List.mem_singleton] at hR'
        rcases hR' with hR' | rfl
        · obtain ⟨i, hi⟩ := List.getElem?_of_mem hR'
          have hi' : i < n := by rw [← hl2]; exact (List.getElem?_eq_some_iff.1 hi).1
          obtain ⟨R0, h0, h01, -⟩ := hall i hi'
          rw [hi] at h0; cases h0; exact h01 x hx
        · exact hR1 x hx⟩
      have hK2' : ∀ s, oc.K.getD s 0 ≤ 2 := fun s => by
        show K.getD s 0 ≤ 2
        rw [List.getD_eq_getElem?_getD]
        cases h : K[s]? with
        | none => simp
        | some k => exact hK2 K hKmem k (List.mem_of_getElem? h)
      -- the callee entries of `oc`: below n from `hall`, n itself = the self entry
      have callee : ∀ (f : List W → Except Stop (List W)) (i : Nat) P' R', oc.ps[i]? = some P' →
          oc.rs[i]? = some R' → ∃ f', (cxf f).defs[i]? = some f' ∧ ((i < n ∧ R' = R' ∧
            P' = (Ks.getD i []).take (dA ds i).npw ∧ (means inp P.κ [] ds)[i]? = some f' ∧
            ∃ R0, rs[i]? = some R0 ∧ R' = R0) ∨ (i = n ∧ P' = K.take ds[n].npw ∧ R' = R ∧ f' = f)) := by
        intro f i P' R' hp hr
        simp only [oc, OwnSpec.Cx.view] at hp hr
        rcases Nat.lt_or_ge i n with hi | hi
        · rw [List.getElem?_append_left (by omega)] at hp hr
          obtain ⟨R0, h0, -, -, hp0, f', hf', -, -⟩ := hall i hi
          rw [hp] at hp0; cases hp0
          refine ⟨f', by simp only [cxf]; rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]; exact hf',
            .inl ⟨hi, rfl, rfl, hf', R0, h0, by rw [hr] at h0; cases h0; rfl⟩⟩
        · have hin : i = n := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
          subst hin
          rw [List.getElem?_append_right (by omega)] at hp hr; simp [hl1] at hp; simp [hl2] at hr
          exact ⟨f, by simp only [cxf]; rw [List.getElem?_append_right (by omega)]; simp [hmn],
            .inr ⟨rfl, hp.symm, hr.symm, rfl⟩⟩
      have hCR : ∀ (f : List W → Except Stop (List W)) (g : SemD),
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g →
          CallR (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) := fun f g hfg i P' R' hp hr => by
        obtain ⟨f', hf', hc⟩ := callee f i P' R' hp hr
        refine ⟨f', hf', fun sg' hs => ?_⟩
        rcases hc with ⟨hi, -, rfl, hmf, R0, h0, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨R1, h1, -, -, -, f1, hf1, hdr, -, -⟩ := hall i hi
          rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
          rw [List.getElem?_take_of_lt (by omega)] at hs
          have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
          rw [this] at hdr
          have hfs : (scW P ds n low g).fs i = semAt P ds i := by simp [scW, low, hi]
          rw [hfs]; exact hdr
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
          have hfs : (scW P ds i low g).fs i = g := by simp [scW]
          rw [hfs]; exact hfg
      have hX : ∀ f g, CtxR (cxf f) (scW P ds n low g) :=
        fun f g => ⟨rfl, by simp [scW, cxf, hc29], by simp [scW, cxf, hinp], hil⟩
      have hp' : ∀ g, (scW P ds n low g).p = ds[n].npw := fun g => by simp only [scW, hda]
      have hCE : ∀ (f : List W → Except Stop (List W)) (g : SemD),
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f g →
          CallEx (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) := fun f g hfg i P' R' hp hr => by
        obtain ⟨f', hf', hc⟩ := callee f i P' R' hp hr
        refine ⟨f', hf', fun sg' hs => ?_⟩
        rcases hc with ⟨hi, -, rfl, hmf, R0, h0, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨R1, h1, -, -, -, f1, hf1, -, hde, -⟩ := hall i hi
          rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
          rw [List.getElem?_take_of_lt (by omega)] at hs
          have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
          rw [this] at hde
          have hfs : (scW P ds n low g).fs i = semAt P ds i := by simp [scW, low, hi]
          rw [hfs]; exact hde
        · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
          have hfs : (scW P ds i low g).fs i = g := by simp [scW]
          rw [hfs]; exact hfg
      have hFM : ∀ (g : SemD), (∀ a, Mo (g a)) → ∀ i args, Mo ((scW P ds n low g).fs i args) := fun g hg i a => by
        simp only [scW, low]
        split
        · exact semAt_mo P ds i a
        · split
          · exact hg a
          · exact dflt_mo a
      -- DefR and DefEx, at every self-call depth
      have stepRE : ∀ (f : List W → Except Stop (List W)) (g : SemD), Resp f sigs[n] → (∀ a, Mo (g a)) →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g → DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f g →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMean inp P.κ ((means inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (scW P ds n low g) (dA ds n).body)) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMean inp P.κ ((means inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (scW P ds n low g) (dA ds n).body)) := by
        intro f g hf hgm hfr hfe
        have hC' := hDt ▸ ctx_snoc (ctxOK_take hC n) hf
        have hDR := def_ok (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) hRs hW (hX f g) (hCR f g hfr)
          hC' hK2' ds[n] sigs[n] R ps rs hpl ⟨t1, t2, t3, t4⟩ hd rfl (hp' g)
        have hDE := def_ex (cxf f) (scW P ds n low g) oc (sigs.take (n + 1)) hRs hW (hX f g) (hCR f g hfr)
          (hCE f g hfe) (hFM g hgm) (by simpa [scW] using hκ) hC' hK2' ds[n] sigs[n] R ⟨t1, t2, t3, t4⟩ ps rs hpl hd rfl
          (hp' g)
        rw [← hda] at hDR hDE ⊢; exact ⟨hDR, hDE⟩
      have hJ : ∀ j, DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanR inp P.κ ((means inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanR inp P.κ ((means inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) := by
        intro j
        induction j with
        | zero =>
          rw [defMeanR, semAtD_zero]
          exact stepRE _ dflt (resp_cap _) dflt_mo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dflt] at h)
            (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        | succ j ih =>
          rw [defMeanR, semAtD_succ]
          exact stepRE _ _ (defMeanR_ok (ctxOK_take hC n) hT1 j) (semAtD_mo P ds n j) ih.1 ih.2
      -- DefExC, for a self entry pair meeting all four contracts
      have stepC : ∀ (f : List W → Except Stop (List W)) (X : SemDX), Resp f sigs[n] → (∀ a, Mo (oD X a)) →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f (oD X) →
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f (oD X) →
          DefExC P.hb P.κ sigs[n].1 (K.take ds[n].npw) f X →
          DefExC P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMean inp P.κ ((means inp P.κ [] ds).take n ++ [f]) ds[n]) (bodyX P ds n X) := by
        intro f X hf hxm hfr hfe hfc
        have hfX : ∀ m, (scW P ds n low (oD X)).fs m = oD (fsS P ds n X m) := by
          intro m; simp only [scW, low, fsS]
          by_cases hm : m < n
          · simp only [hm, if_true, dif_pos hm]; exact (oD_semAt P ds m).symm
          · simp only [hm, if_false, dif_neg hm]; split <;> rfl
        have hCC : CallExC (cxf f) (scW P ds n low (oD X)) (fsS P ds n X) oc (sigs.take (n + 1)) :=
          fun i P' R' hp hr => by
            obtain ⟨f', hf', hc⟩ := callee f i P' R' hp hr
            refine ⟨f', hf', fun sg' hs => ?_⟩
            rcases hc with ⟨hi, -, rfl, hmf, R0, h0, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
            · obtain ⟨R1, h1, -, -, -, f1, hf1, -, -, hdc⟩ := hall i hi
              rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
              rw [List.getElem?_take_of_lt (by omega)] at hs
              have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
              rw [this] at hdc
              simp only [fsS, dif_pos hi]; exact hdc
            · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
              simp only [fsS, dif_neg (Nat.lt_irrefl i), if_true]; exact hfc
        have hDC := def_exc (cxf f) (scW P ds n low (oD X)) (fsS P ds n X) hfX oc (sigs.take (n + 1)) hRs hW
          (hX f (oD X)) (hCR f (oD X) hfr) (hCE f (oD X) hfe) hCC (hFM (oD X) hxm) (by simpa [scW] using hκ)
          (hDt ▸ ctx_snoc (ctxOK_take hC n) hf) hK2' ds[n] sigs[n] R ⟨t1, t2, t3, t4⟩ ps rs hpl hd rfl (hp' (oD X))
        have e : svF (scW P ds n low (oD X)) (fsS P ds n X) ds[n].body = svF (scAt P ds n) (fsS P ds n X) ds[n].body :=
          svF_fs (scAt P ds n) _ _ _
        rw [e] at hDC; unfold bodyX; rw [hda]; exact hDC
      have hSOn : SelfOK n ds[n] = true := hSO n ds[n] (List.getElem?_eq_getElem _)
      have hms : ((means inp P.κ [] ds).take n).length = n := hmn
      have capMo : ∀ a, Mo (oD capF a) := fun _ _ _ _ _ h => by simp [oD, capF, toO] at h
      have capC : DefExC P.hb P.κ sigs[n].1 (K.take ds[n].npw) (fun _ => .error .cap) capF :=
        fun _ _ _ _ _ _ _ _ _ _ => ⟨0, fun _ _ _ => rfl⟩
      -- the bounded cap contract, by induction on the depth (guarded self entries)
      have hB : ∀ j σ args ws H, AHeap P.hb P.κ H σ → H.top % 8 = 0 → P.hb ≤ H.top →
          kOf args = sigs[n].1 → ArgsR σ (K.take ds[n].npw) args ws → depthUD (dA ds n) ws ≤ j →
          defMeanR inp P.κ ((means inp P.κ [] ds).take n) ds[n] j args = .error .cap →
          ExC (semAtDF P ds n j ws) H := by
        intro j
        induction j with
        | zero =>
          intro σ args ws H a1 a2 a3 a4 a5 hdj hx
          rw [semAtDF_zero_body]
          cases hb : ds[n].body with
          | loop z s =>
            exfalso
            have hdu : depthUD (dA ds n) ws = depthU ws := by simp only [depthUD, hda, hb]
            have hwl : ws.length = ds[n].npw := by rw [a5.2.1]; simp; omega
            have hnp : 1 ≤ ds[n].npw := by
              obtain ⟨ks, hks⟩ := loop_fuel_first ⟨t1, t2, t3, t4⟩ hb; rw [t1, hks]; simp
            cases ws with
            | nil => simp at hwl; omega
            | cons u r => rw [hdu] at hdj; simp [depthU] at hdj
          | _ =>
            all_goals
              have hcl : callsLt n ds[n].body = true := by
                unfold SelfOK at hSOn; rw [hb] at hSOn ⊢; exact hSOn
              rw [defMeanR_noself_any inp P.κ _ ds[n] (by rw [hms]; exact hcl) 0 (fun _ => .error .cap)] at hx
              rw [bodyX_noself P ds n (by rw [hda]; exact hcl) dfltF capF]
              exact stepC _ capF (resp_cap _) capMo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [oD, capF, toO] at h)
                (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) capC σ args ws H a1 a2 a3 a4 a5 hx
        | succ j ih =>
          intro σ args ws H a1 a2 a3 a4 a5 hdj hx
          rw [semAtDF_succ_body]
          cases hb : ds[n].body with
          | loop z s =>
            have hSO' := hSOn
            unfold SelfOK at hSO'; rw [hb] at hSO'
            simp only [Bool.and_eq_true] at hSO'
            have hdm := depth_match (σ := σ) (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            have hdu : depthUD (dA ds n) ws = depthU ws := by simp only [depthUD, hda, hb]
            have hdo : depthD ds[n] args = depthOf args := by simp only [depthD, hb]
            rw [bodyX_guard P ds n (by rw [hda, hb]) hSO'.1 hSO'.2 j ws (by omega)]
            rw [defMeanR_guard inp P.κ _ ds[n] hb (by rw [hms]; exact hSO'.1) (by rw [hms]; exact hSO'.2) j args
              (by have h' := hdm; rw [hdo, ← hda] at h'; omega)] at hx
            refine stepC _ _ ?_ ?_ ?_ ?_ ?_ σ args ws H a1 a2 a3 a4 a5 hx
            · intro xs hk
              simp only [gS]; split
              · exact defMeanR_ok (ctxOK_take hC n) hT1 j xs hk
              · exact resp_cap _ xs hk
            · intro a
              by_cases hle : depthUD (dA ds n) a ≤ j
              · rw [oD_gE_in hle, oD_semAtD]; exact semAtD_mo P ds n j a
              · rw [oD_gE_out hle]; exact fun _ _ _ _ h => by cases h
            · intro σ' a' w' sp' H0 rs' H1 b1 b2 b3 b4 b5 hs
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [oD_gE_in hle, oD_semAtD] at hs
                obtain ⟨σ'', res, h1, rest⟩ := (hJ j).1 σ' a' w' sp' H0 rs' H1 b1 b2 b3 b4 b5 hs
                exact ⟨σ'', res, by rw [gS_in (by rw [hdm']; exact hle)]; exact h1, rest⟩
              · rw [oD_gE_out hle] at hs; cases hs
            · intro σ' a' w' H0 res b1 b2 b3 b4 b5 hf
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [gS_in (by rw [hdm']; exact hle)] at hf
                rw [oD_gE_in hle, oD_semAtD]
                exact (hJ j).2 σ' a' w' H0 res b1 b2 b3 b4 b5 hf
              · rw [gS_out (by rw [hdm']; exact hle)] at hf; cases hf
            · intro σ' a' w' H0 b1 b2 b3 b4 b5 hf
              have hdm' : depthD ds[n] a' = depthUD (dA ds n) w' := by
                rw [hda]; exact depth_match (σ := σ') (P := K.take ds[n].npw) ⟨t1, t2, t3, t4⟩ b4 b5
              by_cases hle : depthUD (dA ds n) w' ≤ j
              · rw [gS_in (by rw [hdm']; exact hle)] at hf
                rw [show gE (dA ds n) j (semAtDF P ds n j) w' = semAtDF P ds n j w' from gE_in hle]
                exact ih σ' a' w' H0 b1 b2 b3 b4 b5 hle hf
              · rw [show gE (dA ds n) j (semAtDF P ds n j) w' = capF w' from gE_out hle]
                exact ⟨0, fun sp _ _ => rfl⟩
          | _ =>
            all_goals
              have hcl : callsLt n ds[n].body = true := by
                unfold SelfOK at hSOn; rw [hb] at hSOn ⊢; exact hSOn
              rw [defMeanR_noself_any inp P.κ _ ds[n] (by rw [hms]; exact hcl) (j + 1) (fun _ => .error .cap)] at hx
              rw [bodyX_noself P ds n (by rw [hda]; exact hcl) _ capF]
              exact stepC _ capF (resp_cap _) capMo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [oD, capF, toO] at h)
                (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) capC σ args ws H a1 a2 a3 a4 a5 hx
      clear stepRE stepC capC capMo hCE hFM callee hCR hRs hW hK2' hX hp'
      clear_value oc low cxf
      refine ⟨ps ++ [K.take ds[n].npw], rs ++ [R], by simp [hl1], by simp [hl2], ?_, fun i hi => ?_⟩
      · have e1 : Ks.drop (n + 1) = Ks' := by
          have := congrArg List.tail hK; simpa [List.tail_drop] using this
        rw [e1]; exact hpo
      · rcases Nat.lt_or_ge i n with h | h
        · obtain ⟨R0, h0, a, b, c, rest⟩ := hall i h
          exact ⟨R0, by rw [List.getElem?_append_left (by omega)]; exact h0, a, b,
            by rw [List.getElem?_append_left (by omega)]; exact c, rest⟩
        · have hin : i = n := by omega
          subst hin
          refine ⟨R, by simp [hl2], hR1, by rw [hda]; exact hRl, by simp [hl1, hda]; rw [← hKn]; simp [List.getD_eq_getElem?_getD]; try rfl, ?_⟩
          have hmg := means_get inp P.κ ds [] i (by omega)
          simp only [List.length_nil, Nat.zero_add] at hmg
          refine ⟨_, hmg, ?_⟩
          rw [show sigs.getD i ([], []) = sigs[i] by simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hsn], hKn, hda]
          refine ⟨fun σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs => ?_, fun σ args ws H res a1 a2 a3 a4 a5 hf => ?_,
            fun σ args ws H a1 a2 a3 a4 a5 hf => ?_⟩
          · rw [semAt_eq, hda] at hs
            have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanX, hdep]
            exact (hJ _).1 σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs
          · have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanX, hdep] at hf
            obtain ⟨N, hN⟩ := (hJ _).2 σ args ws H res a1 a2 a3 a4 a5 hf
            exact ⟨N, fun sp h1 h2 => by rw [semAt_eq, hda]; exact hN sp h1 h2⟩
          · have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanX, hdep] at hf
            obtain ⟨N, hN⟩ := hB _ σ args ws H a1 a2 a3 a4 a5 (by rw [hda]; exact Nat.le_refl _) hf
            exact ⟨N, fun sp h1 h2 => by rw [semAtF_eq, hda]; exact hN sp h1 h2⟩
    · simp at hpo

/-- **main, cap**: if `Sem` stops with `cap`, main's kinded E semantics reports `cap` given enough room -/
theorem main_cap (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyProg ds sigs) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : P.κ < 2 ^ 40)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true)
    (H : Hp) (h8 : H.top % 8 = 0) (hhb : P.hb ≤ H.top) (hS : Sem P.κ ds inp = .error .cap) :
    ExC (semAtF P ds (ds.length - 1) []) H := by
  obtain ⟨hsl, hts, hlast⟩ := id hTy
  have hne : sigs ≠ [] := by intro e; simp [e] at hlast
  have hpos : 0 < ds.length := by have := List.length_pos_iff.2 hne; omega
  have hk : ds.length - 1 < ds.length := by omega
  have hsk : sigs[ds.length - 1]? = some ([], [.b]) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [← hsl]; exact hlast
  obtain ⟨ps, rs, -, -, -, hall⟩ := prog_three P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ hSO ds.length (Nat.le_refl _)
  obtain ⟨R, -, -, -, -, f, hf, -, -, hDC⟩ := hall (ds.length - 1) hk
  have hsg : sigs.getD (ds.length - 1) ([], []) = ([], [.b]) := by simp [List.getD_eq_getElem?_getD, hsk]
  rw [hsg] at hDC
  obtain ⟨t1, -, -, -⟩ := hts (ds.length - 1) _ _ (List.getElem?_eq_getElem hk) hsk
  have hnpw : (dA ds (ds.length - 1)).npw = 0 := by rw [dA_get ds _ hk]; simpa using t1
  rw [hnpw, List.take_zero] at hDC
  have hA0 : AHeap P.hb P.κ H (fun _ => none) := ⟨fun a l h => (by cases h), fun a b _ h _ => (by simp at h)⟩
  have hAr : ArgsR (fun _ => none) [] [] [] :=
    ⟨rfl, rfl, fun j x u h => by simp at h, fun j x h => by simp at h, fun j j' l l' u u' _ h => by simp at h⟩
  have hml := means_len inp P.κ ds []
  simp only [List.length_nil, Nat.zero_add] at hml
  have hf' : (means inp P.κ [] ds)[ds.length - 1]? = some f := by simpa using hf
  unfold Sem at hS
  rw [List.getLast?_eq_getElem?, hml, hf'] at hS
  have hfc : f [] = .error .cap := by
    simp only at hS; split at hS
    · cases hS
    · cases hS
    · rename_i e he; cases hS; exact he
  exact hDC _ [] [] H hA0 h8 hhb rfl hAr hfc

mutual
theorem svF_T (K : SC) (fsX : Nat → SemDX) (T' : Nat → Nat) : ∀ e : ParSpec.Nd, svF { K with T := T' } fsX e = svF K fsX e
  | .const _ => by simp only [svF]
  | .loc _ _ => by simp only [svF]
  | .bin op a b => by simp only [svF]; rw [svF_T K fsX T' a, svF_T K fsX T' b]
  | .ite c a b t e => by simp only [svF]; rw [svF_T K fsX T' a, svF_T K fsX T' b, svF_T K fsX T' t, svF_T K fsX T' e]
  | .letE s w v b => by simp only [svF]; rw [svF_T K fsX T' v, svF_T K fsX T' b]
  | .pair cs => by simp only [svF]; rw [svLF_T K fsX T' cs]
  | .call id as => by simp only [svF]; rw [svLF_T K fsX T' as]
  | .prim pn as => by simp only [svF]; rw [svLF_T K fsX T' as]; rfl
  | .loop z s => by simp only [svF]; rw [stF_T K fsX T' z, stF_T K fsX T' s]
  | .cont _ => by simp only [svF]
theorem stF_T (K : SC) (fsX : Nat → SemDX) (T' : Nat → Nat) : ∀ e : ParSpec.Nd, stF { K with T := T' } fsX e = stF K fsX e
  | .ite c a b t e => by simp only [stF]; rw [svF_T K fsX T' a, svF_T K fsX T' b, stF_T K fsX T' t, stF_T K fsX T' e]
  | .letE s w v b => by simp only [stF]; rw [svF_T K fsX T' v, stF_T K fsX T' b]
  | .cont e => by simp only [stF]; rw [svF_T K fsX T' e]
  | .const _ => by simp only [stF]; rw [svF_T K fsX T' (.const _)]
  | .loc _ _ => by simp only [stF]; rw [svF_T K fsX T' (.loc _ _)]
  | .bin op a b => by simp only [stF]; rw [svF_T K fsX T' (.bin op a b)]
  | .pair cs => by simp only [stF]; rw [svF_T K fsX T' (.pair cs)]
  | .call id as => by simp only [stF]; rw [svF_T K fsX T' (.call id as)]
  | .prim pn as => by simp only [stF]; rw [svF_T K fsX T' (.prim pn as)]
  | .loop z s => by simp only [stF]; rw [svF_T K fsX T' (.loop z s)]
theorem svLF_T (K : SC) (fsX : Nat → SemDX) (T' : Nat → Nat) :
    ∀ cs : List ParSpec.Nd, svLF { K with T := T' } fsX cs = svLF K fsX cs
  | [] => by simp only [svLF]
  | c :: cs => by simp only [svLF]; rw [svF_T K fsX T' c, svLF_T K fsX T' cs, wd_T K T' c]
end

/-- `semAtF` does not depend on the def table T -/
theorem semAtF_T (P : Templates.PC) (T' : Nat → Nat) (ds : List ParSpec.DefA) :
    ∀ k, semAtF ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k = semAtF P ds k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    -- G5: at every self-call depth (svF ignores the context's `fs`)
    have hD : ∀ j, semAtDF ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k j = semAtDF P ds k j := by
      intro j
      induction j with
      | zero =>
        rw [semAtDF, semAtDF]
        have e : ∀ f, svF (scAt ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k) f = svF { scAt P ds k with T := T' } f :=
          fun f => funext fun b => svF_fs { scAt P ds k with T := T' } f (scAt ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k).fs b
        have e2 : (fun n => if _h : n < k then semAtF ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds n else dfltF) =
            (fun n => if _h : n < k then semAtF P ds n else dfltF) := by
          funext n; split
          · exact ih n ‹_›
          · rfl
        rw [e, e2, svF_T]
      | succ j ihj =>
        rw [semAtDF, semAtDF]
        have e : ∀ f, svF (scW ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k
              (fun n => if _h : n < k then semAt ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds n else dflt)
              (semAtD ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k j)) f = svF { scAt P ds k with T := T' } f :=
          fun f => funext fun b => svF_fs { scAt P ds k with T := T' } f
            (scW ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k
              (fun n => if _h : n < k then semAt ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds n else dflt)
              (semAtD ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k j)).fs b
        have e' : ∀ f, svF (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)) f =
            svF (scAt P ds k) f :=
          fun f => funext fun b => svF_fs (scAt P ds k) f
            (scW P ds k (fun n => if _h : n < k then semAt P ds n else dflt) (semAtD P ds k j)).fs b
        have e2 : (fun n => if _h : n < k then semAtF ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds n
              else if n = k then semAtDF ⟨P.κ, P.hb, P.c29, P.inp, T'⟩ ds k j else dfltF) =
            (fun n => if _h : n < k then semAtF P ds n else if n = k then semAtDF P ds k j else dfltF) := by
          funext n; split
          · exact ih n ‹_›
          · rw [ihj]
        rw [e, e', e2, svF_T]
    funext xs
    rw [semAtF_eq, semAtF_eq, hD]

/-- **the cap theorem, E's form**: if `Sem` stops with `cap`, one room bound `R` (independent of the work block's base
and of the def table) makes main's kinded E semantics report `cap` -/
theorem main_capR (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyProg ds sigs) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hil : inp.length < 2 ^ 64) (κ : Nat) (hκ : κ < 2 ^ 40)
    (hSO : ∀ (i : Nat) (d : ParSpec.DefA), ds[i]? = some d → SelfOK i d = true) (hS : Sem κ ds inp = .error .cap) :
    ∃ R, ∀ (P : Templates.PC) (base len : Nat), P.κ = κ → P.hb = base + 16 → P.c29 = UInt64.ofNat inp.length →
      P.inp = inpW inp → base % 8 = 0 → base + len ≤ 2 ^ 32 → R ≤ len →
      semAtF P ds (ds.length - 1) [] ((base + len) / 8 * 8) ⟨base + 16, fun _ => none⟩ = .error .cap := by
  let P0 : Nat → Templates.PC := fun b => ⟨κ, b + 16, UInt64.ofNat inp.length, inpW inp, fun _ => 0⟩
  let Q : Nat → Nat → Prop := fun b N => ∀ len, b % 8 = 0 → b + len ≤ 2 ^ 32 → N ≤ len →
    semAtF (P0 b) ds (ds.length - 1) [] ((b + len) / 8 * 8) ⟨b + 16, fun _ => none⟩ = .error .cap
  have hmono : ∀ b N N', N ≤ N' → Q b N → Q b N' := fun b N N' hle hQ len h1 h2 h3 => hQ len h1 h2 (by omega)
  obtain ⟨R, hR⟩ := unif_fin Q hmono (2 ^ 32 + 1) (fun b _ => by
    by_cases h8 : b % 8 = 0
    · obtain ⟨N, hN⟩ := main_cap (P0 b) ds sigs Ks inp hTy hO hK2 rfl rfl hil hκ hSO ⟨b + 16, fun _ => none⟩
        (by show (b + 16) % 8 = 0; omega) (Nat.le_refl _) hS
      refine ⟨N + 24, fun len _ h2 h3 => hN _ ?_ ?_⟩
      · show b + 16 + N ≤ (b + len) / 8 * 8; omega
      · omega
    · exact ⟨0, fun len h1 => absurd h1 h8⟩)
  refine ⟨R, fun P base len e1 e2 e3 e4 h8 h2 h3 => ?_⟩
  have hP : P = ⟨(P0 base).κ, (P0 base).hb, (P0 base).c29, (P0 base).inp, P.T⟩ := by
    cases P; simp only [P0] at *; subst e1 e2 e3 e4; rfl
  rw [hP, semAtF_T (P0 base) P.T ds]
  exact hR base (by omega) len h8 h2 h3

end NanoMain
