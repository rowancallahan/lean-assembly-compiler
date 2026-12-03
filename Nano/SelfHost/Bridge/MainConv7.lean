/- Nano/SelfHost/Bridge/MainConv7: the converse bridge — the program: every def meets both contracts, and when `Sem`
succeeds, main's E semantics succeeds given enough room (`main_ex`). -/
import Nano.SelfHost.Bridge.MainConv6

namespace NanoMain
open Templates

/-- **every def meets its contract** (by induction over the program, O's walk accumulating parameter / result kinds) -/
theorem prog_both (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyProg ds sigs) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : P.κ < 2 ^ 40) :
    ∀ n, n ≤ ds.length → ∃ ps rs, ps.length = n ∧ rs.length = n ∧
      OwnSpec.progOk ps rs (Ks.drop n) (ds.drop n) = true ∧
      ∀ i (hi : i < n), ∃ R, rs[i]? = some R ∧ (∀ x ∈ R, x ≤ 1) ∧ R.length = (dA ds i).nres ∧
        ps[i]? = some ((Ks.getD i []).take (dA ds i).npw) ∧
        ∃ f, (means inp P.κ [] ds)[i]? = some f ∧
          DefR P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) R f (semAt P ds i) ∧
          DefEx P.hb P.κ (sigs.getD i ([], [])).1 ((Ks.getD i []).take (dA ds i).npw) f (semAt P ds i) := by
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
      -- G5: the def's context at self-call depth j: self entry `f` (Sem) / `g` (E) meeting the def's own contracts
      have hpl : ps.length = rs.length := by rw [hl1, hl2]
      have hmn : ((means inp P.κ [] ds).take n).length = n := by
        rw [List.length_take, means_len]; simp; omega
      have hDt : sigs.take (n + 1) = sigs.take n ++ [sigs[n]] := List.take_succ_eq_append_getElem hsn
      have hT1 : TyDef (sigs.take n ++ [sigs[n]]) ds[n] sigs[n] := hDt ▸ ⟨t1, t2, t3, t4⟩
      let oc : OwnSpec.Cx := ({ ps, rs, K, npw := ds[n].npw } : OwnSpec.Cx).view R
      let Kg := fun g => scW P ds n (fun i => if _h : i < n then semAt P ds i else dflt) g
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
      -- the callee entries of `oc`: below n from `hall`, n itself = (f, g)
      have callee : ∀ (f : List W → Except Stop (List W)) (g : SemD) (i : Nat) P' R', oc.ps[i]? = some P' →
          oc.rs[i]? = some R' → ∃ f', (cxf f).defs[i]? = some f' ∧ ((i < n ∧ ∃ R0, rs[i]? = some R0 ∧ R' = R0 ∧
            P' = (Ks.getD i []).take (dA ds i).npw ∧ (means inp P.κ [] ds)[i]? = some f' ∧ (Kg g).fs i = semAt P ds i) ∨
            (i = n ∧ P' = K.take ds[n].npw ∧ R' = R ∧ f' = f ∧ (Kg g).fs i = g)) := by
        intro f g i P' R' hp hr
        simp only [oc, OwnSpec.Cx.view] at hp hr
        rcases Nat.lt_or_ge i n with hi | hi
        · rw [List.getElem?_append_left (by omega)] at hp hr
          obtain ⟨R0, h0, -, -, hp0, f', hf', -⟩ := hall i hi
          rw [hp] at hp0; cases hp0
          refine ⟨f', by simp only [cxf]; rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]; exact hf',
            .inl ⟨hi, R0, h0, by rw [hr] at h0; cases h0; rfl, rfl, hf', by simp [Kg, scW, hi]⟩⟩
        · have hin : i = n := by have := (List.getElem?_eq_some_iff.1 hr).1; simp at this; omega
          subst hin
          rw [List.getElem?_append_right (by omega)] at hp hr; simp [hl1] at hp; simp [hl2] at hr
          exact ⟨f, by simp only [cxf]; rw [List.getElem?_append_right (by omega)]; simp [hmn],
            .inr ⟨rfl, hp.symm, hr.symm, rfl, by simp [Kg, scW]⟩⟩
      have step : ∀ (f : List W → Except Stop (List W)) (g : SemD), Resp f sigs[n] → (∀ a, Mo (g a)) →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R f g → DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw) f g →
          DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMean inp P.κ ((means inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (Kg g) (dA ds n).body)) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMean inp P.κ ((means inp P.κ [] ds).take n ++ [f]) ds[n])
            (defS (dA ds n).npw (dA ds n).nslots (sv (Kg g) (dA ds n).body)) := by
        intro f g hf hgm hfr hfe
        have hCR : CallR (cxf f) (Kg g) oc (sigs.take (n + 1)) := fun i P' R' hp hr => by
          obtain ⟨f', hf', hc⟩ := callee f g i P' R' hp hr
          refine ⟨f', hf', fun sg' hs => ?_⟩
          rcases hc with ⟨hi, R0, h0, rfl, rfl, hmf, hfs⟩ | ⟨rfl, rfl, rfl, rfl, hfs⟩
          · obtain ⟨R1, h1, -, -, -, f1, hf1, hdr, -⟩ := hall i hi
            rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
            rw [List.getElem?_take_of_lt (by omega)] at hs
            have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
            rw [this] at hdr; rw [hfs]; exact hdr
          · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
            rw [hfs]; exact hfr
        have hCE : CallEx (cxf f) (Kg g) oc (sigs.take (n + 1)) := fun i P' R' hp hr => by
          obtain ⟨f', hf', hc⟩ := callee f g i P' R' hp hr
          refine ⟨f', hf', fun sg' hs => ?_⟩
          rcases hc with ⟨hi, R0, h0, rfl, rfl, hmf, hfs⟩ | ⟨rfl, rfl, rfl, rfl, hfs⟩
          · obtain ⟨R1, h1, -, -, -, f1, hf1, -, hde⟩ := hall i hi
            rw [h0] at h1; cases h1; rw [hmf] at hf1; cases hf1
            rw [List.getElem?_take_of_lt (by omega)] at hs
            have : sigs.getD i ([], []) = sg' := by simp [List.getD_eq_getElem?_getD, hs]
            rw [this] at hde; rw [hfs]; exact hde
          · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsn] at hs; cases hs
            rw [hfs]; exact hfe
        have hFMn : ∀ i args, Mo ((Kg g).fs i args) := fun i a => by
          simp only [Kg, scW]
          split
          · exact semAt_mo P ds i a
          · split
            · exact hgm a
            · exact dflt_mo a
        have hX : CtxR (cxf f) (Kg g) := ⟨rfl, by simp [Kg, cxf, scW, hc29], by simp [Kg, cxf, scW, hinp], hil⟩
        have hC' : CtxOK (cxf f) (sigs.take (n + 1)) := hDt ▸ ctx_snoc (ctxOK_take hC n) hf
        have hDR := def_ok (cxf f) (Kg g) oc (sigs.take (n + 1)) hRs hW hX hCR hC' hK2' ds[n] sigs[n] R ps rs hpl
          ⟨t1, t2, t3, t4⟩ hd rfl (by simp only [Kg, scW, hda])
        have hDE := def_ex (cxf f) (Kg g) oc (sigs.take (n + 1)) hRs hW hX hCR hCE hFMn (by simpa [Kg, scW] using hκ) hC'
          hK2' ds[n] sigs[n] R ⟨t1, t2, t3, t4⟩ ps rs hpl hd rfl (by simp only [Kg, scW, hda])
        rw [← hda] at hDR hDE ⊢; exact ⟨hDR, hDE⟩
      have hJ : ∀ j, DefR P.hb P.κ sigs[n].1 (K.take ds[n].npw) R
            (defMeanR inp P.κ ((means inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) ∧
          DefEx P.hb P.κ sigs[n].1 (K.take ds[n].npw)
            (defMeanR inp P.κ ((means inp P.κ [] ds).take n) ds[n] j) (semAtD P ds n j) := by
        intro j
        induction j with
        | zero =>
          rw [defMeanR, semAtD_zero]
          exact step _ dflt (resp_cap _) dflt_mo (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp [dflt] at h)
            (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        | succ j ih =>
          rw [defMeanR, semAtD_succ]
          exact step _ _ (defMeanR_ok (ctxOK_take hC n) hT1 j) (semAtD_mo P ds n j) ih.1 ih.2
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
          refine ⟨fun σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs => ?_, fun σ args ws H res a1 a2 a3 a4 a5 hf => ?_⟩
          · rw [semAt_eq, hda] at hs
            have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanX, hdep]
            exact (hJ _).1 σ args ws sp H rs' H' a1 a2 a3 a4 a5 hs
          · have hdep := depth_match (σ := σ) (P := K.take ds[i].npw) ⟨t1, t2, t3, t4⟩ a4 a5
            simp only [defMeanX, hdep] at hf
            have E := (hJ _).2 σ args ws H res a1 a2 a3 a4 a5 hf
            obtain ⟨N, hN⟩ := E
            exact ⟨N, fun sp h1 h2 => by rw [semAt_eq, hda]; exact hN sp h1 h2⟩
    · simp at hpo

/-- **main, existence**: if `Sem` succeeds, then from any well-formed heap above `hb`, main's E semantics succeeds
given enough room, and its result is what `Sem` returns -/
theorem main_ex (P : Templates.PC) (ds : List ParSpec.DefA) (sigs : List Sig) (Ks : List (List Nat)) (inp : List UInt8)
    (hTy : TyProg ds sigs) (hO : OwnSpec.progOk [] [] Ks ds = true) (hK2 : ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2)
    (hc29 : P.c29 = UInt64.ofNat inp.length) (hinp : P.inp = inpW inp) (hil : inp.length < 2 ^ 64) (hκ : P.κ < 2 ^ 40)
    (H : Hp) (h8 : H.top % 8 = 0) (hhb : P.hb ≤ H.top) (y : List UInt8) (hS : Sem P.κ ds inp = .ok y) :
    ∃ N, ∀ sp, H.top + N ≤ sp → sp < 2 ^ 62 → ∃ a l H', semAt P ds (ds.length - 1) [] sp H = some ([a], H') ∧
      BufAt P.hb P.κ H' a l ∧ y = l.map UInt64.toUInt8 := by
  obtain ⟨hsl, hts, hlast⟩ := id hTy
  have hne : sigs ≠ [] := by intro e; simp [e] at hlast
  have hpos : 0 < ds.length := by have := List.length_pos_iff.2 hne; omega
  have hk : ds.length - 1 < ds.length := by omega
  have hsk : sigs[ds.length - 1]? = some ([], [.b]) := by
    rw [List.getLast?_eq_getElem?] at hlast; rw [← hsl]; exact hlast
  obtain ⟨ps, rs, -, -, -, hall⟩ := prog_both P ds sigs Ks inp hTy hO hK2 hc29 hinp hil hκ ds.length (Nat.le_refl _)
  obtain ⟨R, -, -, -, -, f, hf, -, hDE⟩ := hall (ds.length - 1) hk
  have hsg : sigs.getD (ds.length - 1) ([], []) = ([], [.b]) := by simp [List.getD_eq_getElem?_getD, hsk]
  rw [hsg] at hDE
  obtain ⟨t1, -, -, -⟩ := hts (ds.length - 1) _ _ (List.getElem?_eq_getElem hk) hsk
  have hnpw : (dA ds (ds.length - 1)).npw = 0 := by rw [dA_get ds _ hk]; simpa using t1
  rw [hnpw, List.take_zero] at hDE
  have hA0 : AHeap P.hb P.κ H (fun _ => none) := ⟨fun a l h => (by cases h), fun a b _ h _ => (by simp at h)⟩
  have hAr : ArgsR (fun _ => none) [] [] [] :=
    ⟨rfl, rfl, fun j x u h => by simp at h, fun j x h => by simp at h, fun j j' l l' u u' _ h => by simp at h⟩
  have hml := means_len inp P.κ ds []
  simp only [List.length_nil, Nat.zero_add] at hml
  have hf' : (means inp P.κ [] ds)[ds.length - 1]? = some f := by simpa using hf
  have hS0 := hS
  unfold Sem at hS0
  rw [List.getLast?_eq_getElem?, hml, hf'] at hS0
  obtain ⟨res, hres⟩ : ∃ res, f [] = .ok res := by
    simp only at hS0; split at hS0
    · exact ⟨_, by assumption⟩
    · exact ⟨_, by assumption⟩
    · cases hS0
  obtain ⟨N, hN⟩ := hDE _ [] [] H res hA0 h8 hhb rfl hAr hres
  refine ⟨N, fun sp h1 h2 => ?_⟩
  obtain ⟨⟨vs, H'⟩, hs⟩ := hN sp h1 h2
  obtain ⟨a, l, rfl, hb, hS'⟩ := main_bridge P ds sigs Ks inp hTy hO hK2 hc29 hinp hil sp H vs H' h8 hhb hs
  rw [hS] at hS'
  exact ⟨a, l, H', hs, hb, by cases hS'; rfl⟩

end NanoMain
