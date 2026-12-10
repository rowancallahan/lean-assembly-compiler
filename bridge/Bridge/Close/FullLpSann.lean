/- Bridge.Close.FullLpSann: `lpCtx_ann`: `annOk` of a loop's two arms at all large `kf` (used by `lpOk_emitXs2`). -/
import Bridge.Close.FullLpT
import Bridge.Gen.ShapeB

namespace Bridge.Gen.Ann
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Real.NanoTiny (spine_c)
open Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- a strengthening of `emitDef_ann`: a loop-shaped stripped body has both arms annotated -/
theorem lpS_emitDef_ann2 {sig : String → Option (List Sh × Sh)} {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na}
    {ty v : X}
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some (d.params.map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some (di.params.map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds nat di b = some (ty, v)) :
    ∃ k, ∀ k', k ≤ k' → ∀ ps res bb, sigTy ty = some (ps, res) → strip ps.length v = some bb →
      ∀ ls Mo fi z T s, bb = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) →
        annOk sig k' ps.reverse z = true ∧ annOk sig k' (.nt :: ps.reverse) s = true := by
  unfold emitDef at h
  dsimp only at h
  generalize hcx : ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h
  have H : CxOK sig cx := by
    subst hcx
    refine ⟨hD, fun hl => ?_, hP⟩
    simp only [beq_iff_eq] at hl ⊢
    rcases hps : di.params with _ | ⟨p, rest⟩
    · rw [hps] at hl; cases hl
    · rw [hps] at hl; cases hl
      rw [hps] at hself
      exact ⟨hself.1, by simpa [psSh] using hself.2⟩
  have hctx : ctx (binders 0 di.params []) = (di.params.map psSh).reverse := by
    rw [ctx_binders]; simp [ctx]
  split at h
  · rename_i z s
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨kz, hkz⟩ := emit_ann H z _ _ _ _ hz
      obtain ⟨ks, hks⟩ := emit_ann H s _ _ _ _ hs
      rw [hctx] at hkz
      have hctx' : ctx ((0, .fuel) :: binders 0 di.params []) = .nt :: (di.params.map psSh).reverse := by
        show psSh Ps.fuel :: ctx (binders 0 di.params []) = _
        rw [hctx]; rfl
      rw [hctx'] at hks
      refine ⟨max kz ks, fun k' hk ps res bb h1 h2 ls Mo fi z' T s' hb => ?_⟩
      rw [sigTy_piX] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [List.length_map, strip_lamX] at h2
      simp only [ExprSpec.apps, List.foldl, Option.some.injEq] at h2
      rw [← h2] at hb
      simp only [X.app.injEq, X.lam.injEq] at hb
      obtain ⟨⟨⟨⟨-, -⟩, -⟩, rfl⟩, -, rfl⟩ := hb
      exact ⟨hkz k' (by omega), hks k' (by omega)⟩
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, nb, -⟩ := (emit_ok H b _ _ _ _ hb).1
      refine ⟨0, fun k' hk ps res bb h1 h2 ls Mo fi z' T s' hb' => ?_⟩
      rw [sigTy_piX] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [List.length_map, strip_lamX] at h2
      simp only [Option.some.injEq] at h2
      subst h2 hb'
      simp [noNC, outside] at nb
    · cases h

theorem lpS_annTable2 {ds : List DefI} {ns : List (List Nat)} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (he : emitAllL ds 0 ns as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) :
    ∃ k, ∀ k', k ≤ k' → ∀ e ∈ o, ∀ ps res bb, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some bb →
      ∀ ls Mo fi z T s, bb = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) →
        annOk (sigOf o) k' ps.reverse z = true ∧ annOk (sigOf o) k' (.nt :: ps.reverse) s = true := by
  obtain ⟨hol, hspec⟩ := emitAllL_spec he
  have hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d →
      nameS d.name ∉ resNames ∧ sigOf o (nameS d.name) = some (d.params.map psSh, d.res) := by
    intro i d hi
    have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hspec i hil
    simp only [Nat.zero_add] at e1
    rw [hi] at e1; cases e1
    have hm : (nameS d.name, ty, v) ∈ o := List.mem_of_getElem? e2
    refine ⟨reserved_res (hres _ hm), ?_⟩
    simp [sigOf, lookup_nodup hnd hm, emitDef_ty e3, sigTy_piX]
  have hP : ∀ n, VType.primSig n ≠ none → sigOf o n = none := by
    intro n hn
    rcases hl : o.lookup n with _ | ⟨ty, v⟩
    · simp [sigOf, hl]
    · exact absurd (reserved_prim (hres _ (lookup_mem hl))) hn
  have hent : ∀ e ∈ o, ∃ k, ∀ k', k ≤ k' → ∀ ps res bb, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some bb →
      ∀ ls Mo fi z T s, bb = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) →
        annOk (sigOf o) k' ps.reverse z = true ∧ annOk (sigOf o) k' (.nt :: ps.reverse) s = true := by
    intro e hm
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
    obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hspec j (by omega)
    simp only [Nat.zero_add] at e1
    rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
    exact lpS_emitDef_ann2 hD (hD j di e1) hP e3
  exact fuel_all (P := fun k' e => ∀ ps res bb, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some bb →
      ∀ ls Mo fi z T s, bb = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) →
        annOk (sigOf o) k' ps.reverse z = true ∧ annOk (sigOf o) k' (.nt :: ps.reverse) s = true) hent

theorem lpS_emitXs_ann2 {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ k, ∀ k', k ≤ k' → ∀ e ∈ o, ∀ ps res bb, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some bb →
      ∀ ls Mo fi z T s, bb = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T s) →
        annOk (sigOf o) k' ps.reverse z = true ∧ annOk (sigOf o) k' (.nt :: ps.reverse) s = true := by
  obtain ⟨t0, ts, toks, ds, as, h1, h0, h2, hpd, hn, he, hnd, hres, hlen, hmn⟩ := emitXs_inv h
  exact lpS_annTable2 he hlen hnd hres

end Bridge.Gen.Ann

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

section annren

private theorem renX_eq_app {D : List String} {x p q : X} (h : renX D x = .app p q) :
    ∃ p' q', x = .app p' q' ∧ renX D p' = p ∧ renX D q' = q := by
  cases x <;> simp only [renX, reduceCtorEq, X.app.injEq] at h
  · rename_i f a; exact ⟨f, a, rfl, h.1, h.2⟩

private theorem renX_eq_lam {D : List String} {x p q : X} (h : renX D x = .lam p q) :
    ∃ p' q', x = .lam p' q' ∧ renX D p' = p ∧ renX D q' = q := by
  cases x <;> simp only [renX, reduceCtorEq, X.lam.injEq] at h
  · rename_i f a; exact ⟨f, a, rfl, h.1, h.2⟩

private theorem renX_eq_bv {D : List String} {x : X} {i : Nat} (h : renX D x = .bv i) : x = .bv i := by
  cases x <;> simp only [renX, reduceCtorEq] at h
  · exact h

private theorem renX_eq_c {D : List String} {x : X} {n : String} {ls : List Nat} (h : renX D x = .c n ls) :
    ∃ n', x = .c n' ls ∧ renN D n' = n := by
  cases x <;> simp only [renX, reduceCtorEq, X.c.injEq] at h
  · rename_i m l; obtain ⟨h1, rfl⟩ := h; exact ⟨m, rfl, h1⟩


private theorem renN_prod {D : List String} {n : String} (h : renN D n = "Prod.casesOn") : n = "Prod.casesOn" := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg (fun t : String => t.toList.head?) h
    simp at this
  · exact h

private theorem renN_ite {D : List String} {n : String} (h : renN D n = "ite") : n = "ite" := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg (fun t : String => t.toList.head?) h
    simp at this
  · exact h

theorem annOk_ren_aux {o : List (String × X × X)} (hres : ∀ e ∈ o, reserved e.1 = false)
    (hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool") (k : Nat) (n : Nat) :
    ∀ (x : X) (Γ : List Sh), sizeOf x = n → Gen.Ann.annOk (sigOf o) k Γ x = true →
      Gen.Ann.annOk (sigOf (renameProg o)) k Γ (renX (renDom o) x) = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  have IH : ∀ y Γ, sizeOf y < n → Gen.Ann.annOk (sigOf o) k Γ y = true →
      Gen.Ann.annOk (sigOf (renameProg o)) k Γ (renX (renDom o) y) = true :=
    fun y Γ hy => ih _ hy y Γ rfl
  intro x Γ hn h
  cases x with
  | bv _ => simp [Gen.Ann.annOk, renX]
  | c _ _ => simp [Gen.Ann.annOk, renX]
  | nat _ => simp [Gen.Ann.annOk, renX]
  | lam _ _ => simp [Gen.Ann.annOk, renX]
  | pi _ _ => simp [Gen.Ann.annOk, renX]
  | lt nd t v b =>
    have hD := Gen.RenProg.hD_of hres
    simp only [Gen.Ann.annOk] at h
    split at h
    · rename_i sv hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [renX, Gen.Ann.annOk]
      rw [Gen.RenProg.xsh_prog hres hB k Γ v sv hv]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, IH v Γ (by subst hn; simp; omega) h2⟩, IH b _ (by subst hn; simp; omega) h3⟩
      rw [h1, Gen.RenProg.renX_shTy hD]
    · cases h
  | app f a =>
    have hD := Gen.RenProg.hD_of hres
    by_cases hp : ∃ ls A B Mo v T1 T2 body, f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v ∧
        a = .lam T1 (.lam T2 body)
    · obtain ⟨ls, A, B, Mo, v, T1, T2, body, rfl, rfl⟩ := hp
      rw [Gen.Ann.annOk.eq_7] at h
      have e : renX (renDom o) (.app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v)
          (.lam T1 (.lam T2 body))) = .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) (renX (renDom o) A))
            (renX (renDom o) B)) (renX (renDom o) Mo)) (renX (renDom o) v))
            (.lam (renX (renDom o) T1) (.lam (renX (renDom o) T2) (renX (renDom o) body))) := by
        simp [renX, Gen.RenProg.renN_res hD (n := "Prod.casesOn") (by decide)]
      rw [e, Gen.Ann.annOk.eq_7]
      split at h
      · rename_i l r hv
        split at h
        · rename_i sb hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨c1, c2, c3, c4, c5, c6⟩, h2⟩, h3⟩ := h
          rw [Gen.RenProg.xsh_prog hres hB k Γ v _ hv]; dsimp only
          rw [Gen.RenProg.xsh_prog hres hB k _ body _ hb]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨c1, ?_, ?_, ?_, ?_, ?_⟩, IH v Γ (by subst hn; simp; omega) h2⟩, IH body _ (by subst hn; simp; omega) h3⟩
          · rw [c2, Gen.RenProg.renX_shTy hD]
          · rw [c3, Gen.RenProg.renX_shTy hD]
          · rw [c4, Gen.RenProg.renX_shTy hD]
          · rw [c5, Gen.RenProg.renX_shTy hD]
          · rw [c6]; simp only [renX, Gen.RenProg.renX_shTy hD]
        · cases h
      · cases h
    by_cases hi : ∃ ls T c dd t, f = .app (.app (.app (.app (.c "ite" ls) T) c) dd) t
    · obtain ⟨ls, T, c, dd, t, rfl⟩ := hi
      rw [Gen.Ann.annOk.eq_8] at h
      have e : renX (renDom o) (.app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) a) =
          .app (.app (.app (.app (.app (.c "ite" ls) (renX (renDom o) T)) (renX (renDom o) c))
            (renX (renDom o) dd)) (renX (renDom o) t)) (renX (renDom o) a) := by
        simp [renX, Gen.RenProg.renN_res hD (n := "ite") (by decide)]
      rw [e, Gen.Ann.annOk.eq_8]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨IH c Γ (by subst hn; simp; omega) h.1.1, IH t Γ (by subst hn; simp; omega) h.1.2⟩, IH a Γ (by subst hn; simp; omega) h.2⟩
    · rw [Gen.Ann.annOk.eq_9 _ _ _ f a (fun ls A B Mo v T1 T2 body h1 h2 => hp ⟨ls, A, B, Mo, v, T1, T2, body, h1, h2⟩)
        (fun ls T c dd t h1 => hi ⟨ls, T, c, dd, t, h1⟩)] at h
      simp only [renX]
      rw [Gen.Ann.annOk.eq_9]
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨IH f Γ (by subst hn; simp; omega) h.1, IH a Γ (by subst hn; simp; omega) h.2⟩
      · intro ls A B Mo v T1 T2 body h1 h2
        obtain ⟨p1, q1, hf1, h1p, h1q⟩ := renX_eq_app h1
        obtain ⟨p2, q2, hf2, h2p, h2q⟩ := renX_eq_app h1p
        obtain ⟨p3, q3, hf3, h3p, h3q⟩ := renX_eq_app h2p
        obtain ⟨p4, q4, hf4, h4p, h4q⟩ := renX_eq_app h3p
        obtain ⟨n', hf5, hn'⟩ := renX_eq_c h4p
        obtain ⟨t1, b1, ha1, h5p, h5q⟩ := renX_eq_lam h2
        obtain ⟨t2, b2, hb1, h6p, h6q⟩ := renX_eq_lam h5q
        have := renN_prod hn'
        subst this hf5
        exact hp ⟨ls, q4, q3, q2, q1, t1, t2, b2, by rw [hf1, hf2, hf3, hf4], by rw [ha1, hb1]⟩
      · intro ls T c dd t h1
        obtain ⟨p1, q1, hf1, h1p, h1q⟩ := renX_eq_app h1
        obtain ⟨p2, q2, hf2, h2p, h2q⟩ := renX_eq_app h1p
        obtain ⟨p3, q3, hf3, h3p, h3q⟩ := renX_eq_app h2p
        obtain ⟨p4, q4, hf4, h4p, h4q⟩ := renX_eq_app h3p
        obtain ⟨n', hf5, hn'⟩ := renX_eq_c h4p
        have := renN_ite hn'
        subst this hf5
        exact hi ⟨ls, q4, q3, q2, q1, by rw [hf1, hf2, hf3, hf4]⟩

theorem annOk_ren {o : List (String × X × X)} (hres : ∀ e ∈ o, reserved e.1 = false)
    (hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool") (k : Nat) (x : X) (Γ : List Sh)
    (h : Gen.Ann.annOk (sigOf o) k Γ x = true) :
    Gen.Ann.annOk (sigOf (renameProg o)) k Γ (renX (renDom o) x) = true :=
  annOk_ren_aux hres hB k _ x Γ rfl h

end annren

theorem lpCtx_ann {o : List (String × X × X)} (h : ∃ src, emitXs src = .ok o) :
    ∃ kf0, ∀ kf, kf0 ≤ kf → ∀ {e : String × X × X} {ps : List Sh} {res : Sh} {ls : List Nat} {Mo : X} {fi : Nat}
      {z T0 s : X}, LoopCtx o kf e ps res ls Mo fi z T0 s →
      Gen.Ann.annOk (sigOf (renameProg o)) kf ps.reverse z = true ∧
        Gen.Ann.annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true := by
  obtain ⟨src, hsrc⟩ := h
  obtain ⟨k, hk⟩ := Gen.Ann.lpS_emitXs_ann2 hsrc
  refine ⟨k, fun kf hkf e ps res ls Mo fi z T0 s hc => ?_⟩
  obtain ⟨-, hres⟩ := Gen.ProgAll.emitXs_names hsrc
  have hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool" := fun e he hn => by
    have := hres e he; rw [hn] at this; exact absurd this (by decide)
  have hmem := hc.mem
  unfold renameProg at hmem
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 hmem
  have hsig := hc.sig
  have hbody := hc.body
  simp only at hsig hbody
  obtain ⟨ps0, res0, b0, hty0, -, -⟩ := Gen.ShapeB.emitXs_form hsrc e0 he0
  have hs0 : sigTy e0.2.1 = some (ps0, res0) := by rw [hty0]; exact Gen.ShapeB.sigTy_piX' res0 ps0
  have hs1 := Gen.RenProg.sigTy_ren (Gen.RenProg.hD_of hres) _ _ hs0
  rw [hsig] at hs1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs1)
  rw [strip_renX] at hbody
  cases hst : strip ps.length e0.2.2 with
  | none => rw [hst] at hbody; cases hbody
  | some b =>
    rw [hst] at hbody
    simp only [Option.map_some, Option.some.injEq] at hbody
    obtain ⟨p1, q1, rfl, h1p, h1q⟩ := renX_eq_app hbody
    obtain ⟨p2, q2, rfl, h2p, h2q⟩ := renX_eq_app h1p
    obtain ⟨p3, q3, rfl, h3p, h3q⟩ := renX_eq_app h2p
    obtain ⟨p4, q4, rfl, h4p, h4q⟩ := renX_eq_app h3p
    obtain ⟨n', rfl, hn'⟩ := renX_eq_c h4p
    obtain ⟨t1, s1, rfl, h5p, h5q⟩ := renX_eq_lam h1q
    have := renX_eq_bv h3q
    subst this
    have := Gen.RenProg.renN_casesOn hn'
    subst this
    obtain ⟨hz, hs⟩ := hk kf hkf e0 he0 ps res _ hs0 hst _ _ _ _ _ _ rfl
    exact ⟨h2q ▸ annOk_ren hres hB kf q2 _ hz, h5q ▸ annOk_ren hres hB kf s1 _ hs⟩

end Bridge.Close
