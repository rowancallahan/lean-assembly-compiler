/- Bridge.Gen.XshProg: GenOkF's syntactic half for every program the front end accepts (EXPR.md §10):
`emitXs src = .ok o` (and `o`'s `m : List UInt8 → List UInt8`) ⇒ `∃ kf, progOkB kf o ∧ sigFlatB o`. From
`XshOk.emit_ok` per def (`emitDef_ok`: plain bodies and fuel loops), the def table's signatures (`emitAll`), and
`emitXs`'s name checks (distinct, not `reserved`). -/
import Bridge.Gen.XshOk
import Bridge.Gen.Frag
import Nano.Expr.Correct

namespace Bridge.Gen.XshProg
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk
open Bridge.Real.NanoTiny (spine_c)

/-! ## types and binders -/

/-- a header without bytes (`ExprSpec.DefI.words`) -/
def WDef (d : DefI) : Prop := d.params.map wPs = d.params ∧ wSh d.res = d.res
def WD (ds : List DefI) : Prop := ∀ d ∈ ds, WDef d
theorem wSh_idem : ∀ s : Sh, wSh (wSh s) = wSh s
  | .uw | .b8 | .big | .w32 | .huge | .any | .nt | .bf | .ls => rfl
  | .p a b => by simp only [wSh, wSh_idem a, wSh_idem b]
theorem wPs_idem (p : Ps) : wPs (wPs p) = wPs p := by cases p <;> simp [wPs, wSh_idem]
theorem WD_words (ds : List DefI) : WD (ds.map DefI.words) := fun d hd => by
  obtain ⟨d0, -, rfl⟩ := List.mem_map.1 hd
  exact ⟨by simp [DefI.words, List.map_map, Function.comp_def, wPs_idem], wSh_idem _⟩

theorem shOf_shTy : ∀ s : Sh, sigTy.shOf (shTy s) = some (wSh s)
  | .uw | .b8 | .big | .w32 | .huge | .any | .nt | .bf | .ls => rfl
  | .p a b => by simp [shTy, ExprSpec.apps, sigTy.shOf, shOf_shTy a, shOf_shTy b, wSh]

theorem sigTy_shTy : ∀ s : Sh, sigTy (shTy s) = some ([], wSh s)
  | .uw | .b8 | .big | .w32 | .huge | .any | .nt | .bf | .ls => rfl
  | .p a b => by simp [shTy, ExprSpec.apps, sigTy, sigTy.shOf, shOf_shTy a, shOf_shTy b, wSh]

theorem sigTy_piX (r : Sh) : ∀ ps : List Ps, sigTy (piX ps (shTy r)) = some (ps.map fun p => wSh (psSh p), wSh r)
  | [] => sigTy_shTy r
  | p :: ps => by
    show sigTy (.pi (shTy (psSh p)) (piX ps (shTy r))) = _
    simp [sigTy, shOf_shTy, sigTy_piX r ps]
theorem sigTy_def {d : DefI} (h : WDef d) : sigTy (piX (mv d.cj d.params) (shTy d.res)) = some ((mv d.cj d.params).map psSh, d.res) := by
  rw [sigTy_piX, h.2]
  congr 2
  refine List.map_congr_left fun p hp => ?_
  have hp := mv_mem.1 hp
  have e : wPs p = p := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    have := congrArg (·[i]?) h.1
    simp only [List.getElem?_map, hi, Option.map_some, Option.some.injEq] at this
    exact this
  cases p with
  | sh s => simpa [wPs, psSh] using e
  | _ => rfl

theorem ctx_binders : ∀ (s : Nat) (ps : List Ps) (bs : Bs), ctx (binders s ps bs) = (ps.map psSh).reverse ++ ctx bs
  | _, [], bs => by simp [binders]
  | s, p :: ps, bs => by rw [binders, ctx_binders]; simp [ctx]

/-- the binder stack in the order of the source: the shapes and the length -/
theorem ctx_src (j : Nat) (ps : List Ps) : ctx (srcV j (binders 0 ps [])) = ((mv j ps).map psSh).reverse := by
  have h : ctx (srcV j (binders 0 ps [])) = srcV j (ctx (binders 0 ps [])) := by
    simp only [ctx, srcV, List.map_reverse, ← mv_map]
  rw [h, ctx_binders]; simp [ctx, srcV, mv_map]
theorem src_len (j : Nat) (ps : List Ps) : (srcV j (binders 0 ps [])).length = ps.length := by simp [srcV, mv_length, binders_len]

/-- a loop's parameters in the order of the source -/
theorem loop_ps {j : Nat} {ps : List Ps} (h : ps.head? = some .fuel) : (((mv j ps).map psSh).reverse)[ps.length - 1 - j]? = some .nt ∧ 0 < ps.length := by
  cases ps with
  | nil => cases h
  | cons p rest =>
    cases h
    refine ⟨?_, by simp⟩
    rw [← mv_map, List.map_cons]
    have := srcV_idx j (rest.map psSh).reverse.reverse (psSh .fuel)
    simp only [srcV, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.length_map] at this
    simpa [psSh] using this

/-! ## one def -/

section
variable {sig : String → Option (List Sh × Sh)}

theorem emitDef_ty {ds : List DefI} {di : DefI} {b : Na} {ty v : X}
    (h : emitDef ds di b = some (ty, v)) : ty = piX (mv di.cj di.params) (shTy di.res) := by
  unfold emitDef at h
  dsimp only at h
  generalize ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)
    = cx at h
  split at h
  · rename_i z s
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h

/-- **one def**: its table entry passes `entryOkB` from some fuel on -/
theorem emitDef_ok {ds : List DefI} {di : DefI} {b : Na} {ty v : X}
    (hcl : WDef di)
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some ((mv di.cj di.params).map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds di b = some (ty, v)) :
    ∃ k, ∀ k', k ≤ k' → Gen.entryOkB sig k' (nameS di.name, ty, v) = true := by
  unfold emitDef at h
  dsimp only at h
  generalize hcx : ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)
    = cx at h
  have H : CxOK sig cx := by
    subst hcx
    refine ⟨hD, fun hl => ?_, hP⟩
    simp only [beq_iff_eq] at hl ⊢
    rcases hps : di.params with _ | ⟨p, rest⟩
    · rw [hps] at hl; cases hl
    · rw [hps] at hl; cases hl
      rw [hps] at hself
      exact ⟨hself.1, by rw [hself.2, ← mv_map]; rfl⟩
  have hres : cx.res = di.res := by subst hcx; rfl
  have hctx : ctx (srcV di.cj (binders 0 di.params [])) = ((mv di.cj di.params).map psSh).reverse := by
    exact ctx_src _ _
  split at h
  · -- fuel loop
    rename_i z s
    split at h
    · cases h
    rename_i hhead
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · rename_i hc
      obtain ⟨hzs, hss, hsome⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨⟨kz, hkz⟩, nz, sz⟩ := (emit_ok H z _ _ _ _ hz).1
      obtain ⟨⟨ks, hks⟩, ns, ss'⟩ := (emit_ok H s _ _ _ _ hs).1
      have ez : zs.getD cx.res = di.res := by cases zs <;> simp_all [agree]
      have es : ss.getD cx.res = di.res := by cases ss <;> simp_all [agree]
      rw [ez] at hkz; rw [hctx] at hkz sz; rw [es] at hks
      have hctx' : ctx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) = .nt :: ((mv di.cj di.params).map psSh).reverse := by
        show psSh Ps.fuel :: ctx (srcV di.cj (binders 0 di.params [])) = _
        rw [hctx]; rfl
      rw [hctx'] at hks ss'
      have hhd : di.params.head? = some .fuel := by simpa using hhead
      obtain ⟨hh, h0l⟩ := loop_ps (j := di.cj) hhd
      have hbl := src_len di.cj di.params
      refine ⟨max kz ks + 1, fun k' hk => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
      have e1 := hkz k (by omega); have e2 := hks k (by omega); have e3 := hkz (k + 1) (by omega)
      have e4 := hks (k + 1) (by omega)
      simp only [List.length_reverse, List.length_map, List.length_cons] at sz ss'
      simp only [Gen.entryOkB, sigTy_def hcl, List.length_map, strip_lamX]
      rw [xsh_apps]
      simp only [xshApp, spine_c]
      have hbl' : (mv di.cj (binders 0 di.params []).reverse).reverse.length = di.params.length := hbl
      rw [hbl']
      simp [Gen.bodyOkB, ExprSpec.apps, List.foldl, e1, e2, e3, e4, nz, ns, sz, ss', hh, noNC, outside]
    · cases h
  · -- a plain body
    simp only [bind, Option.bind] at h
    rcases hb : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · rename_i hbs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hbs
      obtain ⟨⟨kb, hkb⟩, nb, sb⟩ := (emit_ok H b _ _ _ _ hb).1
      simp only [Option.getD_some, hctx] at hkb sb
      refine ⟨kb, fun k' hk => ?_⟩
      simp [Gen.entryOkB, sigTy_def hcl, strip_lamX, Gen.bodyOkB, hkb k' hk, nb]
    · cases h
/-! ## the table -/

theorem emitAll_spec {ds : List DefI} : ∀ {i : Nat} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAll ds i as st = some o →
    o.length = as.length ∧ ∀ j, j < as.length → ∃ di ty v b, ds[i + j]? = some di ∧
      o[j]? = some (nameS di.name, ty, v) ∧ emitDef ds di b = some (ty, v)
  | _, [], ([], []), o, h => by simp [emitAll] at h; subst h; simp
  | _, [], (_ :: _, _), o, h => by simp [emitAll] at h
  | _, [], ([], _ :: _), o, h => by simp [emitAll] at h
  | i, da :: as, st, o, h => by
    simp only [emitAll] at h
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases h1 : annot da.body st with _ | ⟨b, st1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : ds[i]? with _ | di <;> rw [h2] at h <;> simp only at h
    · cases h
    rcases h3 : emitDef ds di b with _ | ⟨t, v⟩ <;> rw [h3] at h <;> simp only at h
    · cases h
    rcases h4 : emitAll ds (i + 1) as st1 with _ | rest <;> rw [h4] at h <;> simp at h
    subst h
    obtain ⟨hl, hr⟩ := emitAll_spec h4
    refine ⟨by simp [hl], fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨di, t, v, b, by simpa using h2, rfl, h3⟩
    | succ j =>
      obtain ⟨di', ty', v', b', e1, e2, e3⟩ := hr j (by simpa using hj)
      exact ⟨di', ty', v', b', by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2, e3⟩

theorem lookup_nodup : ∀ {o : List (String × X × X)} {n : String} {p : X × X}, (o.map (·.1)).Nodup → (n, p) ∈ o →
    o.lookup n = some p
  | [], _, _, _, h => by simp at h
  | (m, q) :: o, n, p, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with h1 | h1
    · cases h1; simp
    · have hne : n ≠ m := fun he => hnd.1 (by rw [← he]; exact List.mem_map.mpr ⟨(n, p), h1, rfl⟩)
      have hb : (n == m) = false := by simpa using hne
      simp [List.lookup, hb, lookup_nodup hnd.2 h1]

theorem res_reserved : ∀ n ∈ resNames, reserved n = true := by
  intro n hn
  simp only [resNames, ExprSpec.binNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [reserved]
theorem prim_reserved : ∀ n ∈ primNames, reserved n = true := by
  intro n hn
  simp only [primNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [reserved]

theorem reserved_res {n : String} (h : reserved n = false) : n ∉ resNames := fun hn => by
  rw [res_reserved n hn] at h; cases h

theorem reserved_prim {n : String} (h : reserved n = false) : VType.primSig n = none := by
  rcases hp : VType.primSig n with _ | p
  · rfl
  · rw [prim_reserved n (primSig_names hp)] at h; cases h

theorem fuel_all {o : List (String × X × X)} {P : Nat → String × X × X → Prop}
    (h : ∀ e ∈ o, ∃ k, ∀ k', k ≤ k' → P k' e) : ∃ k, ∀ k', k ≤ k' → ∀ e ∈ o, P k' e := by
  induction o with
  | nil => exact ⟨0, fun _ _ e he => by simp at he⟩
  | cons e o ih =>
    obtain ⟨k1, h1⟩ := h e List.mem_cons_self
    obtain ⟨k2, h2⟩ := ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    refine ⟨max k1 k2, fun k' hk e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1 k' (by omega)
    · exact h2 k' (by omega) e' he'

/-- **GenOkF's syntactic half for an emitted table** -/
theorem progOk_emitAll {ds : List DefI} {as : List DefA} {st : Sd} {o : List (String × X × X)} (hw : WD ds)
    (he : emitAll ds 0 as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) (hmain : sigOf o "m" = some ([.ls], .ls)) :
    ∃ kf, Gen.progOkB kf o = true ∧ GenMain.sigFlatB o = true := by
  obtain ⟨hol, hspec⟩ := emitAll_spec he
  -- every header's signature is in the table
  have hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d →
      nameS d.name ∉ resNames ∧ sigOf o (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res) := by
    intro i d hi
    have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨di, ty, v, b, e1, e2, e3⟩ := hspec i hil
    simp only [Nat.zero_add] at e1
    rw [hi] at e1; cases e1
    have hm : (nameS d.name, ty, v) ∈ o := List.mem_of_getElem? e2
    refine ⟨reserved_res (hres _ hm), ?_⟩
    simp [sigOf, lookup_nodup hnd hm, emitDef_ty e3, sigTy_def (hw _ (List.mem_of_getElem? hi))]
  have hP : ∀ n, VType.primSig n ≠ none → sigOf o n = none := by
    intro n hn
    rcases hl : o.lookup n with _ | ⟨ty, v⟩
    · simp [sigOf, hl]
    · exact absurd (reserved_prim (hres _ (lookup_mem hl))) hn
  have hent : ∀ e ∈ o, ∃ k, ∀ k', k ≤ k' → Gen.entryOkB (sigOf o) k' e = true := by
    intro e hm
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
    obtain ⟨di, ty, v, b, e1, e2, e3⟩ := hspec j (by omega)
    simp only [Nat.zero_add] at e1
    rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
    exact emitDef_ok (hw _ (List.mem_of_getElem? e1)) hD (hD j di e1) hP e3
  obtain ⟨K, hK⟩ := fuel_all hent
  have hmn : "m" ∉ resNames := by decide
  have hx : XOK (sigOf o) [.ls] (ExprSpec.apps (.c "m" []) [.bv 0]) .ls :=
    call_ok hmn (.inl hmain) (XL_cons (bv_ok _ rfl) (XL_nil _ _))
  obtain ⟨⟨k0, hk0⟩, -, -⟩ := hx
  refine ⟨max K k0, ?_, ?_⟩
  · simp only [Gen.progOkB, Bool.and_eq_true]
    refine ⟨⟨⟨List.all_eq_true.mpr fun e hm => hK _ (by omega) e hm,
      List.all_eq_true.mpr fun e hm => by simp [reserved_prim (hres e hm)]⟩, List.all_eq_true.mpr fun n hn => ?_⟩, ?_⟩
    · rcases hl : o.lookup n with _ | p
      · rfl
      · exact absurd hn (reserved_res (hres _ (lookup_mem hl)))
    · have : Bridge.Real.NanoTiny.mainX = ExprSpec.apps (.c "m" []) [.bv 0] := rfl
      rw [this, hk0 _ (by omega)]; rfl
  · simp only [GenMain.sigFlatB, List.all_eq_true]
    intro e _
    split <;> simp [flatSh_all]
theorem pDefs_len (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) {ds : List DefI} {as : List DefA},
    pDefs fuel f defs ts = some (ds, as) → ds.length = defs.length + as.length
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | _ + 1, defs, [], ds, as, h => by simp [pDefs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    rcases h1 : pDef fuel defs (t :: ts) with _ | ⟨di, da, r⟩ <;> rw [h1] at h <;> simp only [Option.bind] at h
    · cases h
    rcases h2 : pDefs fuel f (defs ++ [di]) r with _ | ⟨ds', as'⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    have := pDefs_len fuel f _ _ h2
    simp at this ⊢; omega

/-- **inversion of `emitXs`**: all intermediate results and checks -/
theorem emitXs_inv {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ (t0 ts : List UInt64) (toks : List Tok) (ds : List DefI) (as : List DefA),
      lexN src = some t0 ∧ DsSpec.ds t0 = some ts ∧ tokens ts = some toks ∧
      (∃ ds0, pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds0, as) ∧ ds = ds0.map DefI.words) ∧ NumSpec.numOkP as = true ∧
      emitAll ds 0 as (sideLets toks, sideNils toks) = some o ∧
      (o.map (·.1)).Nodup ∧ (∀ e ∈ o, reserved e.1 = false) ∧ ds.length = as.length ∧
      ∃ dm, ds[as.length - 1]? = some dm ∧ dm.name = [109] ∧ dm.params = [.inp] ∧ dm.res = .ls := by
  unfold emitXs at h
  rcases h1 : lexN src with _ | ws <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h0 : DsSpec.ds ws with _ | ts <;> rw [h0] at h <;> simp only at h
  · cases h
  rcases h2 : tokens ts with _ | toks <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with _ | ⟨ds, as⟩ <;> rw [hpd] at h <;>
    simp only at h
  · cases h
  have hlen0 : ds.length = as.length := by simpa using pDefs_len _ _ _ _ hpd
  have hpd' := hpd
  generalize hds : ds.map DefI.words = dw at h
  have hm : ∃ dl, dw.getLast? = some dl ∧ isMain dl = true := by
    cases hl : dw.getLast? with
    | none => simp [hl] at h; cases h
    | some dl =>
      cases hmd : isMain dl
      · simp [hl, hmd] at h; cases h
      · exact ⟨dl, rfl, hmd⟩
  obtain ⟨dl, hl, hmd⟩ := hm
  simp only [hl, hmd] at h
  by_cases hn : NumSpec.numOkP as = true
  · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rcases he : emitAll dw 0 as (sideLets toks, sideNils toks) with _ | o' <;>
      rw [he] at h <;> simp only at h
    · cases h
    rw [ite_eq_left trivial] at h
    have hthrow : ∀ {α : Type} (m : String) (k : Unit → Except String α) (r : α), (throw m >>= k) ≠ Except.ok r :=
      fun _ _ _ e => by cases e
    by_cases hnm : ((o'.map (·.1)).eraseDups.length ≠ (o'.map (·.1)).length ∨ (o'.map (·.1)).any reserved = true)
    · rw [ite_eq_left hnm] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_right hnm] at h
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
    obtain ⟨hdup, hres⟩ := hnm
    by_cases hfn : namesB o' = true
    rotate_left
    · rw [ite_eq_right hfn] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hfn] at h
    by_cases hsig : (Option.map (fun d => (d.name, d.params, d.res)) dw[as.length - 1]? == some ([109], [Ps.inp], Sh.ls)) = true
    rotate_left
    · rw [ite_eq_right hsig] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hsig] at h
    by_cases hdd : (o'.all fun e => ddAllB e.2.2) = true
    rotate_left
    · rw [ite_eq_right hdd] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hdd] at h
    by_cases hly : LaySpec.layOk src = true
    rotate_left
    · rw [ite_eq_right hly] at h; exact absurd h (hthrow _ _ _)
    rw [ite_eq_left hly] at h
    have ho : o' = o := by cases h; rfl
    subst ho
    have hnd : (o'.map (·.1)).Nodup := nodup_of_eraseDups _ _ (Nat.le_refl _) hdup
    have hlen : dw.length = as.length := by rw [← hds, List.length_map]; exact hlen0
    refine ⟨ws, ts, toks, dw, as, by first | rfl | assumption, by first | rfl | assumption, by first | rfl | assumption, ⟨ds, hpd, hds.symm⟩, hn, he, hnd, ?_, hlen, ?_⟩
    · intro e hm
      simp only [List.any_eq_false] at hres
      simpa using hres e.1 (List.mem_map.mpr ⟨e, hm, rfl⟩)
    · cases hd : dw[as.length - 1]? with
      | none => simp [hd] at hsig
      | some d =>
        simp only [hd, Option.map_some, beq_iff_eq, Option.some.injEq, Prod.mk.injEq] at hsig
        exact ⟨d, rfl, hsig.1, hsig.2.1, hsig.2.2⟩
  · simp only [hn, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h

/-- **GenOkF's syntactic half for every program the front end accepts**: if `emitXs` accepts a source (lexes, parses,
passes NumSpec, emits, distinct non-reserved names) and its table has `m : List UInt8 → List UInt8`, then some fuel `kf`
makes `progOkB kf o` (every def's `xsh` and `bodyOkB`, no primitive or reserved names, main's `xsh`) and `sigFlatB o` true. -/
theorem progOk_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hmain : sigOf o "m" = some ([.ls], .ls)) : ∃ kf, Gen.progOkB kf o = true ∧ GenMain.sigFlatB o = true := by
  obtain ⟨t0, ts, toks, ds, as, h1, h0, h2, ⟨ds0, hpd, rfl⟩, hn, he, hnd, hres, hlen, hmn⟩ := emitXs_inv h
  exact progOk_emitAll (WD_words _) he hlen hnd hres hmain

/-- a header's signature is in the emitted table -/
theorem sigOf_hdr {ds : List DefI} {as : List DefA} {st : Sd} {o : List (String × X × X)} (hw : WD ds)
    (he : emitAll ds 0 as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    {i : Nat} {d : DefI} (hi : ds[i]? = some d) : sigOf o (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res) := by
  obtain ⟨-, hspec⟩ := emitAll_spec he
  have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨di, ty, v, b, e1, e2, e3⟩ := hspec i hil
  simp only [Nat.zero_add] at e1
  rw [hi] at e1; cases e1
  simp [sigOf, lookup_nodup hnd (List.mem_of_getElem? e2), emitDef_ty e3, sigTy_def (hw _ (List.mem_of_getElem? hi))]

end

theorem getElem?_name_ne {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) {i j : Nat} {a b : String × X × X}
    (hij : i < j) (hi : o[i]? = some a) (hj : o[j]? = some b) : a.1 ≠ b.1 := by
  intro heq
  have hlen := (List.getElem?_eq_some_iff.mp hi).1
  have := hnd.eq_of_getElem?_eq (i := i) (j := j) (by simpa using hlen) (by simp [List.getElem?_map, hi, hj, heq])
  omega

end Bridge.Gen.XshProg
