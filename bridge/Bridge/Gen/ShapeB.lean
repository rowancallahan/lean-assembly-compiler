/- Bridge.Gen.ShapeB (GEN-FACTS): every def `emitXs` accepts has the emitter's shape (`shapeB`, ALT-A's per-def
Bool; `Close/Gen.lean` has its own copy `Close.shapeB`, and no lemma relates the two):
`ty = ∀ shTy ps, shTy res`, `val = λ shTy ps, b`, and a fuel loop's head is `Nat.casesOn.{1} (λ _. shTy res) …`. -/
import Bridge.Gen.XshProg
import Bridge.Gen.ProgAll
import Bridge.Close.Gen
import Bridge.Common.Ren

namespace Bridge.Gen.ShapeB
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg
open Bridge.Close (loopHeadB shapeB)

theorem piX_eq (r : X) : ∀ ps : List Ps, piX ps r = Gen.genDef.piX' ((ps.map psSh).map shTy) r
  | [] => rfl
  | p :: ps => by
    show X.pi _ (piX ps r) = X.pi _ (Gen.genDef.piX' _ r)
    rw [piX_eq r ps]

theorem lamX_eq (b : X) : ∀ ps : List Ps, lamX ps b = Gen.genDef.lamX' ((ps.map psSh).map shTy) b
  | [] => rfl
  | p :: ps => by
    show X.lam _ (lamX ps b) = X.lam _ (Gen.genDef.lamX' _ b)
    rw [lamX_eq b ps]

theorem strip_lamX' (b : X) : ∀ ts : List X, strip ts.length (Gen.genDef.lamX' ts b) = some b
  | [] => rfl
  | _ :: ts => strip_lamX' b ts

/-- a body without `Nat.casesOn` passes the loop-head check -/
theorem loopHeadB_of_noNC (res : Sh) {b : X} (h : noNC b = true) : loopHeadB res b = true := by
  unfold loopHeadB
  split
  · simp [noNC, outside] at h
  · simp [noNC, outside] at h
  · rfl

/-- the emitter's def form: telescopes over shapes, and a body without `Nat.casesOn` or a literal fuel-loop head -/
def Form (e : String × X × X) : Prop :=
  ∃ (ps : List Sh) (res : Sh) (b : X), (ps.map wSh = ps ∧ wSh res = res) ∧ e.2.1 = Gen.genDef.piX' (ps.map shTy) (shTy res) ∧
    e.2.2 = Gen.genDef.lamX' (ps.map shTy) b ∧
    (noNC b = true ∨ ∃ M i z T s, b = .app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M (shTy res))) (.bv i)) z) (.lam T s))

theorem sigTy_piX' (res : Sh) (ps : List Sh) (h : ps.map wSh = ps ∧ wSh res = res) : sigTy (Gen.genDef.piX' (ps.map shTy) (shTy res)) = some (ps, res) := by
  have := sigTy_piX res (ps.map Ps.sh)
  have h1 : ps.map (fun p => wSh p) = ps := h.1
  simpa [piX_eq, List.map_map, Function.comp_def, psSh, h1, h.2] using this

theorem shapeB_of_Form {e : String × X × X} (h : Form e) : shapeB e = true := by
  obtain ⟨n, ty, v⟩ := e
  obtain ⟨ps, res, b, hcl, rfl, rfl, hb⟩ := h
  have hl : loopHeadB res b = true := by
    rcases hb with hb | ⟨M, i, z, T, s, rfl⟩
    · exact loopHeadB_of_noNC _ hb
    · simp [loopHeadB]
  have := strip_lamX' b (ps.map shTy)
  rw [List.length_map] at this
  unfold shapeB
  simp [sigTy_piX' _ _ hcl, this, hl]

variable {sig : String → Option (List Sh × Sh)}

/-- a header without bytes, as shapes -/
theorem clean_mv {d : DefI} (h : WDef d) : ((mv d.cj d.params).map psSh).map wSh = (mv d.cj d.params).map psSh ∧ wSh d.res = d.res := by
  have := sigTy_piX d.res (mv d.cj d.params)
  rw [sigTy_def h] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact ⟨by rw [List.map_map]; exact this.1.symm, h.2⟩

/-- one def -/
theorem emitDef_shapeB {ds : List DefI} {di : DefI} {b : Na} {ty v : X} (n : String)
    (hcl : WDef di)
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some ((mv di.cj di.params).map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds di b = some (ty, v)) : Form (n, ty, v) := by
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
  split at h
  · -- fuel loop: the head is literally `Nat.casesOn.{1} (λ Nat. shTy res) (bv _) zx (λ Nat. sx)`
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) _ with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) _ with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [piX_eq, lamX_eq]
      exact ⟨_, _, _, clean_mv hcl, rfl, rfl, .inr ⟨_, _, _, _, _, rfl⟩⟩
    · cases h
  · -- a plain body: `noNC` from `emit_ok`
    simp only [bind, Option.bind] at h
    rcases hb : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, nb, -⟩ := (emit_ok H b _ _ _ _ hb).1
      rw [piX_eq, lamX_eq]
      exact ⟨_, _, _, clean_mv hcl, rfl, rfl, .inl nb⟩
    · cases h

/-- the table (the signature hypotheses as in `progOk_emitAll`, without the main) -/
theorem emitAll_shapeB {ds : List DefI} {as : List DefA} {st : Sd} {o : List (String × X × X)} (hw : WD ds)
    (he : emitAll ds 0 as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) : ∀ e ∈ o, Form e := by
  obtain ⟨hol, hspec⟩ := emitAll_spec he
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
  intro e hm
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  obtain ⟨di, ty, v, b, e1, e2, e3⟩ := hspec j (by omega)
  simp only [Nat.zero_add] at e1
  rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
  exact emitDef_shapeB _ (hw _ (List.mem_of_getElem? e1)) hD (hD j di e1) hP e3

/-- **`shapeB` for every program the front end accepts** -/
theorem emitXs_form {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ o, Form e := by
  obtain ⟨_, _, _, ds, as, _, _, _, ⟨_, _, rfl⟩, _, he, hnd, hres, hlen, _⟩ := emitXs_inv h
  exact emitAll_shapeB (WD_words _) he hlen hnd hres

/-! ## through the renaming (`ProgCkN` checks `ProgCk` on `renameProg o`) -/

section ren
open Bridge.Close (renX renN renDom renameProg renN_res renX_c renX_shTy renN_casesOn noNC_renX renDom_res renN_head renN_pc renN_ite strip_renX)
variable {D : List String} (hD : ∀ n ∈ D, reserved n = false)
include hD

theorem renX_piX' (r : X) : ∀ ss : List Sh,
    renX D (Gen.genDef.piX' (ss.map shTy) r) = Gen.genDef.piX' (ss.map shTy) (renX D r)
  | [] => rfl
  | s :: ss => by
    show X.pi (renX D (shTy s)) (renX D (Gen.genDef.piX' _ r)) = X.pi _ _
    rw [renX_shTy hD, renX_piX' r ss]; rfl

theorem renX_lamX' (b : X) : ∀ ss : List Sh,
    renX D (Gen.genDef.lamX' (ss.map shTy) b) = Gen.genDef.lamX' (ss.map shTy) (renX D b)
  | [] => rfl
  | s :: ss => by
    show X.lam (renX D (shTy s)) (renX D (Gen.genDef.lamX' _ b)) = X.lam _ _
    rw [renX_shTy hD, renX_lamX' b ss]; rfl

theorem Form_ren {e : String × X × X} (h : Form e) : Form (renN D e.1, renX D e.2.1, renX D e.2.2) := by
  obtain ⟨n, ty, v⟩ := e
  obtain ⟨ps, res, b, hcl, rfl, rfl, hb⟩ := h
  refine ⟨ps, res, renX D b, hcl, by simp [renX_piX' hD, renX_shTy hD], renX_lamX' hD b ps, ?_⟩
  rcases hb with hb | ⟨M, i, z, T, s, rfl⟩
  · exact .inl (noNC_renX b hb)
  · refine .inr ⟨renX D M, i, renX D z, renX D T, renX D s, ?_⟩
    simp [renX, renX_shTy hD, renN_res hD (n := "Nat.casesOn") (by decide)]

end ren

/-- **`shapeB` on the renamed program** (what `ProgCkN` runs `ProgCk` on), for every `emitXs`-accepted program -/
theorem emitXs_shapeB_ren {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    (Bridge.Close.renameProg o).all shapeB = true := by
  obtain ⟨-, hres⟩ := ProgAll.emitXs_names h
  have hD : ∀ n ∈ Bridge.Close.renDom o, reserved n = false := fun n hn => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hn).1
    exact hres e he
  refine List.all_eq_true.mpr fun e he => ?_
  obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 he
  exact shapeB_of_Form (Form_ren hD (emitXs_form h e0 h0))

end Bridge.Gen.ShapeB
