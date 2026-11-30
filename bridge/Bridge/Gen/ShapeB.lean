/- Bridge.Gen.ShapeB (GEN-FACTS): every def `emitXs` accepts has the emitter's shape (`shapeB`, ALT-A's per-def
Bool, copied verbatim here so that `Close.shapeB e = ShapeB.shapeB e` is `rfl` once both are merged):
`ty = ∀ shTy ps, shTy res`, `val = λ shTy ps, b`, and a fuel loop's head is `Nat.casesOn.{1} (λ _. shTy res) …`. -/
import Bridge.Gen.XshProg
import Bridge.Gen.ProgAll
import Bridge.Close.Rename

namespace Bridge.Gen.ShapeB
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- a fuel loop's head is the emitter's: `Nat.casesOn.{1} (λ _. res) …` -/
def loopHeadB (res : Sh) : X → Bool
  | .app (.app (.app (.app (.c "Nat.casesOn" ls) (.lam _ Rt)) (.bv _)) _) (.lam _ _) => ls == [1] && Rt == shTy res
  | .app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv _)) _) (.lam _ _) => false
  | _ => true

/-- an emitted def has the emitter's shape: `ty = ∀ shTy ps, shTy res`, `val = λ shTy ps, b` -/
def shapeB (e : String × X × X) : Bool :=
  match sigTy e.2.1 with
  | some (ps, res) => e.2.1 == Gen.genDef.piX' (ps.map shTy) (shTy res) &&
      match strip ps.length e.2.2 with
      | some b => e.2.2 == Gen.genDef.lamX' (ps.map shTy) b && loopHeadB res b
      | none => true
  | none => true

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
  | t :: ts => strip_lamX' b ts

/-- a body without `Nat.casesOn` passes the loop-head check -/
theorem loopHeadB_of_noNC (res : Sh) {b : X} (h : noNC b = true) : loopHeadB res b = true := by
  unfold loopHeadB
  split
  · simp [noNC, outside] at h
  · simp [noNC, outside] at h
  · rfl

/-- the emitter's def form: telescopes over shapes, and a body without `Nat.casesOn` or a literal fuel-loop head -/
def Form (e : String × X × X) : Prop :=
  ∃ (ps : List Sh) (res : Sh) (b : X), e.2.1 = Gen.genDef.piX' (ps.map shTy) (shTy res) ∧
    e.2.2 = Gen.genDef.lamX' (ps.map shTy) b ∧
    (noNC b = true ∨ ∃ M i z T s, b = .app (.app (.app (.app (.c "Nat.casesOn" [1]) (.lam M (shTy res))) (.bv i)) z) (.lam T s))

theorem sigTy_piX' (res : Sh) (ps : List Sh) : sigTy (Gen.genDef.piX' (ps.map shTy) (shTy res)) = some (ps, res) := by
  have := sigTy_piX res (ps.map Ps.sh)
  simpa [piX_eq, List.map_map, Function.comp_def, psSh] using this

theorem shapeB_of_Form {e : String × X × X} (h : Form e) : shapeB e = true := by
  obtain ⟨n, ty, v⟩ := e
  obtain ⟨ps, res, b, rfl, rfl, hb⟩ := h
  have hl : loopHeadB res b = true := by
    rcases hb with hb | ⟨M, i, z, T, s, rfl⟩
    · exact loopHeadB_of_noNC _ hb
    · simp [loopHeadB]
  have := strip_lamX' b (ps.map shTy)
  rw [List.length_map] at this
  unfold shapeB
  simp [sigTy_piX', this, hl]

variable {sig : String → Option (List Sh × Sh)}

/-- one def -/
theorem emitDef_shapeB {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X} (n : String)
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some (d.params.map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some (di.params.map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds nat di b = some (ty, v)) : Form (n, ty, v) := by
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
  split at h
  · -- fuel loop: the head is literally `Nat.casesOn.{1} (λ Nat. shTy res) (bv _) zx (λ Nat. sx)`
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (binders 0 di.params []) (some di.res) _ with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) _ with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [piX_eq, lamX_eq]
      exact ⟨_, _, _, rfl, rfl, .inr ⟨_, _, _, _, _, rfl⟩⟩
    · cases h
  · -- a plain body: `noNC` from `emit_ok`
    simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, nb, -⟩ := (emit_ok H b _ _ _ _ hb).1
      rw [piX_eq, lamX_eq]
      exact ⟨_, _, _, rfl, rfl, .inl nb⟩
    · cases h

/-- the table (the signature hypotheses as in `progOk_emitAllL`, without the main) -/
theorem emitAllL_shapeB {ds : List DefI} {ns : List (List Nat)} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (he : emitAllL ds 0 ns as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) : ∀ e ∈ o, Form e := by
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
  intro e hm
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hspec j (by omega)
  simp only [Nat.zero_add] at e1
  rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
  exact emitDef_shapeB _ hD (hD j di e1) hP e3

/-- **`shapeB` for every program the front end accepts** -/
theorem emitXs_form {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ o, Form e := by
  obtain ⟨_, _, _, ds, as, _, _, _, _, _, he, hnd, hres, hlen, _⟩ := emitXs_inv h
  exact emitAllL_shapeB he hlen hnd hres

theorem emitXs_shapeB {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    o.all shapeB = true :=
  List.all_eq_true.mpr fun e he => shapeB_of_Form (emitXs_form h e he)

/-! ## through the renaming (`ProgCkN` checks `ProgCk` on `renameProg o`) -/

section ren
open Bridge.Close (renX renN renDom renameProg strip_renX)
variable {D : List String} (hD : ∀ n ∈ D, reserved n = false)
include hD

theorem renN_fix {n : String} (hn : reserved n = true) : renN D n = n := by
  have : n ∉ D := fun h => by have := hD n h; rw [hn] at this; cases this
  simp [Bridge.Close.renN, this]

theorem renX_c {n : String} {ls : List Nat} (hn : reserved n = true) : renX D (.c n ls) = .c n ls := by
  simp [renX, renN_fix hD hn]

theorem renX_shTy : ∀ s : Sh, renX D (shTy s) = shTy s
  | .uw => renX_c hD (by decide)
  | .nt => renX_c hD (by decide)
  | .bf => renX_c hD (by decide)
  | .ls => by simp [shTy, renX, renN_fix hD (n := "List") (by decide), renN_fix hD (n := "UInt8") (by decide)]
  | .p a b => by
    simp [shTy, ExprSpec.apps, renX, renN_fix hD (n := "Prod") (by decide), renX_shTy a, renX_shTy b]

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

omit hD in
theorem renN_casesOn {n : String} (h : renN D n = "Nat.casesOn") : n = "Nat.casesOn" := by
  unfold renN at h
  split at h
  · exfalso
    have := congrArg (fun t : String => t.toList.head?) h
    simp at this
  · exact h

theorem noNC_renX : ∀ x : X, noNC x = true → noNC (renX D x) = true
  | .c n _, h => by
    simp only [noNC, renX, outside, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h ⊢
    exact fun e => h (renN_casesOn (D := D) e)
  | .app f a, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX f h.1, noNC_renX a h.2⟩
  | .lam t b, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX t h.1, noNC_renX b h.2⟩
  | .pi t b, h => by simp only [noNC, renX, Bool.and_eq_true] at h ⊢; exact ⟨noNC_renX t h.1, noNC_renX b h.2⟩
  | .lt _ t v b, h => by
    simp only [noNC, renX, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noNC_renX t h.1.1, noNC_renX v h.1.2⟩, noNC_renX b h.2⟩
  | .bv _, _ | .nat _, _ => rfl

theorem Form_ren {e : String × X × X} (h : Form e) : Form (renN D e.1, renX D e.2.1, renX D e.2.2) := by
  obtain ⟨n, ty, v⟩ := e
  obtain ⟨ps, res, b, rfl, rfl, hb⟩ := h
  refine ⟨ps, res, renX D b, by simp [renX_piX' hD, renX_shTy hD], renX_lamX' hD b ps, ?_⟩
  rcases hb with hb | ⟨M, i, z, T, s, rfl⟩
  · exact .inl (noNC_renX hD b hb)
  · refine .inr ⟨renX D M, i, renX D z, renX D T, renX D s, ?_⟩
    simp [renX, renX_shTy hD, renN_fix hD (n := "Nat.casesOn") (by decide)]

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
