/- Bridge.Gen.ShapeB (GEN-FACTS): every def `emitXs` accepts has the emitter's shape (`shapeB`, ALT-A's per-def
Bool, copied verbatim here so that `Close.shapeB e = ShapeB.shapeB e` is `rfl` once both are merged):
`ty = ∀ shTy ps, shTy res`, `val = λ shTy ps, b`, and a fuel loop's head is `Nat.casesOn.{1} (λ _. shTy res) …`. -/
import Bridge.Gen.XshProg
import Bridge.Gen.ProgAll

namespace Bridge.Gen.ShapeB
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- a fuel loop's head is the emitter's: `Nat.casesOn.{1} (λ _. res) …` -/
def loopHeadB (res : Sh) : X → Bool
  | .app (.app (.app (.app (.c "Nat.casesOn" ls) (.lam _ R)) (.bv _)) _) (.lam _ _) => ls == [1] && R == shTy res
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

theorem shapeB_of {n : String} {ps : List Sh} {res : Sh} {b : X}
    (hl : loopHeadB res b = true) :
    shapeB (n, Gen.genDef.piX' (ps.map shTy) (shTy res), Gen.genDef.lamX' (ps.map shTy) b) = true := by
  have hs : sigTy (Gen.genDef.piX' (ps.map shTy) (shTy res)) = some (ps, res) := by
    have := sigTy_piX res (ps.map Ps.sh)
    rwa [piX_eq, List.map_map, List.map_map, show psSh ∘ Ps.sh = id from rfl, List.map_id,
      show (ps.map Ps.sh).map psSh = ps by simp [List.map_map]] at this
  unfold shapeB
  simp only [hs]
  have := strip_lamX' b (ps.map shTy)
  rw [List.length_map] at this
  simp [this, hl]

variable {sig : String → Option (List Sh × Sh)}

/-- one def -/
theorem emitDef_shapeB {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X} (n : String)
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some (d.params.map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some (di.params.map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds nat di b = some (ty, v)) : shapeB (n, ty, v) = true := by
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
      exact shapeB_of (by simp [loopHeadB, ExprSpec.apps])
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
      exact shapeB_of (loopHeadB_of_noNC _ nb)
    · cases h

/-- the table (the signature hypotheses as in `progOk_emitAllL`, without the main) -/
theorem emitAllL_shapeB {ds : List DefI} {ns : List (List Nat)} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (he : emitAllL ds 0 ns as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) : o.all shapeB = true := by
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
  refine List.all_eq_true.mpr fun e hm => ?_
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hspec j (by omega)
  simp only [Nat.zero_add] at e1
  rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
  exact emitDef_shapeB _ hD (hD j di e1) hP e3

/-- **`shapeB` for every program the front end accepts** -/
theorem emitXs_shapeB {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    o.all shapeB = true := by
  obtain ⟨-, -, -, ds, as, -, -, -, -, -, he, hnd, hres, hlen, -⟩ := emitXs_inv h
  exact emitAllL_shapeB he hlen hnd hres

end Bridge.Gen.ShapeB
