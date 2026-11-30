/- Bridge.Close.LoopArms: a fuel loop's arms are annotated, on the renamed program. -/
import Bridge.Gen.AnnRen
import Bridge.Gen.ShapeB

set_option linter.unusedVariables false

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Gen.XshOk Bridge.Gen.XshProg Bridge.Gen.Ann Bridge.Gen.RenProg Bridge.Gen.AnnRen

/-- a fuel loop's arms are annotated -/
def LoopArms (sig : String → Option (List Sh × Sh)) (k : Nat) (e : String × X × X) : Prop :=
  ∀ ps res ls Mo fi z T0 s, sigTy e.2.1 = some (ps, res) →
    strip ps.length e.2.2 = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) →
    annOk sig k ps.reverse z = true ∧ annOk sig k (.nt :: ps.reverse) s = true

section
variable {sig : String → Option (List Sh × Sh)}

theorem emitDef_loopArms {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X}
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some (d.params.map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some (di.params.map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds nat di b = some (ty, v)) :
    ∃ k, ∀ k', k ≤ k' → LoopArms sig k' (nameS di.name, ty, v) := by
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
      refine ⟨max kz ks, fun k' hk ps res ls Mo fi z' T0 s' h1 h2 => ?_⟩
      simp only [sigTy_piX, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [List.length_map, strip_lamX, Option.some.injEq] at h2
      simp only [ExprSpec.apps, List.foldl, X.app.injEq, X.lam.injEq, X.c.injEq, X.bv.injEq] at h2
      obtain ⟨⟨⟨⟨-, -⟩, -⟩, rfl⟩, -, rfl⟩ := h2
      exact ⟨hkz k' (by omega), hks k' (by omega)⟩
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨-, nb, -⟩ := (emit_ok H b _ _ _ _ hb).1
      refine ⟨0, fun k' _ ps res ls Mo fi z' T0 s' h1 h2 => ?_⟩
      simp only [sigTy_piX, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp only [List.length_map, strip_lamX, Option.some.injEq] at h2
      subst h2
      simp [noNC, outside] at nb
    · cases h

theorem loopArms_table {ds : List DefI} {ns : List (List Nat)} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (he : emitAllL ds 0 ns as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) :
    ∃ k, ∀ k', k ≤ k' → ∀ e ∈ o, LoopArms (sigOf o) k' e := by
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
  have hent : ∀ e ∈ o, ∃ k, ∀ k', k ≤ k' → LoopArms (sigOf o) k' e := by
    intro e hm
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
    obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hspec j (by omega)
    simp only [Nat.zero_add] at e1
    rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
    exact emitDef_loopArms hD (hD j di e1) hP e3
  exact fuel_all hent

theorem emitXs_loopArms {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ k, ∀ kf, k ≤ kf → ∀ e ∈ o, LoopArms (sigOf o) kf e := by
  obtain ⟨t0, ts, toks, ds, as, h1, h0, h2, hpd, hn, he, hnd, hres, hlen, hmn⟩ := emitXs_inv h
  exact loopArms_table he hlen hnd hres

/-- `renX` of a loop head is a loop head with renamed parts -/
theorem renX_loop {D : List String} {b : X} {ls : List Nat} {Mo : X} {fi : Nat} {z : X} {T0 s : X}
    (h : renX D b = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) :
    ∃ Mo0 z0 T00 s0, b = .app (.app (.app (.app (.c "Nat.casesOn" ls) Mo0) (.bv fi)) z0) (.lam T00 s0) ∧
      z = renX D z0 ∧ s = renX D s0 := by
  rcases b with _ | _ | ⟨f1, v0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases v0 with _ | _ | _ | ⟨T00, s0⟩ | _ | _ | _ <;> simp [renX] at h
  rcases f1 with _ | _ | ⟨f2, z0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f2 with _ | _ | ⟨f3, fv⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases fv with _ | _ | _ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f3 with _ | _ | ⟨f4, Mo0⟩ | _ | _ | _ | _ <;> simp [renX] at h
  rcases f4 with _ | _ | _ | _ | _ | _ | _ <;> simp [renX] at h
  rename_i n ls0
  obtain ⟨⟨⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain rfl := Bridge.Gen.ShapeB.renN_casesOn h1
  subst h4
  exact ⟨Mo0, z0, T00, s0, rfl, h5.symm, h6.2.symm⟩
end

theorem emitXs_loopArms_ann {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ k0, ∀ kf, k0 ≤ kf → ∀ e ∈ renameProg o, ∀ ps res ls Mo fi z T0 s, sigTy e.2.1 = some (ps, res) →
      strip ps.length e.2.2 = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s)) →
      annOk (sigOf (renameProg o)) kf ps.reverse z = true ∧
        annOk (sigOf (renameProg o)) kf (.nt :: ps.reverse) s = true := by
  obtain ⟨-, hres⟩ := Bridge.Gen.ProgAll.emitXs_names h
  have hB : ∀ e ∈ o, e.1 ≠ "instDecidableEqBool" := fun e he hn => by
    have := hres e he; rw [hn] at this; exact absurd this (by decide)
  obtain ⟨k, hk⟩ := emitXs_loopArms h
  refine ⟨k, fun kf hkf e he ps res ls Mo fi z T0 s h1 h2 => ?_⟩
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  obtain ⟨n0, ty0, v0⟩ := e0
  obtain ⟨ps0, res0, b0, rfl, rfl, -⟩ := Bridge.Gen.ShapeB.emitXs_form h _ he0
  simp only at h1 h2
  have hq := Bridge.Gen.ShapeB.sigTy_piX' res0 ps0
  have hq' := sigTy_ren (hD_of hres) _ _ hq
  rw [h1] at hq'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq')
  rw [Bridge.Close.strip_renX] at h2
  obtain ⟨b1, hb1, hb2⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨Mo0, z0, T00, s0, rfl, rfl, rfl⟩ := renX_loop hb2
  obtain ⟨a1, a2⟩ := hk kf hkf _ he0 ps res ls Mo0 fi z0 T00 s0 hq hb1
  exact ⟨annOk_ren (hD_of hres) (fun hm => by
      obtain ⟨e, he, h1⟩ := List.mem_map.1 (List.mem_filter.1 hm).1
      exact hB e he h1) (fun n p hs => sigOf_ren hres hs) (fun n hp hs => prim_ren hres hp hs) _ _ _ a1,
    annOk_ren (hD_of hres) (fun hm => by
      obtain ⟨e, he, h1⟩ := List.mem_map.1 (List.mem_filter.1 hm).1
      exact hB e he h1) (fun n p hs => sigOf_ren hres hs) (fun n hp hs => prim_ren hres hp hs) _ _ _ a2⟩

end Bridge.Close
