/- Bridge.Gen.XshProg: GenOkF's syntactic half for every program the front end accepts (EXPR.md §10):
`emitXs src = .ok o` (and `o`'s `m : List UInt8 → List UInt8`) ⇒ `∃ kf, progOkB kf o ∧ sigFlatB o`. From
`XshOk.emit_ok` per def (`emitDef_ok`: plain bodies and fuel loops), the def table's signatures (`emitAllL`), and
`emitXs`'s name checks (distinct, not `reserved`). -/
import Bridge.Gen.XshOk
import Bridge.Gen.Frag
import Nano.Expr.Correct

namespace Bridge.Gen.XshProg
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk
open Bridge.Real.NanoTiny (spine_c)

/-! ## types and binders -/

theorem shOf_shTy : ∀ s : Sh, sigTy.shOf (shTy s) = some s
  | .uw | .nt | .bf | .ls => rfl
  | .p a b => by simp [shTy, ExprSpec.apps, sigTy.shOf, shOf_shTy a, shOf_shTy b]

theorem sigTy_shTy : ∀ s : Sh, sigTy (shTy s) = some ([], s)
  | .uw | .nt | .bf | .ls => rfl
  | .p a b => by simp [shTy, ExprSpec.apps, sigTy, sigTy.shOf, shOf_shTy a, shOf_shTy b]

theorem sigTy_piX (r : Sh) : ∀ ps : List Ps, sigTy (piX ps (shTy r)) = some (ps.map psSh, r)
  | [] => sigTy_shTy r
  | p :: ps => by
    show sigTy (.pi (shTy (psSh p)) (piX ps (shTy r))) = _
    simp [sigTy, shOf_shTy, sigTy_piX r ps]

theorem ctx_binders : ∀ (s : Nat) (ps : List Ps) (bs : Bs), ctx (binders s ps bs) = (ps.map psSh).reverse ++ ctx bs
  | _, [], bs => by simp [binders]
  | s, p :: ps, bs => by rw [binders, ctx_binders]; simp [ctx]

/-! ## one def -/

section
variable {sig : String → Option (List Sh × Sh)}

theorem emitDef_ty {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X}
    (h : emitDef ds nat di b = some (ty, v)) : ty = piX di.params (shTy di.res) := by
  unfold emitDef at h
  dsimp only at h
  generalize ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h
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
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h

/-- **one def**: its table entry passes `entryOkB` from some fuel on -/
theorem emitDef_ok {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X}
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some (d.params.map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some (di.params.map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds nat di b = some (ty, v)) :
    ∃ k, ∀ k', k ≤ k' → Gen.entryOkB sig k' (nameS di.name, ty, v) = true := by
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
  have hres : cx.res = di.res := by subst hcx; rfl
  have hctx : ctx (binders 0 di.params []) = (di.params.map psSh).reverse := by
    rw [ctx_binders]; simp [ctx]
  split at h
  · -- fuel loop
    rename_i z s
    split at h
    · cases h
    rename_i hhead
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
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
      have hctx' : ctx ((0, .fuel) :: binders 0 di.params []) = .nt :: (di.params.map psSh).reverse := by
        show psSh Ps.fuel :: ctx (binders 0 di.params []) = _
        rw [hctx]; rfl
      rw [hctx'] at hks ss'
      obtain ⟨rest, hps⟩ : ∃ rest, di.params = .fuel :: rest := by
        cases hp : di.params with
        | nil => rw [hp] at hhead; simp at hhead
        | cons p rest => rw [hp] at hhead; simp at hhead; subst hhead; exact ⟨rest, rfl⟩
      have hbl : (binders 0 di.params []).length = di.params.length := by simp [binders_len]
      refine ⟨max kz ks + 1, fun k' hk => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
      have e1 := hkz k (by omega); have e2 := hks k (by omega); have e3 := hkz (k + 1) (by omega)
      have e4 := hks (k + 1) (by omega)
      simp only [List.length_reverse, List.length_map, List.length_cons] at sz ss'
      have hlen : (binders 0 di.params []).length - 1 + 1 = di.params.length := by rw [hbl, hps]; simp
      have hh : (di.params.map psSh).head? = some .nt := by rw [hps]; rfl
      simp only [Gen.entryOkB, sigTy_piX, List.length_map, strip_lamX]
      rw [xsh_apps]
      simp only [xshApp, spine_c]
      simp [Gen.bodyOkB, ExprSpec.apps, List.foldl, e1, e2, e3, e4, nz, ns, sz, ss', hlen, hh, noNC, outside]
    · cases h
  · -- a plain body
    simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · rename_i hbs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hbs
      obtain ⟨⟨kb, hkb⟩, nb, sb⟩ := (emit_ok H b _ _ _ _ hb).1
      simp only [Option.getD_some, hctx] at hkb sb
      refine ⟨kb, fun k' hk => ?_⟩
      simp [Gen.entryOkB, sigTy_piX, strip_lamX, Gen.bodyOkB, hkb k' hk, nb]
    · cases h
/-! ## the table -/

theorem emitAllL_spec {ds : List DefI} : ∀ {i : Nat} {ns : List (List Nat)} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAllL ds i ns as st = some o →
    o.length = as.length ∧ ∀ j, j < as.length → ∃ di ty v nat b, ds[i + j]? = some di ∧
      o[j]? = some (nameS di.name, ty, v) ∧ emitDef ds nat di b = some (ty, v)
  | _, _, [], ([], []), o, h => by simp [emitAllL] at h; subst h; simp
  | _, _, [], (_ :: _, _), o, h => by simp [emitAllL] at h
  | _, _, [], ([], _ :: _), o, h => by simp [emitAllL] at h
  | _, [], _ :: _, _, o, h => by simp [emitAllL] at h
  | i, n :: ns, da :: as, st, o, h => by
    simp only [emitAllL] at h
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases h1 : annot da.body st with _ | ⟨b, st1⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : ds[i]? with _ | di <;> rw [h2] at h <;> simp only at h
    · cases h
    rcases h3 : emitDef ds (fun s => n.contains s) di b with _ | ⟨t, v⟩ <;> rw [h3] at h <;> simp only at h
    · cases h
    rcases h4 : emitAllL ds (i + 1) ns as st1 with _ | rest <;> rw [h4] at h <;> simp at h
    subst h
    obtain ⟨hl, hr⟩ := emitAllL_spec h4
    refine ⟨by simp [hl], fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨di, t, v, _, b, by simpa using h2, rfl, h3⟩
    | succ j =>
      obtain ⟨di', ty', v', nat', b', e1, e2, e3⟩ := hr j (by simpa using hj)
      exact ⟨di', ty', v', nat', b', by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2, e3⟩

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
  simp only [resNames, VType.binNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [reserved, String.any]
theorem prim_reserved : ∀ n ∈ ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"], reserved n = true := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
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
theorem progOk_emitAllL {ds : List DefI} {ns : List (List Nat)} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (he : emitAllL ds 0 ns as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) (hmain : sigOf o "m" = some ([.ls], .ls)) :
    ∃ kf, Gen.progOkB kf o = true ∧ GenMain.sigFlatB o = true := by
  obtain ⟨hol, hspec⟩ := emitAllL_spec he
  -- every header's signature is in the table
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
  have hent : ∀ e ∈ o, ∃ k, ∀ k', k ≤ k' → Gen.entryOkB (sigOf o) k' e = true := by
    intro e hm
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
    obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hspec j (by omega)
    simp only [Nat.zero_add] at e1
    rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
    exact emitDef_ok hD (hD j di e1) hP e3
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

theorem eraseDups_len_le {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons]
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le n (as.filter fun b => !b == a) (by simp at h; omega)
    simp; omega
  | 0, _ :: _, h => by simp at h

theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (l : List α), l.length ≤ n →
    l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, a :: as, hn, h => by
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have h1 := List.length_filter_le (fun b => !b == a) as
    have h2 := eraseDups_len_le n (as.filter fun b => !b == a) (by simp at hn; omega)
    have hf : (as.filter fun b => !b == a).length = as.length := by omega
    have hall : ∀ b ∈ as, (!b == a) = true := List.length_filter_eq_length_iff.mp hf
    have hfe : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr hall
    rw [hfe] at h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_of_eraseDups n as (by simp at hn; omega) h⟩
    have := hall a ha; simp at this

/-- **inversion of `emitXs`**: all intermediate results and checks -/
theorem emitXs_inv {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ (t0 ts : List UInt64) (toks : List Tok) (ds : List DefI) (as : List DefA),
      lexAll (src.length + 1) src = some t0 ∧ DsSpec.ds t0 = some ts ∧ tokens ts = some toks ∧
      pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds, as) ∧ NumSpec.numOkP as = true ∧
      emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) = some o ∧
      (o.map (·.1)).Nodup ∧ (∀ e ∈ o, reserved e.1 = false) ∧ ds.length = as.length ∧
      ∃ dm, ds[as.length - 1]? = some dm ∧ dm.name = [109] ∧ dm.params = [.inp] ∧ dm.res = .ls := by
  unfold emitXs at h
  rcases h1 : lexAll (src.length + 1) src with _ | ws <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h0 : DsSpec.ds ws with _ | ts <;> rw [h0] at h <;> simp only at h
  · cases h
  rcases h2 : tokens ts with _ | toks <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with _ | ⟨ds, as⟩ <;> rw [hpd] at h <;>
    simp only at h
  · cases h
  have hm : ∃ dl, ds.getLast? = some dl ∧ isMain dl = true := by
    cases hl : ds.getLast? with
    | none => simp [hl] at h; cases h
    | some dl =>
      cases hmd : isMain dl
      · simp [hl, hmd] at h; cases h
      · exact ⟨dl, rfl, hmd⟩
  obtain ⟨dl, hl, hmd⟩ := hm
  simp only [hl, hmd] at h
  by_cases hn : NumSpec.numOkP as = true
  · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false] at h
    rcases he : emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) with _ | o' <;>
      rw [he] at h <;> simp only at h
    · cases h
    rw [if_pos trivial] at h
    have hthrow : ∀ {α : Type} (m : String) (k : Unit → Except String α) (r : α), (throw m >>= k) ≠ Except.ok r :=
      fun _ _ _ e => by cases e
    by_cases hnm : ((o'.map (·.1)).eraseDups.length ≠ (o'.map (·.1)).length ∨ (o'.map (·.1)).any reserved = true)
    · rw [if_pos hnm] at h; exact absurd h (hthrow _ _ _)
    rw [if_neg hnm] at h
    simp only [not_or, Decidable.not_not, Bool.not_eq_true] at hnm
    obtain ⟨hdup, hres⟩ := hnm
    by_cases hfn : namesB o' = true
    rotate_left
    · rw [if_neg hfn] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hfn] at h
    by_cases hsig : (Option.map (fun d => (d.name, d.params, d.res)) ds[as.length - 1]? == some ([109], [Ps.inp], Sh.ls)) = true
    rotate_left
    · rw [if_neg hsig] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hsig] at h
    by_cases hdd : (o'.all fun e => ddAllB e.2.2) = true
    rotate_left
    · rw [if_neg hdd] at h; exact absurd h (hthrow _ _ _)
    rw [if_pos hdd] at h
    have ho : o' = o := by cases h; rfl
    subst ho
    have hnd : (o'.map (·.1)).Nodup := nodup_of_eraseDups _ _ (Nat.le_refl _) hdup
    have hlen : ds.length = as.length := by simpa using pDefs_len _ _ _ _ hpd
    refine ⟨ws, ts, toks, ds, as, by first | rfl | assumption, by first | rfl | assumption, by first | rfl | assumption, hpd, hn, he, hnd, ?_, hlen, ?_⟩
    · intro e hm
      simp only [List.any_eq_false] at hres
      simpa using hres e.1 (List.mem_map.mpr ⟨e, hm, rfl⟩)
    · cases hd : ds[as.length - 1]? with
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
  obtain ⟨t0, ts, toks, ds, as, h1, h0, h2, hpd, hn, he, hnd, hres, hlen, hmn⟩ := emitXs_inv h
  exact progOk_emitAllL he hlen hnd hres hmain

/-- a header's signature is in the emitted table -/
theorem sigOf_hdr {ds : List DefI} {ns : List (List Nat)} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (he : emitAllL ds 0 ns as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    {i : Nat} {d : DefI} (hi : ds[i]? = some d) : sigOf o (nameS d.name) = some (d.params.map psSh, d.res) := by
  obtain ⟨-, hspec⟩ := emitAllL_spec he
  have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨di, ty, v, nat, b, e1, e2, e3⟩ := hspec i hil
  simp only [Nat.zero_add] at e1
  rw [hi] at e1; cases e1
  simp [sigOf, lookup_nodup hnd (List.mem_of_getElem? e2), emitDef_ty e3, sigTy_piX]

/-- the same with `m` as the last header (the form `eval_emit` / `InSlice` carry) -/
theorem progOk_emitAll_main {ds : List DefI} {ks ws : List Nat} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (he : emitAll ds ks ws 0 as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) {dm : DefI} (hm : ds[as.length - 1]? = some dm) (hmn : dm.name = [109])
    (hmp : dm.params = [.inp]) (hmr : dm.res = .ls) : ∃ kf, Gen.progOkB kf o = true ∧ GenMain.sigFlatB o = true := by
  have hs := sigOf_hdr he hlen hnd hm
  rw [hmn, hmp, hmr] at hs
  exact progOk_emitAllL he hlen hnd hres (by simpa [nameS, psSh] using hs)

end

end Bridge.Gen.XshProg
