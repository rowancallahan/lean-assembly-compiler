import Bridge.Close.LoopNoCEmit

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Gen.EmitScope Bridge.Gen.XshProg

/- every `.call i` of the annotated body has `i < j` (callees are earlier defs) -/
mutual
def clt (j : Nat) : Na → Bool
  | .const _ => true
  | .loc _ _ => true
  | .bin _ a b => clt j a && clt j b
  | .ite _ a b t e => clt j a && clt j b && clt j t && clt j e
  | .letE _ _ _ v b => clt j v && clt j b
  | .pair cs => cltL j cs
  | .call i as => decide (i < j) && cltL j as
  | .prim _ as => cltL j as
  | .nil _ => true
  | .loop z s => clt j z && clt j s
  | .cont e => clt j e
def cltL (j : Nat) : List Na → Bool
  | [] => true
  | a :: as => clt j a && cltL j as
end

/-- THE remaining parser fact: in the annotated body of def `j`, every call targets an earlier def
(from `pDefs_ok`: `TyDef ((nw.take j).map sigOf)`, `TyN.call` forces `D[i]? = some _`, then `annot_erase`) -/
def ParserEarlier (as : List DefA) : Prop :=
  ∀ j da b st st', as[j]? = some da → annot da.body st = some (b, st') → clt j b = true

mutual
theorem nsc_of_clt {cx : ExprSpec.Cx} {j : Nat} {dj : DefI} (hj : cx.defs[j]? = some dj)
    (hnm : ∀ i d, i < j → cx.defs[i]? = some d → nameS d.name ≠ nameS dj.name) (hs : nameS dj.name = cx.self.1) :
    ∀ e : Na, clt j e = true → nsc cx e = true
  | .const _, _ => by simp [nsc]
  | .loc _ _, _ => by simp [nsc]
  | .bin _ a b, h => by
    simp only [clt, Bool.and_eq_true] at h
    simp [nsc, nsc_of_clt hj hnm hs a h.1, nsc_of_clt hj hnm hs b h.2]
  | .ite _ a b t e, h => by
    simp only [clt, Bool.and_eq_true] at h
    simp [nsc, nsc_of_clt hj hnm hs a h.1.1.1, nsc_of_clt hj hnm hs b h.1.1.2, nsc_of_clt hj hnm hs t h.1.2,
      nsc_of_clt hj hnm hs e h.2]
  | .letE _ _ _ v b, h => by
    simp only [clt, Bool.and_eq_true] at h
    simp [nsc, nsc_of_clt hj hnm hs v h.1, nsc_of_clt hj hnm hs b h.2]
  | .pair cs, h => by simpa [nsc, clt] using nscL_of_clt hj hnm hs cs (by simpa [clt] using h)
  | .call i as, h => by
    simp only [clt, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [nsc, Bool.and_eq_true]
    refine ⟨?_, nscL_of_clt hj hnm hs as h.2⟩
    unfold ncall
    rcases hd : cx.defs[i]? with _ | d
    · rfl
    · have := hnm i d h.1 hd
      simpa [hs] using this
  | .prim _ as, h => by simpa [nsc, clt] using nscL_of_clt hj hnm hs as (by simpa [clt] using h)
  | .nil _, _ => by simp [nsc]
  | .loop z s, h => by
    simp only [clt, Bool.and_eq_true] at h
    simp [nsc, nsc_of_clt hj hnm hs z h.1, nsc_of_clt hj hnm hs s h.2]
  | .cont e, h => by simpa [nsc, clt] using nsc_of_clt hj hnm hs e (by simpa [clt] using h)
theorem nscL_of_clt {cx : ExprSpec.Cx} {j : Nat} {dj : DefI} (hj : cx.defs[j]? = some dj)
    (hnm : ∀ i d, i < j → cx.defs[i]? = some d → nameS d.name ≠ nameS dj.name) (hs : nameS dj.name = cx.self.1) :
    ∀ es : List Na, cltL j es = true → nscL cx es = true
  | [], _ => by simp [nscL]
  | a :: as, h => by
    simp only [cltL, Bool.and_eq_true] at h
    simp [nscL, nsc_of_clt hj hnm hs a h.1, nscL_of_clt hj hnm hs as h.2]
end

theorem reserved_inst : reserved "instDecidableEqBool" = true := by decide


theorem getElem?_name_ne {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) {i j : Nat} {a b : String × X × X}
    (hij : i < j) (hi : o[i]? = some a) (hj : o[j]? = some b) : a.1 ≠ b.1 := by
  intro heq
  have hlen := (List.getElem?_eq_some_iff.mp hi).1
  have := hnd.eq_of_getElem?_eq (i := i) (j := j) (by simpa using hlen) (by simp [List.getElem?_map, hi, hj, heq])
  omega

/-- `emitAllL_spec` with the annotation link -/
theorem emitAllL_spec' {ds : List DefI} : ∀ {i : Nat} {ns : List (List Nat)} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAllL ds i ns as st = some o →
    ∀ j, j < as.length → ∃ di ty v nat b da st0 st1, ds[i + j]? = some di ∧ as[j]? = some da ∧
      annot da.body st0 = some (b, st1) ∧ o[j]? = some (nameS di.name, ty, v) ∧ emitDef ds nat di b = some (ty, v)
  | _, _, [], _, _, _, j, hj => by simp at hj
  | _, [], _ :: _, _, o, h, _, _ => by simp [emitAllL] at h
  | i, n :: ns, da :: as, st, o, h, j, hj => by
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
    cases j with
    | zero => exact ⟨di, t, v, _, b, da, st, st1, by simpa using h2, rfl, h1, rfl, h3⟩
    | succ j =>
      obtain ⟨di', ty', v', nat', b', da', s0, s1, e1, e2, e3, e4, e5⟩ := emitAllL_spec' h4 j (by simpa using hj)
      exact ⟨di', ty', v', nat', b', da', s0, s1, by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2,
        e3, by simpa using e4, e5⟩

theorem emitXs_loop_selfOk {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hP : ∀ (ts : List UInt64) (toks : List Tok) (ds : List DefI) (as : List DefA), tokens ts = some toks →
      pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds, as) → ParserEarlier as) :
    ∃ (ds : List DefI) (ns : List (List Nat)) (as : List DefA) (st : Sd), emitAllL ds 0 ns as st = some o ∧ ds.length = as.length ∧
      ∀ j, j < as.length → ∃ di ty v nat b, ds[j]? = some di ∧ o[j]? = some (nameS di.name, ty, v) ∧
        emitDef ds nat di b = some (ty, v) ∧
        ∀ z s, b = .loop z s → ∃ zx sx k, v = lamX di.params (ExprSpec.apps (.c "Nat.casesOn" [1])
          [.lam (.c "Nat" []) (shTy di.res), .bv k, zx, .lam (.c "Nat" []) sx]) ∧
          selfOk (renN (renDom o) (nameS di.name)) (renX (renDom o) sx) 0 = true := by
  obtain ⟨hnd, hres⟩ := (Bridge.Gen.ProgAll.emitXs_names h)
  obtain ⟨_, ts, toks, ds, as, _, _, h2, hpd, _, he, _, _, hlen, _⟩ := emitXs_inv h
  have hPE := hP ts toks ds as h2 hpd
  refine ⟨ds, _, as, _, he, hlen, fun j hj => ?_⟩
  have he' := emitAllL_spec (show emitAllL ds 0 _ as _ = some o from he)
  obtain ⟨di, ty, v, nat, b, da, st0, st1, e1, g2, g3, e2, e3⟩ := emitAllL_spec' he j hj
  simp only [Nat.zero_add] at e1
  refine ⟨di, ty, v, nat, b, e1, e2, e3, fun z s hb => ?_⟩
  subst hb
  have hdf : ∀ (i : Nat) (d : DefI), ds[i]? = some d → DotFree (nameS d.name) ∧ reserved (nameS d.name) = false := by
    intro i d hi
    have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨d', ty', v', nat', b', f1, f2, f3⟩ := he'.2 i hil
    simp only [Nat.zero_add] at f1
    rw [hi] at f1; cases f1
    have hr := hres _ (List.mem_of_getElem? f2)
    exact ⟨dotFree_of_reserved hr, hr⟩
  have hD : ∀ d ∈ ds, DotFree (nameS d.name) := fun d hd => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    exact (hdf i d hi).1
  have hne : nameS di.name ≠ "instDecidableEqBool" := by
    intro heq
    have := (hdf j di e1).2
    rw [heq, reserved_inst] at this; cases this
  -- the call fact
  have hnc : nsc (ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat) s = true := by
    have hclt := hPE j da _ st0 st1 g2 g3
    simp only [clt, Bool.and_eq_true] at hclt
    refine nsc_of_clt (j := j) (dj := di) (by simpa using e1) ?_ rfl s hclt.2
    intro i d hij hd
    have hil : i < as.length := by omega
    obtain ⟨d', ty', v', nat', b', f1, f2, f3⟩ := he'.2 i hil
    simp only [Nat.zero_add] at f1
    simp only at hd
    rw [hd] at f1; cases f1
    intro heq
    exact getElem?_name_ne hnd hij f2 e2 heq
  exact loop_succ_selfOk_ren (renDom o) hD (hdf j di e1).1 (hdf j di e1).2 hne hnc e3 |>.elim fun zx ⟨sx, k, hv, hok⟩ => ⟨zx, sx, k, hv, hok⟩

#print axioms Bridge.Close.nsc_of_clt
#print axioms Bridge.Close.emitXs_loop_selfOk
end Bridge.Close
