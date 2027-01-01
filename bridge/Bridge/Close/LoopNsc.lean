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
  | .nat _ a b => clt j a && clt j b
  | .ite _ a b t e => clt j a && clt j b && clt j t && clt j e
  | .letE _ _ _ v b => clt j v && clt j b
  | .pair cs => cltL j cs
  | .call i as => decide (i < j) && cltL j as
  | .prim _ as => cltL j as
  | .blt _ as => cltL j as
  | .con _ e => clt j e
  | .nil _ => true
  | .loop z s => clt j z && clt j s
  | .cont e => clt j e
def cltL (j : Nat) : List Na → Bool
  | [] => true
  | a :: as => clt j a && cltL j as
end

mutual
theorem nsc_of_clt {cx : ExprSpec.Cx} {j : Nat} {dj : DefI} (hj : cx.defs[j]? = some dj)
    (hnm : ∀ i d, i < j → cx.defs[i]? = some d → nameS d.name ≠ nameS dj.name) (hs : nameS dj.name = cx.self.1) :
    ∀ e : Na, clt j e = true → nsc cx e = true
  | .const _, _ => by simp [nsc]
  | .loc _ _, _ => by simp [nsc]
  | .bin _ a b, h => by
    simp only [clt, Bool.and_eq_true] at h
    simp [nsc, nsc_of_clt hj hnm hs a h.1, nsc_of_clt hj hnm hs b h.2]
  | .nat _ a b, h => by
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
    exact ⟨rfl, nscL_of_clt hj hnm hs as h.2⟩
  | .prim _ as, h => by simpa [nsc, clt] using nscL_of_clt hj hnm hs as (by simpa [clt] using h)
  | .blt _ as, h => by simpa [nsc, clt] using nscL_of_clt hj hnm hs as (by simpa [clt] using h)
  | .nil _, _ => by simp [nsc]
  | .loop z s, h => by
    simp only [clt, Bool.and_eq_true] at h
    simp [nsc, nsc_of_clt hj hnm hs z h.1, nsc_of_clt hj hnm hs s h.2]
  | .con _ e, h => by simpa [nsc, clt] using nsc_of_clt hj hnm hs e (by simpa [clt] using h)
  | .cont e, h => by simpa [nsc, clt] using nsc_of_clt hj hnm hs e (by simpa [clt] using h)
theorem nscL_of_clt {cx : ExprSpec.Cx} {j : Nat} {dj : DefI} (hj : cx.defs[j]? = some dj)
    (hnm : ∀ i d, i < j → cx.defs[i]? = some d → nameS d.name ≠ nameS dj.name) (hs : nameS dj.name = cx.self.1) :
    ∀ es : List Na, cltL j es = true → nscL cx es = true
  | [], _ => by simp [nscL]
  | a :: as, h => by
    simp only [cltL, Bool.and_eq_true] at h
    simp [nscL, nsc_of_clt hj hnm hs a h.1, nscL_of_clt hj hnm hs as h.2]
end

mutual
/-- (G5) `nsc` is vacuous: `ncall` excludes nothing (the emitter's self-call branch is tested by name) -/
theorem nsc_all (cx : ExprSpec.Cx) : ∀ e : Na, nsc cx e = true
  | .const _ => rfl
  | .loc _ _ => rfl
  | .nil _ => rfl
  | .bin _ a b => by simp [nsc, nsc_all cx a, nsc_all cx b]
  | .nat _ a b => by simp [nsc, nsc_all cx a, nsc_all cx b]
  | .ite _ a b t e => by simp [nsc, nsc_all cx a, nsc_all cx b, nsc_all cx t, nsc_all cx e]
  | .letE _ _ _ v b => by simp [nsc, nsc_all cx v, nsc_all cx b]
  | .pair cs => by simpa [nsc] using nscL_all cx cs
  | .call i as => by simp [nsc, ncall, nscL_all cx as]
  | .prim _ as => by simpa [nsc] using nscL_all cx as
  | .blt _ as => by simpa [nsc] using nscL_all cx as
  | .loop z s => by simp [nsc, nsc_all cx z, nsc_all cx s]
  | .con _ e => by simpa [nsc] using nsc_all cx e
  | .cont e => by simpa [nsc] using nsc_all cx e
theorem nscL_all (cx : ExprSpec.Cx) : ∀ es : List Na, nscL cx es = true
  | [] => rfl
  | a :: as => by simp [nscL, nsc_all cx a, nscL_all cx as]
end

theorem reserved_inst : reserved "instDecidableEqBool" = true := by decide


/-- `emitAll_spec` with the annotation link -/
theorem emitAll_spec' {ds : List DefI} : ∀ {i : Nat} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAll ds i as st = some o →
    ∀ j, j < as.length → ∃ di ty v b da st0 st1, ds[i + j]? = some di ∧ as[j]? = some da ∧
      annot da.body st0 = some (b, st1) ∧ o[j]? = some (nameS di.name, ty, v) ∧ emitDef ds di b = some (ty, v)
  | _, [], _, _, _, j, hj => by simp at hj
  | i, da :: as, st, o, h, j, hj => by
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
    cases j with
    | zero => exact ⟨di, t, v, b, da, st, st1, by simpa using h2, rfl, h1, rfl, h3⟩
    | succ j =>
      obtain ⟨di', ty', v', b', da', s0, s1, e1, e2, e3, e4, e5⟩ := emitAll_spec' h4 j (by simpa using hj)
      exact ⟨di', ty', v', b', da', s0, s1, by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2,
        e3, by simpa using e4, e5⟩

theorem emitXs_loop_selfOk {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ (ds : List DefI) (as : List DefA) (st : Sd), WD ds ∧ emitAll ds 0 as st = some o ∧ ds.length = as.length ∧
      ∀ j, j < as.length → ∃ di ty v b, ds[j]? = some di ∧ o[j]? = some (nameS di.name, ty, v) ∧
        emitDef ds di b = some (ty, v) ∧
        ∀ z s, b = .loop z s → ∃ zx sx k, v = lamX (mv di.cj di.params) (ExprSpec.apps (.c "Nat.casesOn" [1])
          [.lam (.c "Nat" []) (shTy di.res), .bv k, zx, .lam (.c "Nat" []) sx]) ∧
          selfOk (renN (renDom o) (nameS di.name)) (min di.cj (di.params.length - 1)) (renX (renDom o) sx) 0 = true ∧
          k = di.params.length - 1 - di.cj := by
  obtain ⟨hnd, hres⟩ := (Bridge.Gen.ProgAll.emitXs_names h)
  obtain ⟨_, ts, toks, ds, as, _, _, h2, ⟨ds0, hpd, hds⟩, _, he, _, _, hlen, _⟩ := emitXs_inv h
  refine ⟨ds, as, _, hds ▸ WD_words _, he, hlen, fun j hj => ?_⟩
  have he' := emitAll_spec (show emitAll ds 0 as _ = some o from he)
  obtain ⟨di, ty, v, b, da, st0, st1, e1, g2, g3, e2, e3⟩ := emitAll_spec' he j hj
  simp only [Nat.zero_add] at e1
  refine ⟨di, ty, v, b, e1, e2, e3, fun z s hb => ?_⟩
  subst hb
  have hdf : ∀ (i : Nat) (d : DefI), ds[i]? = some d → DotFree (nameS d.name) ∧ reserved (nameS d.name) = false := by
    intro i d hi
    have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨d', ty', v', b', f1, f2, f3⟩ := he'.2 i hil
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
  have hnc := nsc_all (ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)) s
  -- def names are distinct
  have hun : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name = nameS di.name → d = di := by
    intro i d hi hn
    have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨d', ty', v', b', f1, f2, f3⟩ := he'.2 i hil
    simp only [Nat.zero_add] at f1
    rw [hi] at f1; cases f1
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact absurd hn (getElem?_name_ne hnd h f2 e2)
    · rw [hi] at e1; exact Option.some.inj e1
    · exact absurd hn.symm (getElem?_name_ne hnd h e2 f2)
  exact loop_succ_selfOk_ren (renDom o) hD (hdf j di e1).1 (hdf j di e1).2 hne hun hnc e3

end Bridge.Close
