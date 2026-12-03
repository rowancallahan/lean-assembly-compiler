import Bridge.Gen.NoFuel
import Nano.Expr.Correct
import Bridge.Gen.XshProg
import Nano.Parser.SelfOKP

namespace Bridge.Gen.NoContZ
open ExprSpec ParSpec Bridge.Gen.NoFuel

mutual
def ncN : Nd → Bool
  | .const _ | .loc _ _ => true
  | .bin _ a b => ncN a && ncN b
  | .ite _ a b t e => ncN a && ncN b && ncN t && ncN e
  | .letE _ _ v b => ncN v && ncN b
  | .pair cs => ncNL cs
  | .call _ as => ncNL as
  | .prim _ as => ncNL as
  | .loop z s => ncN z && ncN s
  | .cont _ => false
def ncNL : List Nd → Bool
  | [] => true
  | a :: as => ncN a && ncNL as
end

theorem ncNL_all : ∀ l : List Nd, ncNL l = true ↔ ∀ a ∈ l, ncN a = true
  | [] => by simp [ncNL]
  | a :: as => by simp [ncNL, ncNL_all as]

theorem ncN_dropInp (ps : List Ps) (as : List Nd) (h : ∀ a ∈ as, ncN a = true) :
    ncNL (dropInp ps as) = true := by
  rw [ncNL_all]
  intro a ha
  simp only [dropInp, List.mem_filterMap] at ha
  obtain ⟨⟨p, b⟩, hm, hb⟩ := ha
  have := h b (List.of_mem_zip hm).2
  cases p <;> simp at hb <;> subst hb <;> exact this

theorem ncN_mkPairFlat (cs : List Nd) (h : ncNL cs = true) : ncN (mkPairFlat cs) = true := by
  match cs with
  | [c] => simpa [ncNL, mkPairFlat] using h
  | [] => simp [mkPairFlat, ncN, ncNL]
  | a :: b :: r => simpa [mkPairFlat, ncN] using h

macro "fixf" : tactic => `(tactic| try (have hff := Nat.succ.inj ‹_ + 1 = Nat.succ _›; subst hff))

theorem pAll (f : Nat) :
    (∀ cx tl ts nx r, cx.self = none → pExpr f cx tl ts nx = some r → ncN r.1 = true) ∧
    (∀ cx tl m ts nx r, cx.self = none → pBin f cx tl m ts nx = some r → ncN r.1 = true) ∧
    (∀ cx m a ta ts nx r, cx.self = none → ncN a = true → pLoop f cx m a ta ts nx = some r → ncN r.1 = true) ∧
    (∀ cx tl ts nx r, cx.self = none → pApp f cx tl ts nx = some r → ncN r.1 = true) ∧
    (∀ cx n ts nx r, cx.self = none → pCallDef f cx n ts nx = some r → ncN r.1 = true) ∧
    (∀ cx ps ts nx r, cx.self = none → pArgs f cx ps ts nx = some r → ∀ p ∈ r.1, ncN p.1 = true) ∧
    (∀ cx tl ts nx r, cx.self = none → pAtom f cx tl ts nx = some r → ncN r.1 = true) ∧
    (∀ cx ts nx r, cx.self = none → pTup f cx ts nx = some r → ncN r.1 = true) := by
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [pExpr, pBin, pLoop, pApp, pCallDef, pArgs, pAtom, pTup]
  | succ f ih =>
    obtain ⟨ihE, ihB, ihL, ihA, ihC, ihAr, ihAt, ihT⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cx tl ts nx r hs h
      unfold pExpr at h
      split at h
      · simp at h
      · fixf
        obtain ⟨⟨v, tv, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have hv := ihE _ _ _ _ _ (by simpa using hs) h1
        split at h
        · obtain ⟨⟨b, tb, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have hb := ihE _ _ _ _ _ (by simpa using hs) h3
          simp_all [ncN]
        · simp at h
      · fixf
        obtain ⟨⟨v, tv, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have hv := ihE _ _ _ _ _ (by simpa using hs) h1
        split at h
        · obtain ⟨⟨b, tb, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have hb := ihE _ _ _ _ _ (by simpa using hs) h3
          simp_all [ncN]
        · simp at h
      · fixf
        obtain ⟨⟨a, ta, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have ha := ihB _ _ _ _ _ _ (by simpa using hs) h1
        split at h
        · split at h
          · obtain ⟨⟨b, tb, r3, nx2⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
            try dsimp only at h
            have hb := ihB _ _ _ _ _ _ (by simpa using hs) h3
            split at h
            · obtain ⟨⟨t, tt, r5, nx3⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
              try dsimp only at h
              have ht := ihE _ _ _ _ _ (by simpa using hs) h5
              split at h
              · obtain ⟨⟨e, te, r7, nx4⟩, h7, h⟩ := Option.bind_eq_some_iff.1 h
                try dsimp only at h
                have he := ihE _ _ _ _ _ (by simpa using hs) h7
                obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
                simp_all [ncN]
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · fixf
        exact ihB _ _ _ _ _ _ hs h
    · intro cx tl m ts nx r hs h
      unfold pBin at h
      · obtain ⟨⟨a, ta, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have ha := ihA _ _ _ _ _ hs h1
        split at h
        · split at h
          · obtain ⟨⟨a', ta', r', nx'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
            try dsimp only at h
            exact ihL _ _ _ _ _ _ _ hs (ihA _ _ _ _ _ hs h2) h
          · exact ihL _ _ _ _ _ _ _ hs ha h
        · exact ihL _ _ _ _ _ _ _ hs ha h
    · intro cx m a ta ts nx r hs ha h
      unfold pLoop at h
      split at h
      · split at h
        · split at h
          · cases h; exact ha
          · split at h
            · split at h
              · split at h
                · exact ihL _ _ _ _ _ _ _ hs (by simp [ncN, ha]) h
                · simp at h
              · obtain ⟨⟨b, tb, r', nx'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
                try dsimp only at h
                have hb := ihB _ _ _ _ _ _ hs h2
                split at h
                · exact ihL _ _ _ _ _ _ _ hs (by simp [ncN, ha, hb]) h
                · simp at h
            · simp at h
        · cases h; exact ha
      · cases h; exact ha
    · intro cx tl ts nx r hs h
      unfold pApp at h
      split at h
      · simp at h
      · fixf
        split at h
        · obtain ⟨⟨as, r1, nx1⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have := ihAr _ _ _ _ _ hs h1
          simp only [ncN]
          apply ncN_dropInp
          simpa using this
        · exact ihAt _ _ _ _ _ hs h
      · fixf
        split at h
        · exact ihAt _ _ _ _ _ hs h
        · split at h
          · simp_all
          · exact ihC _ _ _ _ _ hs h
      · fixf
        exact ihAt _ _ _ _ _ hs h
    · intro cx n ts nx r hs h
      unfold pCallDef at h
      split at h
      · obtain ⟨⟨as, r1, nx1⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ihAr _ _ _ _ _ hs h1
        simp only [ncN]
        apply ncN_dropInp
        simpa using this
      · simp at h
    · intro cx ps ts nx r hs h
      unfold pArgs at h
      split at h
      · simp at h
      · cases h; simp
      · fixf
        obtain ⟨⟨a, ta, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have ha := ihAt _ _ _ _ _ hs h1
        split at h
        · obtain ⟨⟨as, r2, nx2⟩, h2, rfl⟩ := Option.map_eq_some_iff.1 h
          have := ihAr _ _ _ _ _ hs h2
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ha
          · exact this p hp
        · simp at h
    · intro cx tl ts nx r hs h
      unfold pAtom at h
      split at h
      · simp at h
      · obtain rfl := Option.some.inj h; simp [ncN]
      · obtain rfl := Option.some.inj h; simp [ncN, ncNL]
      · obtain rfl := Option.some.inj h; simp [ncN, ncNL]
      · fixf
        split at h
        · obtain rfl := Option.some.inj h; simp [ncN]
        · obtain rfl := Option.some.inj h; simp [ncN]
        · simp at h
        · split at h
          · split at h
            · obtain rfl := Option.some.inj h; simp [ncN, ncNL]
            · simp at h
          · simp at h
      · fixf
        obtain ⟨⟨e, t, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have he := ihE _ _ _ _ _ hs h1
        split at h
        · obtain rfl := Option.some.inj h; exact he
        · obtain ⟨⟨e1, t1, r1', nx1'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
          try dsimp only at h
          have he1 := ihE _ _ _ _ _ hs h2
          split at h
          · obtain ⟨⟨tl', st, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
            have := ihT _ _ _ _ hs h3
            simp [ncN, ncNL, he1, this]
          · simp at h
        · simp at h
      · simp at h
    · intro cx ts nx r hs h
      unfold pTup at h
      split at h
      · simp at h
      · fixf
        obtain ⟨⟨e, t, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have he := ihE _ _ _ _ _ hs h1
        split at h
        · obtain rfl := Option.some.inj h; exact he
        · obtain ⟨⟨rest, sr, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := ihT _ _ _ _ hs h3
          simp [ncN, ncNL, he, this]
        · simp at h
      · simp at h

theorem pDef_loop (fuel : Nat) (defs : List DefI) (ts : List Tok) {di : DefI} {da : DefA} {r : List Tok}
    (h : pDef fuel defs ts = some (di, da, r)) : ∀ z s, da.body = .loop z s → ncN z = true := by
  intro z s hb
  unfold pDef at h
  split at h
  · split at h
    · simp at h
    · split at h
      · obtain ⟨⟨tys, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        split at h
        · try dsimp only at h
          split at h
          · simp at h
          · split at h
            · obtain ⟨⟨zn, r3⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
              try dsimp only at h
              split at h
              · simp at h
              · obtain ⟨envZ, h3, h⟩ := Option.bind_eq_some_iff.1 h
                try dsimp only at h
                obtain ⟨⟨z', tz, r4, nx1⟩, h4, h⟩ := Option.bind_eq_some_iff.1 h
                try dsimp only at h
                have hz := (pAll fuel).1 _ _ _ _ _ rfl h4
                split at h
                · simp at h
                · split at h
                  · obtain ⟨⟨sn, r6⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
                    try dsimp only at h
                    split at h
                    · simp at h
                    · obtain ⟨envS, h6, h⟩ := Option.bind_eq_some_iff.1 h
                      try dsimp only at h
                      obtain ⟨⟨s', ts', r7, nx2⟩, h7, h⟩ := Option.bind_eq_some_iff.1 h
                      try dsimp only at h
                      split at h
                      · split at h
                        · simp at h
                        · have h' := Option.some.inj h
                          simp only [Prod.mk.injEq] at h'
                          obtain ⟨-, rfl, -⟩ := h'
                          have := hb
                          simp only [Nd.loop.injEq] at this
                          rw [← this.1]; exact hz
                      · simp at h
                  · simp at h
            · simp at h
        · simp at h
      · obtain ⟨⟨groups, r1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        split at h
        · obtain ⟨⟨resT, r3⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
          try dsimp only at h
          split at h
          · try dsimp only at h
            split at h
            · simp at h
            · obtain ⟨⟨b, tb, r5, nx⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
              try dsimp only at h
              have hb' := (pAll fuel).1 _ _ _ _ _ rfl h3
              split at h
              · simp at h
              · split at h
                · simp at h
                · have h' := Option.some.inj h
                  simp only [Prod.mk.injEq] at h'
                  obtain ⟨-, rfl, -⟩ := h'
                  have := hb
                  simp only at this
                  subst this
                  simp [ncN] at hb'
                  exact hb'.1
          · simp at h
        · simp at h
  · simp at h

theorem pDefs_loop (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) {ds : List DefI} {as : List DefA},
    pDefs fuel f defs ts = some (ds, as) → ∀ da ∈ as, ∀ z s, da.body = .loop z s → ncN z = true
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | _ + 1, defs, [], ds, as, h => by simp [pDefs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    rcases h1 : pDef fuel defs (t :: ts) with _ | ⟨di, da, r⟩ <;> rw [h1] at h <;> simp only [Option.bind] at h
    · cases h
    rcases h2 : pDefs fuel f (defs ++ [di]) r with _ | ⟨ds', as'⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    intro da' hda'
    rcases List.mem_cons.1 hda' with rfl | hm
    · exact pDef_loop fuel defs _ h1
    · exact pDefs_loop fuel f _ _ h2 da' hm

mutual
theorem noCont_erase : ∀ b : Na, noCont b = ncN b.erase
  | .const _ => rfl
  | .loc _ _ => rfl
  | .nil _ => rfl
  | .bin _ a b => by simp [noCont, Na.erase, ncN, noCont_erase a, noCont_erase b]
  | .ite _ a b t e => by simp [noCont, Na.erase, ncN, noCont_erase a, noCont_erase b, noCont_erase t, noCont_erase e]
  | .letE _ _ _ v b => by simp [noCont, Na.erase, ncN, noCont_erase v, noCont_erase b]
  | .pair cs => by simp [noCont, Na.erase, ncN, noContL_erase cs]
  | .call _ as => by simp [noCont, Na.erase, ncN, noContL_erase as]
  | .prim _ as => by simp [noCont, Na.erase, ncN, noContL_erase as]
  | .loop z s => by simp [noCont, Na.erase, ncN, noCont_erase z, noCont_erase s]
  | .cont _ => rfl
theorem noContL_erase : ∀ bs : List Na, noContL bs = ncNL (Na.eraseL bs)
  | [] => rfl
  | b :: bs => by simp [noContL, Na.eraseL, ncNL, noCont_erase b, noContL_erase bs]
end

/-- the annotated body of a loop-form def has a CONTINUE-free zero arm -/
theorem noCont_of_erase {b : Na} {da : DefA}
    (hb : b.erase = da.body) (hd : ∀ z s, da.body = .loop z s → ncN z = true) :
    ∀ z' s' : Na, b = .loop z' s' → noCont z' = true := by
  intro z' s' h
  subst h
  have := hd z'.erase s'.erase hb.symm
  rw [noCont_erase]; exact this

/- the zero arm's guard `ncs`: no CONTINUE, and every call goes to an earlier def (`callsLt`, the parser's `SelfOK`),
whose name differs from the loop's (distinct def names) -/
mutual
theorem ncs_of {cx : ExprSpec.Cx} {k : Nat}
    (hnm : ∀ i d, i < k → cx.defs[i]? = some d → nameS d.name ≠ cx.self.1) :
    ∀ b : Na, noCont b = true → NanoMain.callsLt k b.erase = true → ncs cx b = true
  | .const _, _, _ => by simp [ncs]
  | .loc _ _, _, _ => by simp [ncs]
  | .nil _, _, _ => by simp [ncs]
  | .bin _ a b, h, h' => by
    simp only [noCont, Na.erase, NanoMain.callsLt, Bool.and_eq_true] at h h'
    simp [ncs, ncs_of hnm a h.1 h'.1, ncs_of hnm b h.2 h'.2]
  | .ite _ a b t e, h, h' => by
    simp only [noCont, Na.erase, NanoMain.callsLt, Bool.and_eq_true] at h h'
    simp [ncs, ncs_of hnm a h.1.1.1 h'.1.1.1, ncs_of hnm b h.1.1.2 h'.1.1.2, ncs_of hnm t h.1.2 h'.1.2,
      ncs_of hnm e h.2 h'.2]
  | .letE _ _ _ v b, h, h' => by
    simp only [noCont, Na.erase, NanoMain.callsLt, Bool.and_eq_true] at h h'
    simp [ncs, ncs_of hnm v h.1 h'.1, ncs_of hnm b h.2 h'.2]
  | .pair cs, h, h' => by
    simp only [noCont, Na.erase, NanoMain.callsLt] at h h'
    simpa [ncs] using ncsL_of hnm cs h h'
  | .call i as, h, h' => by
    simp only [noCont, Na.erase, NanoMain.callsLt, Bool.and_eq_true, decide_eq_true_eq] at h h'
    simp only [ncs, Bool.and_eq_true]
    refine ⟨?_, ncsL_of hnm as h h'.2⟩
    unfold ncalls
    rcases hd : cx.defs[i]? with _ | d
    · rfl
    · simpa using hnm i d h'.1 hd
  | .prim _ as, h, h' => by
    simp only [noCont, Na.erase, NanoMain.callsLt] at h h'
    simpa [ncs] using ncsL_of hnm as h h'
  | .loop z s, h, h' => by
    simp only [noCont, Na.erase, NanoMain.callsLt, Bool.and_eq_true] at h h'
    simp [ncs, ncs_of hnm z h.1 h'.1, ncs_of hnm s h.2 h'.2]
  | .cont _, h, _ => by simp [noCont] at h
theorem ncsL_of {cx : ExprSpec.Cx} {k : Nat}
    (hnm : ∀ i d, i < k → cx.defs[i]? = some d → nameS d.name ≠ cx.self.1) :
    ∀ bs : List Na, noContL bs = true → NanoMain.callsLtL k (Na.eraseL bs) = true → ncsL cx bs = true
  | [], _, _ => by simp [ncsL]
  | a :: as, h, h' => by
    simp only [noContL, Na.eraseL, NanoMain.callsLtL, Bool.and_eq_true] at h h'
    simp [ncsL, ncs_of hnm a h.1 h'.1, ncsL_of hnm as h.2 h'.2]
end

theorem emitAllL_noContZ {ds : List DefI} : ∀ {i : Nat} {ns : List (List Nat)} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAllL ds i ns as st = some o →
    (∀ da ∈ as, ∀ z s, da.body = .loop z s → ncN z = true) →
    ∀ j, j < as.length → ∃ di ty v nat b, ds[i + j]? = some di ∧
      o[j]? = some (nameS di.name, ty, v) ∧ emitDef ds nat di b = some (ty, v) ∧
      (∃ da, as[j]? = some da ∧ b.erase = da.body) ∧
      ∀ z s : Na, b = .loop z s → noCont z = true
  | _, _, [], ([], []), o, h, _ => by simp [emitAllL] at h; subst h; simp
  | _, _, [], (_ :: _, _), o, h, _ => by simp [emitAllL] at h
  | _, _, [], ([], _ :: _), o, h, _ => by simp [emitAllL] at h
  | _, [], _ :: _, _, o, h, _ => by simp [emitAllL] at h
  | i, n :: ns, da :: as, st, o, h, hd => by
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
    intro j hj
    cases j with
    | zero =>
      exact ⟨di, t, v, _, b, by simpa using h2, rfl, h3, ⟨da, by simp, ExprSpec.annot_erase _ _ _ _ h1⟩,
        noCont_of_erase (ExprSpec.annot_erase _ _ _ _ h1) (hd da (List.mem_cons_self ..))⟩
    | succ j =>
      obtain ⟨di', ty', v', nat', b', e1, e2, e3, ⟨da', e5, e6⟩, e4⟩ :=
        emitAllL_noContZ h4 (fun da' hm => hd da' (List.mem_cons_of_mem _ hm)) j (by simpa using hj)
      exact ⟨di', ty', v', nat', b', by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2, e3,
        ⟨da', by simpa using e5, e6⟩, e4⟩

theorem getElem?_name_ne {o : List (String × X × X)} (hnd : (o.map (·.1)).Nodup) {i j : Nat} {a b : String × X × X}
    (hij : i < j) (hi : o[i]? = some a) (hj : o[j]? = some b) : a.1 ≠ b.1 := by
  intro heq
  have hlen := (List.getElem?_eq_some_iff.mp hi).1
  have := hnd.eq_of_getElem?_eq (i := i) (j := j) (by simpa using hlen) (by simp [List.getElem?_map, hi, hj, heq])
  omega

/-- the top-level table: def `j`'s annotated body is a `D` line of `emitDef`; when it is a loop, its zero arm has no
CONTINUE and no self-call (`ncs` in the def's own `Cx`) -/
theorem emitAllL_ncs {toks : List Tok} {ds : List DefI} {as : List DefA} {ns : List (List Nat)} {st : Sd}
    {o : List (String × X × X)}
    (hpd : pDefs (8 * toks.length + 8) (toks.length + 1) [] toks = some (ds, as))
    (he' : emitAllL ds 0 ns as st = some o) (hnd : (o.map (·.1)).Nodup) :
    ∀ j, j < as.length → ∃ di ty v nat b, ds[j]? = some di ∧ o[j]? = some (nameS di.name, ty, v) ∧
      emitDef ds nat di b = some (ty, v) ∧ ∀ z s : Na, b = .loop z s → noCont z = true ∧
        ncs (ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat) z = true := by
  intro j hjl
  obtain ⟨hl, hsp⟩ := Bridge.Gen.XshProg.emitAllL_spec he'
  obtain ⟨di, ty', v', nat, b, e1, e2, e3, ⟨da, hda, hera⟩, e4⟩ :=
    emitAllL_noContZ he' (pDefs_loop _ _ _ _ hpd) j hjl
  simp only [Nat.zero_add] at e1
  refine ⟨di, ty', v', nat, b, e1, e2, e3, fun z s hb => ?_⟩
  have hz := e4 z s hb
  subst hb
  have hso := ParSpec.pDefs_selfOK _ _ _ _ _ _ hpd j da hda
  simp only [List.length_nil, Nat.zero_add] at hso
  have hlt : NanoMain.callsLt j z.erase = true := by
    simp only [Na.erase] at hera
    unfold NanoMain.SelfOK at hso
    rw [← hera] at hso
    simp only [Bool.and_eq_true] at hso
    exact hso.1
  have hnm : ∀ i d, i < j → ds[i]? = some d → nameS d.name ≠ nameS di.name := by
    intro i d hi hd
    have hil : i < as.length := by omega
    obtain ⟨d', ty2, v2, nat2, b2, f1, f2, f3⟩ := hsp i hil
    simp only [Nat.zero_add] at f1
    rw [hd] at f1; cases f1
    exact getElem?_name_ne hnd hi f2 e2
  exact ⟨hz, ncs_of (cx := ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res
      (di.params.head? == some Ps.fuel) nat) (k := j) hnm z hz hlt⟩

/-- every def the front end emits is a `D` line of `emitDef` on some annotated body; when that body is a loop, its zero
arm has no CONTINUE (`noCont z`) and no self-call, and the emitted value `v` does not mention the fuel in either loop
body. -/
theorem emitXs_noFuel {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ (j : Nat) (n : String) (ty v : X), o[j]? = some (n, ty, v) → ∃ (ds : List DefI) (di : DefI) (nat : Nat → Bool) (b : Na),
      emitDef ds nat di b = some (ty, v) ∧
      ∀ z s : Na, b = .loop z s → noCont z = true ∧
        ∃ zx sx, v = lamX di.params (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
          .bv ((binders 0 di.params []).length - 1), zx, .lam (.c "Nat" []) sx]) ∧
        mentions ((binders 0 di.params []).length - 1) zx = false ∧
        mentions (binders 0 di.params []).length sx = false := by
  obtain ⟨_t0, _ts, toks, ds, as, _h1, _h0, _h2, hpd, _hn, he, hnd, _⟩ := Bridge.Gen.XshProg.emitXs_inv h
  intro j n ty v hj
  have he' : emitAllL ds 0 (as.map (natList (as.map (·.kind)) (as.map (·.nres)))) as (sideLets toks, sideNils toks) = some o := he
  obtain ⟨hl, -⟩ := Bridge.Gen.XshProg.emitAllL_spec he'
  have hjl : j < as.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega
  obtain ⟨di, ty', v', nat, b, e1, e2, e3, e4⟩ := emitAllL_ncs hpd he' hnd j hjl
  rw [hj] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨-, rfl, rfl⟩ := e2
  refine ⟨ds, di, nat, b, e3, fun z s hb => ?_⟩
  obtain ⟨hz, hc⟩ := e4 z s hb
  subst hb
  exact ⟨hz, emitDef_noFuel e3 hc⟩

end Bridge.Gen.NoContZ
