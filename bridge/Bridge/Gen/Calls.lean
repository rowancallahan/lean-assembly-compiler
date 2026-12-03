import Bridge.Gen.XshProg
import Bridge.Gen.NoContZ

namespace Bridge.Gen.Calls
open ExprSpec ParSpec Bridge.Gen.NoFuel Bridge.Gen.NoContZ

/-! ## parser side: the ids of the `.call` nodes of an `Nd` -/
mutual
def callIds : Nd → List Nat
  | .const _ | .loc _ _ => []
  | .bin _ a b => callIds a ++ callIds b
  | .ite _ a b t e => callIds a ++ callIds b ++ callIds t ++ callIds e
  | .letE _ _ v b => callIds v ++ callIds b
  | .pair cs => callIdsL cs
  | .call i as => i :: callIdsL as
  | .prim _ as => callIdsL as
  | .loop z s => callIds z ++ callIds s
  | .cont e => callIds e
def callIdsL : List Nd → List Nat
  | [] => []
  | a :: as => callIds a ++ callIdsL as
end

/-- every call id is below `n` -/
def Lt (n : Nat) (x : Nd) : Prop := ∀ i ∈ callIds x, i < n

theorem LtL_iff (n : Nat) : ∀ l : List Nd, (∀ i ∈ callIdsL l, i < n) ↔ ∀ a ∈ l, Lt n a
  | [] => by simp [callIdsL]
  | a :: as => by simp [callIdsL, LtL_iff n as, Lt, or_imp, forall_and]

@[simp] theorem Lt_const (n : Nat) (v : UInt64) : Lt n (.const v) := by simp [Lt, callIds]
@[simp] theorem Lt_loc (n s w : Nat) : Lt n (.loc s w) := by simp [Lt, callIds]
@[simp] theorem Lt_bin (n op : Nat) (a b : Nd) : Lt n (.bin op a b) ↔ Lt n a ∧ Lt n b := by
  simp [Lt, callIds, or_imp, forall_and]
@[simp] theorem Lt_ite (n c : Nat) (a b t e : Nd) : Lt n (.ite c a b t e) ↔ Lt n a ∧ Lt n b ∧ Lt n t ∧ Lt n e := by
  simp [Lt, callIds, or_imp, forall_and, and_assoc]
@[simp] theorem Lt_letE (n s w : Nat) (v b : Nd) : Lt n (.letE s w v b) ↔ Lt n v ∧ Lt n b := by
  simp [Lt, callIds, or_imp, forall_and]
@[simp] theorem Lt_pair (n : Nat) (cs : List Nd) : Lt n (.pair cs) ↔ ∀ a ∈ cs, Lt n a := by
  simp [Lt, callIds, LtL_iff]
@[simp] theorem Lt_call (n i : Nat) (as : List Nd) : Lt n (.call i as) ↔ i < n ∧ ∀ a ∈ as, Lt n a := by
  simp [Lt, callIds, LtL_iff]
@[simp] theorem Lt_prim (n p : Nat) (as : List Nd) : Lt n (.prim p as) ↔ ∀ a ∈ as, Lt n a := by
  simp [Lt, callIds, LtL_iff]
@[simp] theorem Lt_loop (n : Nat) (z s : Nd) : Lt n (.loop z s) ↔ Lt n z ∧ Lt n s := by
  simp [Lt, callIds, or_imp, forall_and]
@[simp] theorem Lt_cont (n : Nat) (e : Nd) : Lt n (.cont e) ↔ Lt n e := by simp [Lt, callIds]

theorem Lt_dropInp {n : Nat} (ps : List Ps) (as : List Nd) (h : ∀ a ∈ as, Lt n a) :
    ∀ a ∈ dropInp ps as, Lt n a := by
  intro a ha
  simp only [dropInp, List.mem_filterMap] at ha
  obtain ⟨⟨p, b⟩, hm, hb⟩ := ha
  have := h b (List.of_mem_zip hm).2
  cases p <;> simp at hb <;> subst hb <;> exact this

theorem Lt_mkPairFlat {n : Nat} (cs : List Nd) (h : ∀ a ∈ cs, Lt n a) : Lt n (mkPairFlat cs) := by
  match cs with
  | [c] => simpa [mkPairFlat] using h
  | [] => simp [mkPairFlat]
  | a :: b :: r => simpa [mkPairFlat] using h

theorem findDef_lt {defs : List DefI} {n : List Nat} {id : Nat} {d : DefI} (h : findDef defs n = some (id, d)) :
    id < defs.length := by
  simp only [findDef, Option.map_eq_some_iff] at h
  obtain ⟨⟨e, i⟩, hf, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  have := List.mem_of_find?_eq_some hf
  have := List.mem_zipIdx this
  simp at this
  omega

macro "fixf" : tactic => `(tactic| try (have hff := Nat.succ.inj ‹_ + 1 = Nat.succ _›; subst hff))

theorem pCalls (f : Nat) :
    (∀ cx tl ts nx r, pExpr f cx tl ts nx = some r → Lt cx.defs.length r.1) ∧
    (∀ cx tl m ts nx r, pBin f cx tl m ts nx = some r → Lt cx.defs.length r.1) ∧
    (∀ cx m a ta ts nx r, Lt cx.defs.length a → pLoop f cx m a ta ts nx = some r → Lt cx.defs.length r.1) ∧
    (∀ cx tl ts nx r, pApp f cx tl ts nx = some r → Lt cx.defs.length r.1) ∧
    (∀ cx n ts nx r, pCallDef f cx n ts nx = some r → Lt cx.defs.length r.1) ∧
    (∀ cx ps ts nx r, pArgs f cx ps ts nx = some r → ∀ p ∈ r.1, Lt cx.defs.length p.1) ∧
    (∀ cx tl ts nx r, pAtom f cx tl ts nx = some r → Lt cx.defs.length r.1) ∧
    (∀ cx ts nx r, pTup f cx ts nx = some r → Lt cx.defs.length r.1) := by
  induction f with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [pExpr, pBin, pLoop, pApp, pCallDef, pArgs, pAtom, pTup]
  | succ f ih =>
    obtain ⟨ihE, ihB, ihL, ihA, ihC, ihAr, ihAt, ihT⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro cx tl ts nx r h
      unfold pExpr at h
      split at h
      · simp at h
      · fixf
        obtain ⟨⟨v, tv, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have hv := ihE _ _ _ _ _ h1
        split at h
        · obtain ⟨⟨b, tb, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have hb := ihE _ _ _ _ _ h3
          simp_all
        · simp at h
      · fixf
        obtain ⟨⟨v, tv, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have hv := ihE _ _ _ _ _ h1
        split at h
        · obtain ⟨⟨b, tb, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have hb := ihE _ _ _ _ _ h3
          simp_all
        · simp at h
      · fixf
        obtain ⟨⟨a, ta, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have ha := ihB _ _ _ _ _ _ h1
        split at h
        · split at h
          · obtain ⟨⟨b, tb, r3, nx2⟩, h3, h⟩ := Option.bind_eq_some_iff.1 h
            try dsimp only at h
            have hb := ihB _ _ _ _ _ _ h3
            split at h
            · obtain ⟨⟨t, tt, r5, nx3⟩, h5, h⟩ := Option.bind_eq_some_iff.1 h
              try dsimp only at h
              have ht := ihE _ _ _ _ _ h5
              split at h
              · obtain ⟨⟨e, te, r7, nx4⟩, h7, h⟩ := Option.bind_eq_some_iff.1 h
                try dsimp only at h
                have he := ihE _ _ _ _ _ h7
                obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
                simp_all
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · fixf
        exact ihB _ _ _ _ _ _ h
    · intro cx tl m ts nx r h
      unfold pBin at h
      · obtain ⟨⟨a, ta, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have ha := ihA _ _ _ _ _ h1
        split at h
        · split at h
          · obtain ⟨⟨a', ta', r', nx'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
            try dsimp only at h
            exact ihL _ _ _ _ _ _ _ (ihA _ _ _ _ _ h2) h
          · exact ihL _ _ _ _ _ _ _ ha h
        · exact ihL _ _ _ _ _ _ _ ha h
    · intro cx m a ta ts nx r ha h
      unfold pLoop at h
      split at h
      · split at h
        · split at h
          · cases h; exact ha
          · split at h
            · split at h
              · split at h
                · exact ihL _ _ _ _ _ _ _ (by simp [ha]) h
                · simp at h
              · obtain ⟨⟨b, tb, r', nx'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
                try dsimp only at h
                have hb := ihB _ _ _ _ _ _ h2
                split at h
                · exact ihL _ _ _ _ _ _ _ (by simp [ha, hb]) h
                · simp at h
            · simp at h
        · cases h; exact ha
      · cases h; exact ha
    · intro cx tl ts nx r h
      unfold pApp at h
      split at h
      · simp at h
      · fixf
        split at h
        · obtain ⟨⟨as, r1, nx1⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have := ihAr _ _ _ _ _ h1
          simp only [Lt_prim]
          apply Lt_dropInp
          simpa using this
        · exact ihAt _ _ _ _ _ h
      · fixf
        split at h
        · exact ihAt _ _ _ _ _ h
        · split at h
          · split at h
            · split at h
              · split at h
                · split at h
                  · obtain ⟨⟨as, r2, nx2⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
                    try dsimp only at h
                    have := ihAr _ _ _ _ _ h1
                    split at h
                    · simp at h
                    · obtain rfl := Option.some.inj h
                      simp only [Lt_cont]
                      apply Lt_mkPairFlat
                      apply Lt_dropInp
                      simpa using this
                  · simp at h
                · simp at h
              · simp at h
            · exact ihC _ _ _ _ _ h
          · exact ihC _ _ _ _ _ h
      · fixf
        exact ihAt _ _ _ _ _ h
    · intro cx n ts nx r h
      unfold pCallDef at h
      split at h
      · obtain ⟨⟨as, r1, nx1⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := ihAr _ _ _ _ _ h1
        simp only [Lt_call]
        refine ⟨findDef_lt (by assumption), Lt_dropInp _ _ ?_⟩
        simpa using this
      · simp at h
    · intro cx ps ts nx r h
      unfold pArgs at h
      split at h
      · simp at h
      · cases h; simp
      · fixf
        obtain ⟨⟨a, ta, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have ha := ihAt _ _ _ _ _ h1
        split at h
        · obtain ⟨⟨as, r2, nx2⟩, h2, rfl⟩ := Option.map_eq_some_iff.1 h
          have := ihAr _ _ _ _ _ h2
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ha
          · exact this p hp
        · simp at h
    · intro cx tl ts nx r h
      unfold pAtom at h
      split at h
      · simp at h
      · obtain rfl := Option.some.inj h; simp
      · obtain rfl := Option.some.inj h; simp
      · obtain rfl := Option.some.inj h; simp
      · fixf
        split at h
        · obtain rfl := Option.some.inj h; simp
        · obtain rfl := Option.some.inj h; simp
        · simp at h
        · split at h
          · split at h
            · obtain rfl := Option.some.inj h; simp [findDef_lt (by assumption)]
            · simp at h
          · simp at h
      · fixf
        obtain ⟨⟨e, t, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have he := ihE _ _ _ _ _ h1
        split at h
        · obtain rfl := Option.some.inj h; exact he
        · obtain ⟨⟨e1, t1, r1', nx1'⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
          try dsimp only at h
          have he1 := ihE _ _ _ _ _ h2
          split at h
          · obtain ⟨⟨tl', st, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
            have := ihT _ _ _ _ h3
            simp [he1, this]
          · simp at h
        · simp at h
      · simp at h
    · intro cx ts nx r h
      unfold pTup at h
      split at h
      · simp at h
      · fixf
        obtain ⟨⟨e, t, r1, nx1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at h
        have he := ihE _ _ _ _ _ h1
        split at h
        · obtain rfl := Option.some.inj h; exact he
        · obtain ⟨⟨rest, sr, r3, nx3⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 h
          have := ihT _ _ _ _ h3
          simp [he, this]
        · simp at h
      · simp at h


/-- the arms of a def body: a loop's zero arm has no CONTINUE (the parser parses it with no self), a plain body has none -/
def armsOk : Nd → Prop
  | .loop z _ => ncN z = true
  | b => ncN b = true

theorem armsOk_of_ncN {b : Nd} (h : ncN b = true) : armsOk b := by
  cases b <;> simp_all [armsOk, ncN]

theorem pDef_calls (fuel : Nat) (defs : List DefI) (ts : List Tok) {di : DefI} {da : DefA} {r : List Tok}
    (h : pDef fuel defs ts = some (di, da, r)) : da.id = defs.length ∧ Lt defs.length da.body ∧ armsOk da.body := by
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
                have hzl := (pCalls fuel).1 _ _ _ _ _ h4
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
                      have hs' := (pCalls fuel).1 _ _ _ _ _ h7
                      split at h
                      · split at h
                        · simp at h
                        · have h' := Option.some.inj h
                          simp only [Prod.mk.injEq] at h'
                          obtain ⟨-, rfl, -⟩ := h'
                          exact ⟨rfl, by simp only [Lt_loop]; exact ⟨hzl, hs'⟩, hz⟩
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
              have hbl := (pCalls fuel).1 _ _ _ _ _ h3
              split at h
              · simp at h
              · split at h
                · simp at h
                · have h' := Option.some.inj h
                  simp only [Prod.mk.injEq] at h'
                  obtain ⟨-, rfl, -⟩ := h'
                  exact ⟨rfl, hbl, armsOk_of_ncN hb'⟩
          · simp at h
        · simp at h
  · simp at h


/-- **parser side**: in the def list `pDefs` returns (from `defs`), def `k`'s body only calls defs with smaller ids
(self calls are CONTINUEs, not calls), and has no CONTINUE except in a loop's succ arm -/
theorem pDefs_calls (fuel : Nat) : ∀ (f : Nat) (defs : List DefI) (ts : List Tok) {ds : List DefI} {as : List DefA},
    pDefs fuel f defs ts = some (ds, as) →
    ∀ k da, as[k]? = some da → da.id = defs.length + k ∧ Lt da.id da.body ∧ armsOk da.body
  | 0, _, _, _, _, h => by simp [pDefs] at h
  | _ + 1, defs, [], ds, as, h => by simp [pDefs] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | f + 1, defs, t :: ts, ds, as, h => by
    simp only [pDefs] at h
    rcases h1 : pDef fuel defs (t :: ts) with _ | ⟨di, da, r⟩ <;> rw [h1] at h <;> simp only [Option.bind] at h
    · cases h
    rcases h2 : pDefs fuel f (defs ++ [di]) r with _ | ⟨ds', as'⟩ <;> rw [h2] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    intro k da' hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      obtain ⟨e1, e2, e3⟩ := pDef_calls fuel defs _ h1
      exact ⟨by simpa using e1, by rw [e1]; exact e2, e3⟩
    | succ k =>
      obtain ⟨e1, e2, e3⟩ := pDefs_calls fuel f _ _ h2 k da' (by simpa using hk)
      exact ⟨by simp at e1; omega, e2, e3⟩


/-! ## emitter side: the constants of an emitted term -/

/-- all constant names occurring in an `X` -/
def consts : X → List String
  | .bv _ => []
  | .c n _ => [n]
  | .app f a => consts f ++ consts a
  | .lam t b => consts t ++ consts b
  | .pi t b => consts t ++ consts b
  | .lt _ t v b => consts t ++ consts v ++ consts b
  | .nat _ => []

/-- the fragment's own constants: the names `emitXs` forbids for defs (`reserved`), plus `instDecidableEqBool`, which
`iteX` emits but `reserved` does not list -/
def fragC (n : String) : Bool := reserved n || n == "instDecidableEqBool"

/-- the constants of `x` that can be def names -/
def callNames (x : X) : List String := (consts x).filter fun n => !fragC n

theorem mem_callNames {x : X} {m : String} : m ∈ callNames x ↔ m ∈ consts x ∧ fragC m = false := by
  simp [callNames]

/-- every fixed constant the emitter produces (all but def names) -/
def FL : List String :=
  ["UInt64", "Buf", "List", "UInt8", "Nat", "Prod", "OfNat.ofNat", "instOfNatNat", "UInt64.instOfNat",
   "HAdd.hAdd", "instHAdd", "instAddUInt64", "HSub.hSub", "instHSub", "instSubUInt64", "HMul.hMul", "instHMul",
   "instMulUInt64", "HAnd.hAnd", "instHAndOfAndOp", "instAndOpUInt64", "HOr.hOr", "instHOrOfOrOp", "instOrOpUInt64",
   "HShiftLeft.hShiftLeft", "instHShiftLeftOfShiftLeft", "instShiftLeftUInt64", "HShiftRight.hShiftRight",
   "instHShiftRightOfShiftRight", "instShiftRightUInt64", "HXor.hXor", "instHXorOfXorOp", "instXorOpUInt64",
   "HDiv.hDiv", "instHDiv", "instDivUInt64", "HMod.hMod", "instHMod", "instModUInt64", "BEq.beq",
   "Std.PreorderPackage.toBEq", "Std.LinearPreorderPackage.toPreorderPackage", "Std.LinearOrderPackage.toLinearPreorderPackage",
   "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64", "instBEqOfDecidableEq", "instDecidableEqNat",
   "instDecidableEqUInt64", "ite", "Eq", "Bool", "Bool.true", "instDecidableEqBool", "LT.lt", "instLTNat",
   "instLTUInt64", "Nat.decLt", "UInt64.decLt", "Prod.casesOn", "Prod.mk", "len'", "rd", "len", "put", "bsize",
   "bget", "bset", "bpush", "List.nil", "bnew", "Nat.casesOn"]

theorem FL_frag : ∀ n ∈ FL, fragC n = true := by decide +kernel

theorem consts_apps : ∀ (xs : List X) (f : X), consts (apps f xs) = consts f ++ xs.flatMap consts
  | [], f => by simp [apps]
  | a :: as, f => by
    have := consts_apps as (.app f a)
    simp only [apps, List.foldl_cons] at this ⊢
    rw [this]; simp [consts, List.append_assoc]

theorem consts_lift : ∀ (x : X) (d k : Nat), consts (X.lift d k x) = consts x
  | .bv i, d, k => by simp [X.lift, consts]
  | .app f a, d, k => by simp [X.lift, consts, consts_lift f, consts_lift a]
  | .lam t b, d, k => by simp [X.lift, consts, consts_lift t, consts_lift b]
  | .pi t b, d, k => by simp [X.lift, consts, consts_lift t, consts_lift b]
  | .lt _ t v b, d, k => by simp [X.lift, consts, consts_lift t, consts_lift v, consts_lift b]
  | .c _ _, _, _ => rfl
  | .nat _, _, _ => rfl

theorem consts_inst (v : X) : ∀ (x : X) (k : Nat), ∀ m ∈ consts (X.inst v k x), m ∈ consts x ∨ m ∈ consts v
  | .bv i, k, m, hm => by
    simp only [X.inst] at hm
    split at hm
    · rw [consts_lift] at hm; exact Or.inr hm
    · simp [consts] at hm
  | .app f a, k, m, hm => by
    simp only [X.inst, consts, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · rcases consts_inst v f k m hm with h | h <;> simp [h]
    · rcases consts_inst v a k m hm with h | h <;> simp [h]
  | .lam t b, k, m, hm => by
    simp only [X.inst, consts, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · rcases consts_inst v t k m hm with h | h <;> simp [h]
    · rcases consts_inst v b (k + 1) m hm with h | h <;> simp [h]
  | .pi t b, k, m, hm => by
    simp only [X.inst, consts, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · rcases consts_inst v t k m hm with h | h <;> simp [h]
    · rcases consts_inst v b (k + 1) m hm with h | h <;> simp [h]
  | .lt _ t w b, k, m, hm => by
    simp only [X.inst, consts, List.mem_append] at hm ⊢
    rcases hm with (hm | hm) | hm
    · rcases consts_inst v t k m hm with h | h <;> simp [h]
    · rcases consts_inst v w k m hm with h | h <;> simp [h]
    · rcases consts_inst v b (k + 1) m hm with h | h <;> simp [h]
  | .c _ _, _, m, hm => Or.inl hm
  | .nat _, _, m, hm => by simp [X.inst, consts] at hm

theorem consts_dropHead : ∀ (x : X), ∀ m ∈ consts x.dropHead, m ∈ consts x
  | .lt nd t v b, m, hm => by
    simp only [X.dropHead] at hm
    split at hm
    · exact hm
    · rcases consts_inst (.bv 0) b.dropHead 0 m hm with h | h
      · have := consts_dropHead b m h
        simp [consts, this]
      · simp [consts] at h
  | .bv _, m, hm => hm
  | .c _ _, m, hm => hm
  | .app _ _, m, hm => hm
  | .lam _ _, m, hm => hm
  | .pi _ _, m, hm => hm
  | .nat _, m, hm => hm

/-- `x`'s constants are fragment constants, or def names among those of the calls `L`, or the loop's own name when the
term has a CONTINUE (`nc = false`) -/
def Cn (defs : List DefI) (sf : String) (L : List Nat) (nc : Bool) (x : X) : Prop :=
  ∀ m ∈ consts x, m ∈ FL ∨ (∃ i ∈ L, ∃ d, defs[i]? = some d ∧ m = nameS d.name) ∨ (m = sf ∧ nc = false)

section
variable {defs : List DefI} {sf : String} {L L' : List Nat} {nc nc' : Bool}

theorem Cn_mono {x : X} (h : Cn defs sf L nc x) (hL : ∀ i ∈ L, i ∈ L') (hn : nc' = true → nc = true) :
    Cn defs sf L' nc' x := by
  intro m hm
  rcases h m hm with h | ⟨i, hi, h⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨i, hL i hi, h⟩)
  · refine Or.inr (Or.inr ⟨h1, ?_⟩)
    cases hc : nc' with
    | false => rfl
    | true => have := hn hc; rw [h2] at this; cases this

theorem Cn_fl {x : X} (h : ∀ m ∈ consts x, m ∈ FL) : Cn defs sf L nc x := fun m hm => Or.inl (h m hm)

theorem Cn_app {f a : X} (hf : Cn defs sf L nc f) (ha : Cn defs sf L nc a) : Cn defs sf L nc (.app f a) := by
  intro m hm
  simp only [consts, List.mem_append] at hm
  rcases hm with hm | hm
  · exact hf m hm
  · exact ha m hm

theorem Cn_lam {t b : X} (ht : Cn defs sf L nc t) (hb : Cn defs sf L nc b) : Cn defs sf L nc (.lam t b) := by
  intro m hm
  simp only [consts, List.mem_append] at hm
  rcases hm with hm | hm
  · exact ht m hm
  · exact hb m hm

theorem Cn_lt {nd : Bool} {t v b : X} (ht : Cn defs sf L nc t) (hv : Cn defs sf L nc v) (hb : Cn defs sf L nc b) :
    Cn defs sf L nc (.lt nd t v b) := by
  intro m hm
  simp only [consts, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact ht m hm
  · exact hv m hm
  · exact hb m hm

theorem Cn_apps {f : X} {xs : List X} (hf : Cn defs sf L nc f) (hx : ∀ y ∈ xs, Cn defs sf L nc y) :
    Cn defs sf L nc (apps f xs) := by
  intro m hm
  rw [consts_apps] at hm
  simp only [List.mem_append, List.mem_flatMap] at hm
  rcases hm with hm | ⟨y, hy, hm⟩
  · exact hf m hm
  · exact hx y hy m hm

theorem Cn_c (n : String) (ls : List Nat) (hn : n ∈ FL) : Cn defs sf L nc (.c n ls) := by
  intro m hm
  simp only [consts, List.mem_singleton] at hm
  subst hm; exact Or.inl hn

theorem Cn_shTy : ∀ s : Sh, Cn defs sf L nc (shTy s)
  | .uw | .bf | .ls | .nt => by
    intro m hm; simp [shTy, U, consts] at hm; rcases hm with rfl | rfl | rfl <;> simp [FL]
  | .p a b => by
    simp only [shTy]
    refine Cn_apps (Cn_c _ _ (by simp [FL])) ?_
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact Cn_shTy _

end

section
variable {defs : List DefI} {sf : String} {L : List Nat} {nc : Bool}

theorem Cn_lit (s : Sh) (k : Nat) : Cn defs sf L nc (lit s k) := by
  apply Cn_fl
  intro m hm
  unfold lit at hm
  split at hm <;> simp [consts_apps, consts, U] at hm <;> rcases hm with rfl | rfl | rfl | rfl <;> simp [FL]

theorem Cn_binX (op : Nat) {a b : X} (ha : Cn defs sf L nc a) (hb : Cn defs sf L nc b) :
    Cn defs sf L nc (binX op a b) := by
  unfold binX
  split
  rename_i f i j heq
  have hF : f ∈ FL ∧ i ∈ FL ∧ j ∈ FL := by
    revert heq
    split <;> (intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; decide)
  simp_all +decide [Cn, consts_apps, consts, U, or_imp]

theorem Cn_iteX (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X} (ha : Cn defs sf L nc a) (hb : Cn defs sf L nc b)
    (ht : Cn defs sf L nc t) (he : Cn defs sf L nc e) : Cn defs sf L nc (iteX r n cmp a b t e) := by
  have ha' : Cn defs sf L nc a.dropHead := fun m hm => ha m (consts_dropHead _ m hm)
  have hb' : Cn defs sf L nc b.dropHead := fun m hm => hb m (consts_dropHead _ m hm)
  have hs := Cn_shTy (defs := defs) (sf := sf) (L := L) (nc := nc) r
  unfold iteX
  dsimp only
  by_cases hc : cmp = 1 <;> cases n <;> simp_all +decide [Cn, consts_apps, consts, U, or_imp, ExprSpec.beqInstU, ExprSpec.apps]

end

section
variable (cx : ExprSpec.Cx)

/-- what an emitted node's constants are: fragment constants, defs among its calls (`callIds` of its erasure, resolved
in `cx.defs`), and the loop's own name when it has a CONTINUE -/
def EP (e : Na) : Prop :=
  ∀ bs exp x os, emit cx bs exp e = some (x, os) → Cn cx.defs cx.self.1 (callIds e.erase) (noCont e) x

def AP (as : List Na) : Prop :=
  ∀ bs ps xs, args cx bs ps as = some xs → ∀ y ∈ xs, Cn cx.defs cx.self.1 (callIdsL (Na.eraseL as)) (noContL as) y

variable {cx}

theorem inpX_nil {bs : Bs} {x : X} (h : inpX bs = some x) : consts x = [] := by
  simp only [inpX, Option.map_eq_some_iff] at h
  obtain ⟨i, -, rfl⟩ := h
  rfl

theorem Cn_inpX {bs : Bs} {x : X} (h : inpX bs = some x) {defs sf L nc} : Cn defs sf L nc x := by
  intro m hm; rw [inpX_nil h] at hm; cases hm

theorem const_case (v : UInt64) : EP cx (.const v) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact Cn_lit _ _

theorem loc_case (sl w : Nat) : EP cx (.loc sl w) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : findSlot sl bs with _ | ⟨i, sh⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · cases h; intro m hm; simp [consts] at hm
  · cases h

theorem bin_case {op : Nat} {a b : Na} (iha : EP cx a) (ihb : EP cx b) : EP cx (.bin op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact Cn_binX _ (Cn_mono (iha _ _ _ _ h1) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
      (Cn_mono (ihb _ _ _ _ h2) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
  · cases h

theorem ite_case {c : Nat} {a b t e : Na} (iha : EP cx a) (ihb : EP cx b) (iht : EP cx t)
    (ihe : EP cx e) : EP cx (.ite c a b t e) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hn : (natE cx.nat bs a && natE cx.nat bs b) = n at h
  generalize ho : (if n = true then Sh.nt else Sh.uw) = o at h
  rcases h1 : emit cx bs (some o) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some o) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;>
    simp only at h
  · cases h
  rcases h3 : emit cx bs exp t with _ | ⟨xt, st⟩ <;> rw [h3] at h <;> simp only at h
  · cases h
  rcases h4 : emit cx bs exp e with _ | ⟨xe, se⟩ <;> rw [h4] at h <;> simp only at h
  · cases h
  rcases hr : (exp <|> st <|> se) with _ | r <;> rw [hr] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact Cn_iteX _ _ _ (Cn_mono (iha _ _ _ _ h1) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
      (Cn_mono (ihb _ _ _ _ h2) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
      (Cn_mono (iht _ _ _ _ h3) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
      (Cn_mono (ihe _ _ _ _ h4) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
  · cases h

theorem let_case {pr : Bool} {sl w : Nat} {v b : Na} (ihv : EP cx v) (ihb : EP cx b) :
    EP cx (.letE pr sl w v b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  generalize hv : (if (!pr && cx.nat sl && natE cx.nat bs v) = true then some Sh.nt else none) = ev at h
  rcases h1 : emit cx bs ev v with _ | ⟨vx, vs⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases vs with _ | vsh <;> simp only at h
  · cases h
  have hvx := Cn_mono (L' := callIds (Na.letE pr sl w v b).erase) (nc' := noCont (.letE pr sl w v b)) (ihv _ _ _ _ h1) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont])
  split at h
  · cases h
  cases pr with
  | true =>
    simp only [ite_true] at h
    rcases vsh with _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at h
    all_goals try cases h
    rcases h2 : emit cx ((sl + l.width, .sh r) :: (sl, .sh l) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;>
      simp only at h
    · cases h
    rcases hR : (exp <|> bsh) with _ | R <;> rw [hR] at h <;> simp only at h
    · cases h
    split at h
    · cases h
      have hb := Cn_mono (L' := callIds (Na.letE true sl w v b).erase) (nc' := noCont (.letE true sl w v b)) (ihb _ _ _ _ h2) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont])
      refine Cn_apps (Cn_c _ _ (by simp [FL])) ?_
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact Cn_shTy _
      · exact Cn_shTy _
      · exact Cn_lam (Cn_shTy _) (Cn_shTy _)
      · exact hvx
      · exact Cn_lam (Cn_shTy _) (Cn_lam (Cn_shTy _) hb)
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h2 : emit cx ((sl, .sh vsh) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb := Cn_mono (L' := callIds (Na.letE false sl w v b).erase) (nc' := noCont (.letE false sl w v b)) (ihb _ _ _ _ h2) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont])
    exact Cn_lt (Cn_shTy _) hvx hb

theorem pair_case {a b : Na} (iha : EP cx a) (ihb : EP cx b) : EP cx (.pair [a, b]) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (expSplit exp).1 a with _ | ⟨ax, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (expSplit exp).2 b with _ | ⟨bx, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases sa with _ | A <;> simp only at h
  · cases h
  rcases sb with _ | B <;> simp only at h
  · cases h
  split at h
  · cases h
    have ha := Cn_mono (L' := callIds (Na.pair [a, b]).erase) (nc' := noCont (.pair [a, b])) (iha _ _ _ _ h1) (by intro i hi; simp [Na.erase, Na.eraseL, callIds, callIdsL, hi]) (by simp_all [noCont, noContL])
    have hb := Cn_mono (L' := callIds (Na.pair [a, b]).erase) (nc' := noCont (.pair [a, b])) (ihb _ _ _ _ h2) (by intro i hi; simp [Na.erase, Na.eraseL, callIds, callIdsL, hi]) (by simp_all [noCont, noContL])
    refine Cn_apps (Cn_c _ _ (by simp [FL])) ?_
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact Cn_shTy _
    · exact Cn_shTy _
    · exact ha
    · exact hb
  · cases h

theorem pair_other {cs : List Na} (hc : cs.length ≠ 2) : EP cx (.pair cs) := by
  intro bs exp x os h
  match cs, hc with
  | [], _ => simp [emit] at h
  | [_], _ => simp [emit] at h
  | _ :: _ :: _ :: _, _ => simp [emit] at h

theorem call_case {i : Nat} {as : List Na} (ih : AP cx as) (iht : ∀ a0 rest, as = a0 :: rest → AP cx rest) :
    EP cx (.call i as) := by
  intro bs exp x os h
  unfold emit at h
  simp only [bind, Option.bind] at h
  rcases h1 : cx.defs[i]? with _ | d <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · -- G5 self-call: the def applied to the fuel binder and the rest
    split at h
    · cases h
    cases as with
    | nil => simp [emitSelf] at h
    | cons a0 rest =>
      simp only [emitSelf] at h
      split at h
      · cases h
      rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      rcases hb : bs[fi]? with _ | b <;> rw [hb] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      split at h
      · cases h
      rcases h2 : args cx bs (d.params.drop 1) rest with _ | xs <;> rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      refine Cn_apps ?_ ?_
      · intro m hm
        simp only [consts, List.mem_singleton] at hm
        exact Or.inr (Or.inl ⟨i, by simp [Na.erase, callIds], d, h1, hm⟩)
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · intro m hm; simp [consts] at hm
        · exact Cn_mono (iht a0 rest rfl _ _ _ h2 y hy)
            (by intro i hi; simp [Na.erase, Na.eraseL, callIds, callIdsL, hi]) (by simp_all [noCont, noContL])
  rcases h2 : args cx bs d.params as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  refine Cn_apps ?_ (fun y hy => Cn_mono (ih _ _ _ h2 y hy) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
  intro m hm
  simp only [consts, List.mem_singleton] at hm
  exact Or.inr (Or.inl ⟨i, by simp [Na.erase, callIds], d, h1, hm⟩)

theorem prim_case {p : Nat} {as : List Na} (ih : AP cx as) : EP cx (.prim p as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at h
  simp only at h
  rcases h2 : args cx bs ps as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  refine Cn_apps ?_ (fun y hy => Cn_mono (ih _ _ _ h2 y hy) (by intro i hi; simp [Na.erase, callIds, hi]) (by simp_all [noCont]))
  apply Cn_c
  have : (primInfo p).1 ∈ FL := by
    unfold primInfo; split <;> simp [FL]
  rw [hpi] at this; exact this

theorem nil_case (lst : Bool) : EP cx (.nil lst) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq] at h
  cases lst
  · simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Cn_c _ _ (by simp [FL])
  · simp only [ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact Cn_app (Cn_c _ _ (by simp [FL])) (Cn_c _ _ (by simp [FL]))

theorem loop_case (z s : Na) : EP cx (.loop z s) := by
  intro bs exp x os h
  simp [emit] at h

theorem cont_case {e : Na} (ihe : EP cx e) (hcs : ∀ cs, e = .pair cs → AP cx cs) :
    EP cx (.cont e) := by
  intro bs exp x os h
  unfold emit at h
  split at h
  · cases h
  rcases hself : cx.self with ⟨n, sps⟩
  rw [hself] at h; simp only at h
  simp only [bind, Option.bind] at h
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> simp only at h
  · cases h
  have key : ∀ L nc x, Cn cx.defs cx.self.1 L nc x → Cn cx.defs n L nc x := by
    intro L nc x h; rw [hself] at h; exact h
  have hsf : Cn cx.defs n (callIds (Na.cont e).erase) (noCont (.cont e)) (.c n []) := by
    intro m hm
    simp only [consts, List.mem_singleton] at hm
    subst hm
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hbv : ∀ i, Cn cx.defs n (callIds (Na.cont e).erase) (noCont (.cont e)) (.bv i) := by
    intro i m hm; simp [consts] at hm
  split at h
  · rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at h <;> simp only at h
    · cases h
    rcases hee : emit cx bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hxe : Cn cx.defs n (callIds (Na.cont e).erase) (noCont (.cont e)) xe :=
      key _ _ _ (Cn_mono (ihe _ _ _ _ hee) (by intro i hi; simpa [Na.erase, callIds] using hi) (by simp [noCont]))
    refine Cn_apps hsf ?_
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hbv _
    · obtain ⟨q, _, hq⟩ := mapM_mem hm y hy
      by_cases hqi : (q == .inp) = true
      · rw [if_pos hqi] at hq; exact Cn_inpX hq
      · rw [if_neg hqi] at hq; cases hq; exact hxe
  · cases e with
    | pair cs =>
      simp only at h
      rcases ha : args cx bs sps cs with _ | xs <;> rw [ha] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := hcs cs rfl _ _ _ ha
      refine Cn_apps hsf ?_
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hbv _
      · exact key _ _ _ (Cn_mono (this y hy) (L' := callIds (Na.cont (.pair cs)).erase) (nc' := noCont (.cont (.pair cs))) (by intro i hi; simpa [Na.erase, callIds] using hi) (by simp [noCont]))
    | _ => simp at h

theorem args_nil_case : AP cx [] := by
  intro bs ps xs h
  simp only [args] at h
  intro y hy
  have : ∀ (ps : List Ps) (xs : List X), inps bs ps = some xs → ∀ y ∈ xs, consts y = [] := by
    intro ps
    induction ps with
    | nil => intro xs h; simp [inps] at h; subst h; simp
    | cons p ps ih =>
      intro xs h
      cases p with
      | inp =>
        simp only [inps, bind, Option.bind] at h
        rcases h1 : inpX bs with _ | x <;> rw [h1] at h <;> simp only at h
        · cases h
        rcases h2 : inps bs ps with _ | r <;> rw [h2] at h <;> simp at h
        subst h
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact inpX_nil h1
        · exact ih r h2 y hy
      | fuel => simp [inps] at h
      | sh _ => simp [inps] at h
  intro m hm
  rw [this ps xs h y hy] at hm; cases hm

theorem args_cons_case {a : Na} {as : List Na} (iha : EP cx a) (ihas : AP cx as) : AP cx (a :: as) := by
  intro bs ps xs h
  have ma := fun {x : X} (hx : Cn cx.defs cx.self.1 (callIds a.erase) (noCont a) x) =>
    Cn_mono hx (L' := callIdsL (Na.eraseL (a :: as))) (nc' := noContL (a :: as))
      (by intro i hi; simp [Na.eraseL, callIdsL, hi]) (by simp_all [noContL])
  have mas := fun {x : X} (hx : Cn cx.defs cx.self.1 (callIdsL (Na.eraseL as)) (noContL as) x) =>
    Cn_mono hx (L' := callIdsL (Na.eraseL (a :: as))) (nc' := noContL (a :: as))
      (by intro i hi; simp [Na.eraseL, callIdsL, hi]) (by simp_all [noContL])
  simp only [args] at h
  rcases hl : leadInp ps with ⟨m, _ | ⟨p, ps'⟩⟩ <;> rw [hl] at h <;> simp only at h
  · cases h
  simp only [bind, Option.bind] at h
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true] at h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ma (iha _ _ _ _ h1)
    · exact mas (ihas _ _ _ h2 y hy)
  · simp only [hm, ite_false] at h
    rcases hix : inpX bs with _ | ix <;> rw [hix] at h <;> simp only at h
    · cases h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hy
    rcases hy with ⟨_, rfl⟩ | rfl | hy
    · exact Cn_inpX hix
    · exact ma (iha _ _ _ _ h1)
    · exact mas (ihas _ _ _ h2 y hy)

mutual
theorem emit_calls : ∀ e : Na, EP cx e
  | .const v => const_case v
  | .loc sl w => loc_case sl w
  | .bin _ a b => bin_case (emit_calls a) (emit_calls b)
  | .ite _ a b t e => ite_case (emit_calls a) (emit_calls b) (emit_calls t) (emit_calls e)
  | .letE _ _ _ v b => let_case (emit_calls v) (emit_calls b)
  | .pair [a, b] => pair_case (emit_calls a) (emit_calls b)
  | .pair [] => pair_other (by simp)
  | .pair [_] => pair_other (by simp)
  | .pair (_ :: _ :: _ :: _) => pair_other (by simp)
  | .call _ as => call_case (args_calls as) (fun _ rest h => by subst h; exact args_calls rest)
  | .prim _ as => prim_case (args_calls as)
  | .nil l => nil_case l
  | .loop z s => loop_case z s
  | .cont (.pair cs) => cont_case (emit_calls (.pair cs)) (fun cs' h => by cases h; exact args_calls cs)
  | .cont (.const v) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_case (emit_calls _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_case (emit_calls _) (fun _ h => by cases h)
theorem args_calls : ∀ as : List Na, AP cx as
  | [] => args_nil_case
  | a :: as => args_cons_case (emit_calls a) (args_calls as)
end

end

section
variable {defs : List DefI} {sf : String} {L : List Nat} {nc : Bool}

theorem Cn_lamX {ps : List Ps} {b : X} (hb : Cn defs sf L nc b) : Cn defs sf L nc (lamX ps b) := by
  induction ps with
  | nil => simpa [lamX] using hb
  | cons p ps ih =>
    simp only [lamX, List.foldr_cons] at ih ⊢
    exact Cn_lam (Cn_shTy _) ih

end

/-- a plain def's value only has fragment constants and its calls' names (no CONTINUE in the body) -/
theorem emitDef_calls_plain {defs : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X}
    (h : emitDef defs nat di b = some (ty, v)) (hb : ∀ z s, b ≠ .loop z s) (hn : noCont b = true) :
    Cn defs (nameS di.name) (callIds b.erase) true v := by
  unfold emitDef at h
  dsimp only at h
  generalize hcx : ExprSpec.Cx.mk defs (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h
  have conv : ∀ L nc x, Cn cx.defs cx.self.1 L nc x → Cn defs (nameS di.name) L nc x := by
    intro L nc x hx; rw [← hcx] at hx; exact hx
  cases b with
  | loop z s => exact absurd rfl (hb z s)
  | _ =>
    all_goals
      simp only [bind, Option.bind] at h
      rcases hz : emit cx (binders 0 di.params []) (some di.res) _ with _ | ⟨bx, bsh⟩ <;> rw [hz] at h <;>
        simp only at h
      all_goals first | (cases h; done) | skip
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact Cn_lamX (conv _ _ _ (Cn_mono (emit_calls _ _ _ _ _ hz) (by intro i hi; exact hi) (fun _ => hn)))
      · cases h

/-- a fuel loop's value: the zero arm calls only its calls' names (no CONTINUE); the succ arm may also name the loop -/
theorem emitDef_calls_loop {defs : List DefI} {nat : Nat → Bool} {di : DefI} {z s : Na} {ty v : X}
    (h : emitDef defs nat di (.loop z s) = some (ty, v)) (hz : noCont z = true) :
    ∃ zx sx, v = lamX di.params (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
        .bv ((binders 0 di.params []).length - 1), zx, .lam (.c "Nat" []) sx]) ∧
      Cn defs (nameS di.name) (callIds (Na.loop z s).erase) true zx ∧
      Cn defs (nameS di.name) (callIds (Na.loop z s).erase) false v := by
  unfold emitDef at h
  dsimp only at h
  generalize hcx : ExprSpec.Cx.mk defs (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h
  have conv : ∀ L nc x, Cn cx.defs cx.self.1 L nc x → Cn defs (nameS di.name) L nc x := by
    intro L nc x hx; rw [← hcx] at hx; exact hx
  split at h
  · cases h
  simp only [bind, Option.bind] at h
  rcases hz' : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz'] at h <;>
    simp only at h
  · cases h
  rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
    simp only at h
  · cases h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hzx : Cn defs (nameS di.name) (callIds (Na.loop z s).erase) true zx :=
      conv _ _ _ (Cn_mono (emit_calls _ _ _ _ _ hz') (by intro i hi; simp [Na.erase, callIds, hi]) (fun _ => hz))
    have hsx : Cn defs (nameS di.name) (callIds (Na.loop z s).erase) false sx :=
      conv _ _ _ (Cn_mono (emit_calls _ _ _ _ _ hs) (by intro i hi; simp [Na.erase, callIds, hi]) (fun h => by cases h))
    refine ⟨zx, sx, rfl, hzx, Cn_lamX (Cn_apps (Cn_c _ _ (by simp [FL])) ?_)⟩
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact Cn_lam (Cn_c _ _ (by simp [FL])) (Cn_shTy _)
    · intro m hm; simp [consts] at hm
    · exact Cn_mono hzx (fun i hi => hi) (fun h => by cases h)
    · exact Cn_lam (Cn_c _ _ (by simp [FL])) hsx
  · cases h

/-! ## the emitted table -/

/-- the def table's name at an earlier index -/
def Earlier (o : List (String × X × X)) (j : Nat) (m : String) : Prop :=
  ∃ j' < j, (o[j']?.map (·.1)) = some m

theorem emitAllL_len {ds : List DefI} : ∀ {i : Nat} {ns : List (List Nat)} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAllL ds i ns as st = some o → o.length = as.length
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
    simp [emitAllL_len h4]

theorem emitAllL_calls {ds : List DefI} : ∀ {i : Nat} {ns : List (List Nat)} {as : List DefA} {st : Sd}
    {o : List (String × X × X)}, emitAllL ds i ns as st = some o →
    (∀ da ∈ as, Lt da.id da.body ∧ armsOk da.body) →
    ∀ j, j < as.length → ∃ di ty v nat b, ds[i + j]? = some di ∧
      o[j]? = some (nameS di.name, ty, v) ∧ emitDef ds nat di b = some (ty, v) ∧
      Lt (i + j) b.erase ∧ armsOk b.erase
  | _, _, [], ([], []), o, h, _ => by simp [emitAllL] at h; subst h; simp
  | _, _, [], (_ :: _, _), o, h, _ => by simp [emitAllL] at h
  | _, _, [], ([], _ :: _), o, h, _ => by simp [emitAllL] at h
  | _, [], _ :: _, _, o, h, _ => by simp [emitAllL] at h
  | i, n :: ns, da :: as, st, o, h, hd => by
    simp only [emitAllL] at h
    split at h
    · cases h
    rename_i hid
    have hid : da.id = i := by simpa using hid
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
      have he := ExprSpec.annot_erase _ _ _ _ h1
      obtain ⟨hl, ha⟩ := hd da (List.mem_cons_self ..)
      rw [hid] at hl
      refine ⟨di, t, v, _, b, by simpa using h2, rfl, h3, ?_, ?_⟩
      · rw [he]; simpa using hl
      · rw [he]; exact ha
    | succ j =>
      obtain ⟨di', ty', v', nat', b', e1, e2, e3, e4, e5⟩ :=
        emitAllL_calls h4 (fun da' hm => hd da' (List.mem_cons_of_mem _ hm)) j (by simpa using hj)
      exact ⟨di', ty', v', nat', b', by simpa [Nat.add_assoc, Nat.add_comm 1] using e1, by simpa using e2, e3,
        by simpa [Nat.add_assoc, Nat.add_comm 1] using e4, e5⟩

/-- **emitAll side**: in the table `emitAll` builds from parsed defs `as` whose bodies only call smaller ids (and whose
CONTINUEs sit in succ arms), def `j`'s value only calls constants named by EARLIER defs; its own name occurs only when
the value is a fuel loop (`lamX ps (Nat.casesOn R f zx (fun _ => sx))`), and then only in the succ arm `sx`: every
non-fragment constant of the zero arm `zx` names an earlier def. -/
theorem emitAll_calls {ds : List DefI} {ks ws : List Nat} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (h : emitAll ds ks ws 0 as st = some o) (hp : ∀ da ∈ as, Lt da.id da.body ∧ armsOk da.body) :
    ∀ (j : Nat) (n : String) (ty v : X), o[j]? = some (n, ty, v) → ∀ m ∈ callNames v,
      Earlier o j m ∨ (m = n ∧ ∃ P R f zx sx, v = lamX P (apps (.c "Nat.casesOn" [1]) [R, f, zx, .lam (.c "Nat" []) sx]) ∧
        ∀ m' ∈ callNames zx, Earlier o j m') := by
  have he : emitAllL ds 0 (as.map (natList ks ws)) as st = some o := h
  have hlen := emitAllL_len he
  have spec := emitAllL_calls he hp
  -- the def at index `i` of `ds` (below `j`) is named by `o[i]`
  have earlier : ∀ j, ∀ b : Na, Lt j b.erase → ∀ i ∈ callIds b.erase, ∀ d, ds[i]? = some d →
      j ≤ as.length → Earlier o j (nameS d.name) := by
    intro j b hl i hi d hd hj
    have hij : i < j := hl i hi
    obtain ⟨di', ty', v', nat', b', e1, e2, -, -, -⟩ := spec i (by omega)
    rw [Nat.zero_add, hd] at e1
    cases e1
    exact ⟨i, hij, by simp [e2]⟩
  intro j n ty v hj m hm
  have hjl : j < as.length := by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega
  obtain ⟨di, ty', v', nat, b, e1, e2, e3, e4, e5⟩ := spec j hjl
  rw [hj] at e2
  rw [Nat.zero_add] at e4
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl, rfl⟩ := e2
  rw [mem_callNames] at hm
  obtain ⟨hm, hfm⟩ := hm
  have hnF : m ∉ FL := fun hx => by have := FL_frag m hx; rw [hfm] at this; cases this
  by_cases hb : ∃ z s, b = .loop z s
  · obtain ⟨z, s, rfl⟩ := hb
    have hz : noCont z = true := by
      rw [noCont_erase]
      simpa [Na.erase, armsOk] using e5
    obtain ⟨zx, sx, hv, hzx, hvc⟩ := emitDef_calls_loop e3 hz
    rcases hvc m hm with hF | ⟨i, hi, d, hd, hmd⟩ | ⟨hmn, -⟩
    · exact absurd hF hnF
    · left; subst hmd; exact earlier j _ e4 i hi d hd (Nat.le_of_lt hjl)
    · right
      refine ⟨hmn, di.params, _, _, zx, sx, hv, ?_⟩
      intro m' hm'
      rw [mem_callNames] at hm'
      obtain ⟨hm', hfm'⟩ := hm'
      have hnF' : m' ∉ FL := fun hx => by have := FL_frag m' hx; rw [hfm'] at this; cases this
      rcases hzx m' hm' with hF | ⟨i, hi, d, hd, hmd⟩ | ⟨-, h⟩
      · exact absurd hF hnF'
      · subst hmd; exact earlier j _ e4 i hi d hd (Nat.le_of_lt hjl)
      · cases h
  · have hb' : ∀ z s, b ≠ .loop z s := fun z s h => hb ⟨z, s, h⟩
    have hn : noCont b = true := by
      rw [noCont_erase]
      have hne : ∀ z s, b.erase ≠ .loop z s := by
        intro z s h'
        cases b <;> simp [Na.erase] at h' <;> exact hb' _ _ rfl
      revert e5
      cases hbe : b.erase <;> first | (intro e5; exact e5) | (intro _; exact absurd hbe (hne _ _))
    have hc := emitDef_calls_plain e3 hb' hn
    rcases hc m hm with hF | ⟨i, hi, d, hd, hmd⟩ | ⟨-, h⟩
    · exact absurd hF hnF
    · left; subst hmd; exact earlier j _ e4 i hi d hd (Nat.le_of_lt hjl)
    · cases h

/-- **every program `emitXs` accepts calls only earlier defs** (a fuel loop's succ arm may also call the loop itself).
Only this wrapper mentions `emitXs`: it threads `emitXs_inv`'s parse and emit results into `pDefs_calls` and
`emitAll_calls`. -/
theorem emitXs_calls {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ (j : Nat) (n : String) (ty v : X), o[j]? = some (n, ty, v) → ∀ m ∈ callNames v,
      Earlier o j m ∨ (m = n ∧ ∃ P R f zx sx, v = lamX P (apps (.c "Nat.casesOn" [1]) [R, f, zx, .lam (.c "Nat" []) sx]) ∧
        ∀ m' ∈ callNames zx, Earlier o j m') := by
  obtain ⟨-, -, toks, ds, as, -, -, -, hpd, -, he, -⟩ := Bridge.Gen.XshProg.emitXs_inv h
  refine emitAll_calls he ?_
  intro da hda
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hda
  obtain ⟨-, e2, e3⟩ := pDefs_calls _ _ _ _ hpd k as[k] (List.getElem?_eq_getElem hk)
  exact ⟨e2, e3⟩

/-- a constant `fragC` names is an emitter constant (`FL`), when no def name is `fragC` -/
theorem emitAll_FL {ds : List DefI} {ks ws : List Nat} {as : List DefA} {st : Sd} {o : List (String × X × X)}
    (h : emitAll ds ks ws 0 as st = some o) (hp : ∀ da ∈ as, Lt da.id da.body ∧ armsOk da.body)
    (hdef : ∀ e ∈ o, fragC e.1 = false) :
    ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∈ FL := by
  have he : emitAllL ds 0 (as.map (natList ks ws)) as st = some o := h
  have hlen := emitAllL_len he
  have spec := emitAllL_calls he hp
  have named : ∀ i d, ds[i]? = some d → i < as.length → fragC (nameS d.name) = false := by
    intro i d hd hi
    obtain ⟨di', ty', v', nat', b', e1, e2, -, -, -⟩ := spec i hi
    rw [Nat.zero_add, hd] at e1; cases e1
    exact hdef _ (List.mem_of_getElem? e2)
  intro e he' m hm hf
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
  have hjl : j < as.length := by rw [← hlen]; exact hj
  obtain ⟨di, ty', v', nat, b, e1, e2, e3, e4, e5⟩ := spec j hjl
  rw [List.getElem?_eq_getElem hj] at e2
  simp only [Option.some.injEq] at e2
  rw [e2] at hm
  rw [Nat.zero_add] at e4
  have hself : fragC (nameS di.name) = false := named j di (by rw [Nat.zero_add] at e1; exact e1) hjl
  have case : ∀ (L : List Nat) (nc : Bool), Cn ds (nameS di.name) L nc v' → (∀ i ∈ L, i < j) → m ∈ FL := by
    intro L nc hc hL
    rcases hc m hm with hF | ⟨i, hi, d, hd, hmd⟩ | ⟨hmn, -⟩
    · exact hF
    · rw [hmd, named i d hd (by have := hL i hi; omega)] at hf; cases hf
    · rw [hmn, hself] at hf; cases hf
  by_cases hb : ∃ z s, b = .loop z s
  · obtain ⟨z, s, rfl⟩ := hb
    have hz : noCont z = true := by
      rw [noCont_erase]
      simpa [Na.erase, armsOk] using e5
    obtain ⟨zx, sx, -, -, hvc⟩ := emitDef_calls_loop e3 hz
    exact case _ _ hvc e4
  · have hb' : ∀ z s, b ≠ .loop z s := fun z s h => hb ⟨z, s, h⟩
    have hn : noCont b = true := by
      rw [noCont_erase]
      have hne : ∀ z s, b.erase ≠ .loop z s := by
        intro z s h'
        cases b <;> simp [Na.erase] at h' <;> exact hb' _ _ rfl
      revert e5
      cases hbe : b.erase <;> first | (intro e5; exact e5) | (intro _; exact absurd hbe (hne _ _))
    exact case _ _ (emitDef_calls_plain e3 hb' hn) e4

/-- `fragC` agrees with `reserved` (`reserved` contains `instDecidableEqBool`) -/
theorem fragC_eq (n : String) : fragC n = reserved n := by
  unfold fragC
  by_cases h : n = "instDecidableEqBool"
  · subst h; decide
  · simp [h]

/-- **ALT-C's `hdef`**: no def name is `fragC` -/
theorem emitXs_hdef {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ o, fragC e.1 = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hres, -⟩ := Bridge.Gen.XshProg.emitXs_inv h
  intro e he; rw [fragC_eq]; exact hres e he

/-- **ALT-C's `hFL`**: every `fragC` constant of an emitted term is an emitter constant -/
theorem emitXs_FL {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ o, ∀ m ∈ consts e.2.2, fragC m = true → m ∈ FL := by
  obtain ⟨-, -, toks, ds, as, -, -, -, hpd, -, he, -⟩ := Bridge.Gen.XshProg.emitXs_inv h
  refine emitAll_FL he ?_ (emitXs_hdef h)
  intro da hda
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hda
  obtain ⟨-, e2, e3⟩ := pDefs_calls _ _ _ _ hpd k as[k] (List.getElem?_eq_getElem hk)
  exact ⟨e2, e3⟩

end Bridge.Gen.Calls




