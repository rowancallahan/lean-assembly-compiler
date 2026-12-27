/- Bridge.Close.FullLpS (PROGCK-ALT-C): the `LpPartsS` conjuncts of a loop record's `lpB` at the full table. -/
import Bridge.Close.FullLpCtx
import Bridge.Close.FullWf
import Bridge.Gen.NoContZ
import Bridge.Gen.EmitScope
import Bridge.Gen.ShapeB
import Bridge.Gen.ProgAll

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Close (renX renN renDom renameProg strip_renX)
open Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg Bridge.Gen.NoFuel Bridge.Gen.EmitScope

theorem emitDef_plain_noNC {sig : String → Option (List Sh × Sh)} {ds : List DefI} {nat : Nat → Bool} {di : DefI}
    {b : Na} {ty v : X}
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d →
      nameS d.name ∉ resNames ∧ sig (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some ((mv di.cj di.params).map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (hb : ∀ z s, b ≠ .loop z s)
    (h : emitDef ds nat di b = some (ty, v)) : ∃ bx, v = lamX (mv di.cj di.params) bx ∧ noNC bx = true := by
  unfold emitDef at h
  dsimp only at h
  generalize hcx : ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel) nat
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
  cases b with
  | loop z s => exact absurd rfl (hb z s)
  | _ =>
    all_goals
      simp only [bind, Option.bind] at h
      rcases hz : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) _ with _ | ⟨bx, bsh⟩ <;> rw [hz] at h <;>
        simp only at h
      all_goals first | (cases h; done) | skip
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨bx, rfl, (emit_ok H _ _ _ _ _ hz).1.2.1⟩
      · cases h


theorem emitXs_body_facts {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e0 ∈ o, ∃ (di : DefI) (bx : X), e0.2.1 = piX (mv di.cj di.params) (shTy di.res) ∧ e0.2.2 = lamX (mv di.cj di.params) bx ∧
      EngineLam.wfk di.params.length (tr bx) = true ∧
      (noNC bx = true ∨ ∃ zx sx, bx = ExprSpec.apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res),
          .bv (di.params.length - 1 - di.cj), zx, .lam (.c "Nat" []) sx] ∧
        mentions (di.params.length - 1 - di.cj) zx = false ∧ mentions (di.params.length - 1 - di.cj + 1) sx = false) := by
  obtain ⟨_t0, _ts, toks, ds, as, _h1, _h0, _h2, hpd, _hn, he, hnd, hres, hlen, _⟩ := Bridge.Gen.XshProg.emitXs_inv h
  have he' : emitAllL ds 0 (as.map (natList (as.map (·.kind)))) as (sideLets toks, sideNils toks)
      = some o := he
  obtain ⟨hol, hspec⟩ := emitAllL_spec he'
  have hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d →
      nameS d.name ∉ resNames ∧ sigOf o (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res) := by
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
  intro e0 hm
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  obtain ⟨di, ty, v, nat, b, e1, e2, e3, e4⟩ := Bridge.Gen.NoContZ.emitAllL_ncs hpd he' hnd j (by omega)
  rw [List.getElem?_eq_getElem hj, hje] at e2
  simp only [Option.some.injEq] at e2
  obtain ⟨-, rfl, rfl⟩ := e2
  have hty := emitDef_ty e3
  obtain ⟨bx, hv, hw, -⟩ := emitDef_scope e3
  have hbl : (srcV di.cj (binders 0 di.params [])).length = di.params.length := src_len _ _
  refine ⟨di, bx, hty, hv, hw, ?_⟩
  by_cases hl : ∀ z s, b ≠ .loop z s
  · obtain ⟨bx', hv', hn⟩ := emitDef_plain_noNC hD (hD _ _ e1) hP hl e3
    rw [hv] at hv'
    exact .inl (by rw [lamX_inj _ hv']; exact hn)
  · obtain ⟨z, s, hb⟩ : ∃ z s, b = .loop z s := 
      Classical.byContradiction fun hc => hl (fun z s hb => hc ⟨z, s, hb⟩)
    subst hb
    obtain ⟨zx, sx, hv', hz, hs⟩ := emitDef_noFuel e3 (e4 z s rfl).2
    rw [hv] at hv'
    have := lamX_inj _ hv'
    rw [hbl] at this hz hs
    exact .inr ⟨zx, sx, this, hz, hs⟩


theorem mentions_renX (D : List String) : ∀ (x : X) (k : Nat), mentions k (renX D x) = mentions k x
  | .bv _, _ => rfl
  | .c _ _, _ => rfl
  | .nat _, _ => rfl
  | .app f a, k => by simp only [renX, mentions, mentions_renX D f, mentions_renX D a]
  | .lam t b, k => by simp only [renX, mentions, mentions_renX D t, mentions_renX D b]
  | .pi t b, k => by simp only [renX, mentions, mentions_renX D t, mentions_renX D b]
  | .lt _ t v b, k => by simp only [renX, mentions, mentions_renX D t, mentions_renX D v, mentions_renX D b]

theorem scX_renXS (D : List String) : ∀ (x : X) (k : Nat), scX k (renX D x) = scX k x
  | .bv _, _ => rfl
  | .c _ _, _ => rfl
  | .nat _, _ => rfl
  | .app f a, k => by simp only [renX, scX, scX_renXS D f, scX_renXS D a]
  | .lam t b, k => by simp only [renX, scX, scX_renXS D t, scX_renXS D b]
  | .pi t b, k => by simp only [renX, scX, scX_renXS D t, scX_renXS D b]
  | .lt _ t v b, k => by simp only [renX, scX, scX_renXS D t, scX_renXS D v, scX_renXS D b]

open Bridge.Gen.ShapeB in
/-- **the loop's minors**: their scope, and that they do not mention the counter -/
theorem loop_minor_scope {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    (EngineLam.wfk ps.length (tr z) = true ∧ mentions fi z = false) ∧ EngineLam.wfk (ps.length + 1) (tr s) = true ∧ mentions (fi + 1) s = false := by
  obtain ⟨src, hsrc⟩ := hc.emit
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 hc.mem
  have hD : ∀ n ∈ renDom o, reserved n = false := fun n hn => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hn).1
    exact (Bridge.Gen.ProgAll.emitXs_names hsrc).2 e he
  obtain ⟨di, bx, hty, hv, hw, hcs⟩ := emitXs_body_facts hsrc e0 he0
  have hsig := hc.sig
  have hbody := hc.body
  simp only [hty, hv] at hsig hbody
  rw [piX_eq, renX_piX' hD, renX_shTy hD, sigTy_piX'] at hsig
  simp only [Option.some.injEq, Prod.mk.injEq] at hsig
  obtain ⟨rfl, rfl⟩ := hsig
  rw [lamX_eq, renX_lamX' hD] at hbody
  have hst := strip_lamX' (renX (renDom o) bx) (((mv di.cj di.params).map psSh).map shTy)
  rw [List.length_map] at hst
  rw [hst] at hbody
  simp only [Option.some.injEq] at hbody
  rcases hcs with hn | ⟨zx, sx, rfl, hz, hs⟩
  · have := noNC_renX (D := renDom o) _ hn
    rw [hbody] at this
    simp [noNC, outside] at this
  · rw [tr_wfk, scX_apps] at hw
    simp only [ExprSpec.apps, List.foldl, renX, renN_res hD (n := "Nat.casesOn") (by decide), renX_shTy hD] at hbody
    simp only [X.app.injEq, X.c.injEq, X.lam.injEq, X.bv.injEq, true_and] at hbody
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, scX] at hw
    obtain ⟨⟨⟨-, rfl⟩, rfl⟩, -, rfl⟩ := hbody
    obtain ⟨-, -, -, hzs, -, hss⟩ := hw
    rw [List.length_map, mv_length, tr_wfk, tr_wfk, scX_renXS, scX_renXS, mentions_renX, mentions_renX]
    exact ⟨⟨hzs, hz⟩, hss, hs⟩


theorem scX_lift (d : Nat) : ∀ (x : X) (c n : Nat), scX n x = true → scX (n + d) (x.lift d c) = true
  | .bv i, c, n, h => by
    simp only [scX, decide_eq_true_eq] at h
    simp only [X.lift, scX, decide_eq_true_eq]; split <;> omega
  | .c _ _, _, _, _ => rfl
  | .nat _, _, _, _ => rfl
  | .app f a, c, n, h => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [X.lift, scX, Bool.and_eq_true]; exact ⟨scX_lift d f c n h.1, scX_lift d a c n h.2⟩
  | .lam t b, c, n, h => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [X.lift, scX, Bool.and_eq_true]
    refine ⟨scX_lift d t c n h.1, ?_⟩
    have := scX_lift d b (c + 1) (n + 1) h.2
    rwa [Nat.add_right_comm] at this
  | .pi t b, c, n, h => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [X.lift, scX, Bool.and_eq_true]
    refine ⟨scX_lift d t c n h.1, ?_⟩
    have := scX_lift d b (c + 1) (n + 1) h.2
    rwa [Nat.add_right_comm] at this
  | .lt _ t v b, c, n, h => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [X.lift, scX, Bool.and_eq_true]
    refine ⟨⟨scX_lift d t c n h.1.1, scX_lift d v c n h.1.2⟩, ?_⟩
    have := scX_lift d b (c + 1) (n + 1) h.2
    rwa [Nat.add_right_comm] at this

theorem scX_remapH (self : Option (String × Nat × Nat × Nat)) (f : Nat → X) (u m n : Nat)
    (hf : ∀ i, i < m → i ≠ u → scX n (f i) = true) (hself : ∀ a b c e, self = some (a, b, c, e) → c < n) :
    ∀ (x : X) (hd : Bool) (d : Nat), (hd = true → self.isSome = true) → scX (m + d) x = true → mentions (u + d) x = false →
      scX (n + d) (Bridge.Gen.remapH self f hd d x) = true
  | .bv i, _, d, _, h, hu => by
    simp only [scX, decide_eq_true_eq] at h
    simp only [mentions, beq_eq_false_iff_ne] at hu
    simp only [Bridge.Gen.remapH]
    split
    · simp only [scX, decide_eq_true_eq]; omega
    · exact scX_lift d _ 0 n (hf _ (by omega) (by omega))
  | .c _ _, false, _, _, _, _ => rfl
  | .c _ _, true, d, hs, _, _ => by
    obtain ⟨⟨a, b, c, e⟩, rfl⟩ := Option.isSome_iff_exists.1 (hs rfl)
    have := hself a b c e rfl
    simp only [Bridge.Gen.remapH, ite_true, Option.map_some, Option.getD_some, scX, decide_eq_true_eq]; omega
  | .nat _, _, _, _, _, _ => rfl
  | .app g a, hd, d, hs, h, hu => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [mentions, Bool.or_eq_false_iff] at hu
    simp only [Bridge.Gen.remapH]
    split
    · rename_i e; subst e
      simp only [scX, Bool.and_eq_true]
      exact ⟨scX_remapH self f u m n hf hself g true d hs h.1 hu.1, scX_remapH self f u m n hf hself a false d (by simp) h.2 hu.2⟩
    · split
      · rename_i e
        obtain ⟨_, _, _, _, rfl, -⟩ := isSelf_inv e
        exact scX_remapH _ f u m n hf hself g true d (fun _ => rfl) h.1 hu.1
      · simp only [scX, Bool.and_eq_true]
        exact ⟨scX_remapH self f u m n hf hself g false d (by simp) h.1 hu.1, scX_remapH self f u m n hf hself a false d (by simp) h.2 hu.2⟩
  | .lam t b, _, d, _, h, hu => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [mentions, Bool.or_eq_false_iff] at hu
    simp only [Bridge.Gen.remapH, scX, Bool.and_eq_true]
    exact ⟨scX_remapH self f u m n hf hself t false d (by simp) h.1 hu.1, scX_remapH self f u m n hf hself b false (d + 1) (by simp) h.2 hu.2⟩
  | .pi t b, _, d, _, h, hu => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [mentions, Bool.or_eq_false_iff] at hu
    simp only [Bridge.Gen.remapH, scX, Bool.and_eq_true]
    exact ⟨scX_remapH self f u m n hf hself t false d (by simp) h.1 hu.1, scX_remapH self f u m n hf hself b false (d + 1) (by simp) h.2 hu.2⟩
  | .lt _ t v b, _, d, _, h, hu => by
    simp only [scX, Bool.and_eq_true] at h
    simp only [mentions, Bool.or_eq_false_iff] at hu
    simp only [Bridge.Gen.remapH, scX, Bool.and_eq_true]
    exact ⟨⟨scX_remapH self f u m n hf hself t false d (by simp) h.1.1 hu.1.1, scX_remapH self f u m n hf hself v false d (by simp) h.1.2 hu.1.2⟩,
      scX_remapH self f u m n hf hself b false (d + 1) (by simp) h.2 hu.2⟩


theorem scX_zRemap (cj p : Nat) {z : X} (h : scX (p + 1) z = true) (hu : mentions (p - cj) z = false) : scX p (zRemap cj p z) = true :=
  scX_remapH none _ (p - cj) (p + 1) p (fun i hi hne => by
    simp only [scX, decide_eq_true_eq, Gen.zIx]; split
    · omega
    · split <;> omega) (fun a b c e h => by cases h) z false 0 (by simp) h hu

theorem scX_sRemap (nS : String) (cj p : Nat) {s : X} (h : scX (p + 2) s = true) (hu : mentions (p - cj + 1) s = false) :
    scX (p + 2) (sRemap nS cj p s) = true :=
  scX_remapH _ _ (p - cj + 1) (p + 2) (p + 2) (fun i hi hne => by
    simp only [scX, decide_eq_true_eq, Gen.sIx]; split
    · omega
    · split
      · omega
      · split <;> omega) (fun a b c e h => by cases h; omega) s false 0 (by simp) h hu

theorem lpS_wfk_apps (k : Nat) : ∀ (l : List Expr) (f : Expr), EngineLam.wfk k f = true →
    (∀ x ∈ l, EngineLam.wfk k x = true) → EngineLam.wfk k (Engine.apps f l) = true
  | [], f, hf, _ => hf
  | a :: l, f, hf, h => lpS_wfk_apps k l (.app f a)
      (by simp [EngineLam.wfk, hf, h a List.mem_cons_self])
      (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem lpS_wfk_bvarsE {n : Nat} : ∀ m, m ≤ n → ∀ e ∈ bvarsE m, EngineLam.wfk n e = true
  | 0, _, e, he => by simp [bvarsE] at he
  | m + 1, hm, e, he => by
    simp only [bvarsE, List.mem_cons] at he
    rcases he with rfl | he
    · simp [EngineLam.wfk]; omega
    · exact lpS_wfk_bvarsE m (by omega) e he

theorem lpS_getD_lt (as : List Expr) (j : Nat) (hj : j < as.length) : as.getD j (.bvar 0) = as[j] := by
  simp [List.getD_eq_getElem?_getD, hj]

theorem lpS_getD_mem (as : List Expr) (j : Nat) : as.getD j (.bvar 0) ∈ as ∨ as.getD j (.bvar 0) = .bvar 0 := by
  by_cases hj : j < as.length
  · left; rw [lpS_getD_lt as j hj]; exact List.getElem_mem hj
  · right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem lpS_wfk_substB (m : Nat) (as : List Expr) (ha : ∀ a ∈ as, EngineLam.wfk m a = true) :
    ∀ (k : Nat) (e : Expr), k ≤ as.length → sc k e = true → EngineLam.wfk m (substB as e) = true := by
  intro k e hk
  induction e with
  | bvar j =>
    intro h
    simp only [sc, decide_eq_true_eq] at h
    simp only [substB]
    rw [lpS_getD_lt as j (by omega)]
    exact ha _ (List.getElem_mem _)
  | app f a ihf iha =>
    intro h
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB, EngineLam.wfk, Bool.and_eq_true]
    exact ⟨ihf h.1, iha h.2⟩
  | lit l => intro h; cases l <;> simp_all [sc, substB, EngineLam.wfk]
  | _ => intro h; simp_all [sc, substB, EngineLam.wfk]

theorem lpS_GP_substB (as : List Expr) (ha : ∀ a ∈ as, GP a) : ∀ e : Expr, GP e → GP (substB as e) := by
  intro e
  induction e with
  | bvar j =>
    intro _
    simp only [substB]
    rcases lpS_getD_mem as j with h | h
    · exact ha _ h
    · rw [h]; exact GP_bvar 0
  | app f a ihf iha =>
    intro h
    rw [GP_app] at h
    simp only [substB]; rw [GP_app]; exact ⟨ihf h.1, iha h.2⟩
  | _ => intro h; simpa [substB] using h


open Bridge.Real.Tiny (natC) in
theorem lpS_wfk_loopVal (cj : Nat) (Rs : List Expr) (R zb sb : Expr) (hRs : ∀ T ∈ Rs, EngineLam.wfk 0 T = true)
    (hR : EngineLam.wfk 0 R = true) (hz : EngineLam.wfk 0 (Gen.lamV Rs zb) = true)
    (hs : EngineLam.wfk 0 (Gen.lamV (natC :: piV Rs R :: Rs) sb) = true) :
    EngineLam.wfk 0 (loopVal cj Rs R zb sb) = true := by
  unfold loopVal
  refine wfk_lamV _ (fun T hT => ?_) ?_
  · rcases List.mem_cons.1 (mv_mem.1 hT) with rfl | hT
    · rfl
    · exact hRs T hT
  · simp only [mv_length, List.length_cons]
    refine lpS_wfk_apps _ _ _ ?_ (fun x hx => lpS_wfk_bvarsE _ (Nat.le_refl _) x (List.mem_of_mem_eraseIdx hx))
    have hpi : EngineLam.wfk (Rs.length + 1 + 1) (piV Rs R) = true :=
      wfk_mono (Nat.zero_le _) (wfk_piV' Rs hRs hR)
    have hz' := wfk_mono (Nat.zero_le (Rs.length + 1)) hz
    have hs' := wfk_mono (Nat.zero_le (Rs.length + 1)) hs
    have hn : EngineLam.wfk (Rs.length + 1) natC = true := rfl
    simp [loopHead, lam, EngineLam.wfk, hpi, hz', hs', hn]
    omega

open Bridge.Real.Tiny (natC) in
theorem lpS_GP_loopVal (cj : Nat) (Rs : List Expr) (R zb sb : Expr) (hRs : ∀ T ∈ Rs, GP T) (hR : GP R) (hz : GP zb)
    (hs : GP sb) : GP (loopVal cj Rs R zb sb) := by
  unfold loopVal
  rw [GP_lamV]
  refine ⟨fun T hT => ?_, ?_⟩
  · rcases List.mem_cons.1 (mv_mem.1 hT) with rfl | hT
    · exact GP_const.2 rfl
    · exact hRs T hT
  · rw [GP_apps]
    refine ⟨?_, fun a ha => GP_bvarsE _ a (List.mem_of_mem_eraseIdx ha)⟩
    rw [GP_app]
    refine ⟨?_, GP_bvar _⟩
    simp only [loopHead, lam, GP_app, GP_lam]
    refine ⟨⟨⟨?_, ⟨GP_const.2 rfl, (GP_piV _ _).2 ⟨hRs, hR⟩⟩⟩, (GP_lamV _ _).2 ⟨hRs, hz⟩⟩, ?_⟩
    · exact GP_const.2 (by simp; first | rfl | decide)
    · exact (GP_lamV _ _).2 ⟨fun T hT => by
        rcases List.mem_cons.1 hT with rfl | hT
        · exact GP_const.2 rfl
        · rcases List.mem_cons.1 hT with rfl | hT
          · exact (GP_piV _ _).2 ⟨hRs, hR⟩
          · exact hRs T hT, hs⟩

theorem lpS_wfk_trs (k : Nat) (l : List Sh) : ∀ T ∈ l.map trS, EngineLam.wfk k T = true := by
  intro T hT
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hT
  exact wfk_trS k a

theorem lpS_GP_trs (l : List Sh) : ∀ T ∈ l.map trS, GP T := by
  intro T hT
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hT
  exact GP_trS a

theorem lpS_ctrSub {fi m : Nat} {e a : Expr} (h : a ∈ ctrSub fi m e) : a = e ∨ ∃ i, i < m ∧ a = .bvar i := by
  simp only [ctrSub, mv_mem, List.mem_cons, List.mem_map, List.mem_range] at h
  rcases h with h | ⟨i, hi, rfl⟩
  · exact .inl h
  · exact .inr ⟨i, hi, rfl⟩

theorem lpS_stmtZ (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (z : X) (iz : Nat)
    (hsc : sc (rest.length + 1) (N (trName nS) iz (mv cj (Sh.nt :: rest)).reverse z) = true) :
    EngineLam.wfk 0 (stmtZ nS cj rest res z iz) = true ∧ GP (stmtZ nS cj rest res z iz) := by
  have hl : (ctrSub (rest.length - cj) rest.length (.lit (.natVal 0))).length = rest.length + 1 := by simp [ctrSub, mv_length]
  constructor
  · unfold stmtZ
    refine wfk_piV_aux _ 0 (lpS_wfk_trs 0 rest) ?_
    simp only [List.length_map, Nat.zero_add]
    have hb := lpS_wfk_substB rest.length (ctrSub (rest.length - cj) rest.length (.lit (.natVal 0)))
      (fun a ha => by
        rcases lpS_ctrSub ha with rfl | ⟨i, hi, rfl⟩
        · rfl
        · simp [EngineLam.wfk, hi]) (rest.length + 1) _ (by omega) hsc
    simp only [eqE, EngineLam.wfk, Bool.and_eq_true]
    refine ⟨⟨⟨trivial, wfk_trS _ res⟩, ?_⟩, hb⟩
    exact lpS_wfk_apps _ _ _ rfl (fun x hx => by
      rcases List.mem_cons.1 (mv_mem.1 hx) with rfl | hx
      · rfl
      · exact lpS_wfk_bvarsE _ (Nat.le_refl _) x hx)
  · unfold stmtZ
    rw [GP_piV]
    refine ⟨lpS_GP_trs rest, ?_⟩
    simp only [eqE, GP_app]
    refine ⟨⟨⟨GP_const.2 (by simp; first | rfl | decide), GP_trS res⟩, ?_⟩, ?_⟩
    · rw [GP_apps]
      refine ⟨GP_const.2 rfl, fun x hx => ?_⟩
      rcases List.mem_cons.1 (mv_mem.1 hx) with rfl | hx
      · exact GP_lit 0
      · exact GP_bvarsE _ x hx
    · refine lpS_GP_substB _ (fun a ha => ?_) _ (GP_N _ _ _ _)
      rcases lpS_ctrSub ha with rfl | ⟨i, -, rfl⟩
      · exact GP_lit 0
      · exact GP_bvar _

theorem lpS_loopSub_wfk (fi p : Nat) : ∀ a ∈ loopSub fi p, EngineLam.wfk (p + 1) a = true := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · simp [EngineLam.wfk]
  rcases lpS_ctrSub ha with rfl | ⟨i, hi, rfl⟩
  · simp [EngineLam.wfk, Bridge.Real.Tiny.succC]
  · simp [EngineLam.wfk]; omega

theorem lpS_loopSub_GP (fi p : Nat) : ∀ a ∈ loopSub fi p, GP a := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact GP_bvar _
  rcases lpS_ctrSub ha with rfl | ⟨i, -, rfl⟩
  · rw [GP_app]; exact ⟨GP_const.2 rfl, GP_bvar _⟩
  · exact GP_bvar _

theorem lpS_stmtS (nS : String) (cj : Nat) (rest : List Sh) (res : Sh) (s : X) (isu : Nat)
    (hsc : sc (rest.length + 2) (N (trName nS) isu (.nt :: (mv cj (Sh.nt :: rest)).reverse) s) = true) :
    EngineLam.wfk 0 (stmtS nS cj rest res s isu) = true ∧ GP (stmtS nS cj rest res s isu) := by
  have hl : (loopSub (rest.length - cj) rest.length).length = rest.length + 2 := by simp [loopSub, ctrSub, mv_length]
  constructor
  · unfold stmtS
    refine wfk_piV_aux _ 0 (lpS_wfk_trs 0 _) ?_
    simp only [List.length_map, List.length_cons, Nat.zero_add]
    have hb := lpS_wfk_substB (rest.length + 1) (loopSub (rest.length - cj) rest.length)
      (lpS_loopSub_wfk _ rest.length) (rest.length + 2) _ (by omega) hsc
    simp only [eqE, EngineLam.wfk, Bool.and_eq_true]
    refine ⟨⟨⟨trivial, wfk_trS _ res⟩, ?_⟩, hb⟩
    refine lpS_wfk_apps _ _ _ rfl (fun x hx => ?_)
    rcases List.mem_cons.1 (mv_mem.1 hx) with rfl | hx
    · simp [EngineLam.wfk, Bridge.Real.Tiny.succC]
    · exact lpS_wfk_bvarsE _ (by omega) x hx
  · unfold stmtS
    rw [GP_piV]
    refine ⟨lpS_GP_trs _, ?_⟩
    simp only [eqE, GP_app]
    refine ⟨⟨⟨GP_const.2 (by simp; first | rfl | decide), GP_trS res⟩, ?_⟩, ?_⟩
    · rw [GP_apps]
      refine ⟨GP_const.2 rfl, fun x hx => ?_⟩
      rcases List.mem_cons.1 (mv_mem.1 hx) with rfl | hx
      · rw [GP_app]; exact ⟨GP_const.2 rfl, GP_bvar _⟩
      · exact GP_bvarsE _ x hx
    · exact lpS_GP_substB _ (lpS_loopSub_GP _ rest.length) _ (GP_N _ _ _ _)

open Bridge.Real.Tiny (natC) in
theorem lpPartsS_full {o : List (String × X × X)} {kf : Nat} {e : String × X × X} {ps : List Sh} {res : Sh}
    {ls : List Nat} {Mo : X} {fi : Nat} {z T0 s : X} (hc : LoopCtx o kf e ps res ls Mo fi z T0 s) :
    ∃ K0, ∀ K, K0 ≤ K → LpPartsS (lpT o kf) Gen.fragEqs K (sigOf (renameProg o)) kf (groupsOf kf (renameProg o)) e.1
      (Gen.placeOf ps fi) (restOf ps fi) res z s (loopZPos ls Mo fi) (loopSPos ls Mo fi z T0) (lpSAux o kf e ps ls Mo fi z T0 s) (.regular 1) := by
  obtain ⟨hps, hcf⟩ := Gen.at_place hc.shape
  obtain ⟨⟨hwz, hmz⟩, hws, hms⟩ := loop_minor_scope hc
  -- the program check's scope facts
  have hok : Gen.entryOkB (sigOf (renameProg o)) kf e = true := by
    have := hc.prog
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at this
    exact this.1.1.1 e hc.mem
  have hbo : BodyOk (sigOf (renameProg o)) kf (trName e.1) ps res
      (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, .bv fi, z, .lam T0 s]) := by
    unfold Gen.entryOkB at hok
    simp only [hc.sig, hc.body, Bool.and_eq_true] at hok
    exact Gen.bodyOk_of hok.2
  rcases hbo with ⟨hnc, -⟩ | ⟨ls', Mo', fi', z', T', s', heq, -, -, -, -, -, hsz, hss⟩
  · simp [ExprSpec.apps, noNC, outside] at hnc
  · obtain ⟨-, rfl, hl⟩ := Bridge.Real.NanoTiny.apps_c_inj heq
    simp only [List.cons.injEq, X.bv.injEq, X.lam.injEq, and_true] at hl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hl
    refine ⟨0, fun K _ => ?_⟩
    clear hok
    generalize Gen.placeOf ps fi = cj at hps hcf ⊢
    generalize restOf ps fi = rest at hps hcf ⊢
    have hfi : rest.length - cj = fi := by omega
    have hlen : ps.length = rest.length + 1 := by rw [hps, mv_length]; rfl
    rw [hlen] at hwz hws hsz hss
    rw [hps] at hsz hss
    have hscz : scX (rest.length + 1) z = true := by rw [← tr_wfk]; exact hwz
    have hscs : scX (rest.length + 2) s = true := by rw [← tr_wfk]; exact hws
    have hzR : EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap cj rest.length z))) = true :=
      wfk_lamV _ (lpS_wfk_trs 0 rest) (by rw [List.length_map, tr_wfk]; exact scX_zRemap cj _ hscz (by rw [hfi]; exact hmz))
    have hnat : EngineLam.wfk 0 natC = true := rfl
    have hpiR : EngineLam.wfk 0 (piV (rest.map trS) (trS res)) = true :=
      wfk_piV' _ (lpS_wfk_trs 0 rest) (wfk_trS 0 res)
    have hsR : EngineLam.wfk 0 (Gen.lamV (natC :: piV (rest.map trS) (trS res) :: rest.map trS)
        (tr (sRemap e.1 cj rest.length s))) = true := by
      refine wfk_lamV _ (fun T hT => ?_) ?_
      · rcases List.mem_cons.1 hT with rfl | hT
        · exact hnat
        · rcases List.mem_cons.1 hT with rfl | hT
          · exact hpiR
          · exact lpS_wfk_trs 0 rest T hT
      · have := scX_sRemap e.1 cj rest.length hscs (by rw [hfi]; exact hms)
        rw [tr_wfk]; simpa using this
    have hpiT : EngineLam.wfk 0 (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true :=
      wfk_piV' _ (lpS_wfk_trs 0 _) (wfk_trS 0 res)
    have hGPT : GP (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) :=
      (GP_piV _ _).2 ⟨lpS_GP_trs _, GP_trS res⟩
    have hGPV : GP (loopValX e.1 cj rest res z s) :=
      lpS_GP_loopVal _ _ _ _ _ (lpS_GP_trs rest) (GP_trS res) (GP_tr _) (GP_tr _)
    obtain ⟨hwZ', hGZ⟩ := lpS_stmtZ e.1 cj rest res z (loopZPos ls Mo fi) hsz
    obtain ⟨hwS', hGS⟩ := lpS_stmtS e.1 cj rest res s (loopSPos ls Mo fi z T0) hss
    exact
      { place := by omega
        wfZ := hwz
        menZ := by rw [hfi]; exact hmz
        wfZR := hzR
        wfSR := hsR
        wfV := lpS_wfk_loopVal _ _ _ _ _ (lpS_wfk_trs 0 rest) (wfk_trS 0 res) hzR hsR
        wfT := hpiT
        eclV := hGPV.1
        eclT := hGPT.1
        lfT := hGPT.2.2
        wfS := hws
        menS := by rw [hfi]; exact hms
        scZ := hsz
        scS := hss
        wfSZ := hwZ'
        wfSS := hwS'
        eclSZ := hGZ.1
        eclSS := hGS.1 }

end Bridge.Close
