/- Bridge.Close.Order: **what the stored value of a program's def mentions**: names of the prelude (`preCs`) and defs that stand
BEFORE it, not itself (a loop calls itself in the source, but its stored value is a `Nat.rec`). -/
import Bridge.Close.FullLpSelf
import Bridge.Close.AvoidSelf
import Bridge.Close.Orig
import Bridge.Close.ProgCkEmit

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Gen.Calls (consts callNames fragC Earlier mem_callNames FL)

/-! ## `allC` through `tr` and through the generator -/

theorem allCE_tr {Q : String → Bool} {P : Name → Bool} (h : ∀ c, Q c = true → P (trName c) = true) :
    ∀ x : X, allC Q x = true → allCE P (tr x) = true
  | .c n _, hx => h n hx
  | .app f a, hx | .lam f a, hx | .pi f a, hx => by
    simp only [allC, Bool.and_eq_true] at hx
    simp only [tr, allCE, allCE_tr h _ hx.1, allCE_tr h _ hx.2, Bool.and_self]
  | .lt _ t v b, hx => by
    simp only [allC, Bool.and_eq_true] at hx
    simp only [tr, allCE, allCE_tr h _ hx.1.1, allCE_tr h _ hx.1.2, allCE_tr h _ hx.2, Bool.and_self]
  | .bv _, _ | .nat _, _ => rfl

theorem allC_of_consts {Q : String → Bool} : ∀ x : X, (∀ c ∈ consts x, Q c = true) → allC Q x = true
  | .c n _, h => h n (by simp [consts])
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [consts, List.mem_append] at h
    simp only [allC, Bool.and_eq_true]
    exact ⟨allC_of_consts f fun c hc => h c (.inl hc), allC_of_consts a fun c hc => h c (.inr hc)⟩
  | .lt _ t v b, h => by
    simp only [consts, List.mem_append] at h
    simp only [allC, Bool.and_eq_true]
    exact ⟨⟨allC_of_consts t fun c hc => h c (.inl (.inl hc)), allC_of_consts v fun c hc => h c (.inl (.inr hc))⟩,
      allC_of_consts b fun c hc => h c (.inr hc)⟩
  | .bv _, _ | .nat _, _ => rfl

section
variable {Q : String → Bool}

theorem allC_lamX' {b : X} (hb : allC Q b = true) : ∀ ts : List X, (∀ t ∈ ts, allC Q t = true) → allC Q (Gen.genDef.lamX' ts b) = true
  | [], _ => hb
  | t :: ts, h => by
    show (allC Q t && allC Q (Gen.genDef.lamX' ts b)) = true
    rw [h t List.mem_cons_self, allC_lamX' hb ts fun t h' => h t (List.mem_cons_of_mem _ h')]; rfl
theorem allC_piX' {b : X} (hb : allC Q b = true) : ∀ ts : List X, (∀ t ∈ ts, allC Q t = true) → allC Q (Gen.genDef.piX' ts b) = true
  | [], _ => hb
  | t :: ts, h => by
    show (allC Q t && allC Q (Gen.genDef.piX' ts b)) = true
    rw [h t List.mem_cons_self, allC_piX' hb ts fun t h' => h t (List.mem_cons_of_mem _ h')]; rfl
theorem allC_lamTele : ∀ x : X, allC Q x = true → (∀ t ∈ (Gen.lamTele x).1, allC Q t = true) ∧ allC Q (Gen.lamTele x).2 = true
  | .lam t b, h => by
    simp only [allC, Bool.and_eq_true] at h
    have ih := allC_lamTele b h.2
    simp only [Gen.lamTele]
    exact ⟨fun t' ht => (List.mem_cons.1 ht).elim (fun e => e ▸ h.1) (ih.1 t'), ih.2⟩
  | .bv _, h | .c _ _, h | .app _ _, h | .pi _ _, h | .lt _ _ _ _, h | .nat _, h => ⟨fun _ h' => by simp [Gen.lamTele] at h', h⟩
theorem allC_spine : ∀ x : X, allC Q x = true → allC Q (Gen.spine x).1 = true ∧ ∀ a ∈ (Gen.spine x).2, allC Q a = true
  | .app f a, h => by
    simp only [allC, Bool.and_eq_true] at h
    have ih := allC_spine f h.1
    simp only [Gen.spine]
    exact ⟨ih.1, fun a' ha => (List.mem_append.1 ha).elim (ih.2 a') fun e => List.mem_singleton.1 e ▸ h.2⟩
  | .bv _, h | .c _ _, h | .lam _ _, h | .pi _ _, h | .lt _ _ _ _, h | .nat _, h => ⟨h, fun _ h' => by simp [Gen.spine] at h'⟩

/-- the stored value mentions what the source value mentions, `Nat` and `Nat.rec` -/
theorem allC_genDef (hN : Q "Nat" = true) (hR : Q "Nat.rec" = true) (n : String) (ty : X) {x : X} (h : allC Q x = true) :
    allC Q (Gen.genDef n ty x).1.val = true := by
  unfold Gen.genDef
  split
  · rename_i ts fi R z s hs
    unfold Gen.loopShape at hs
    obtain ⟨h1, h2⟩ := allC_lamTele x h
    obtain ⟨-, h3⟩ := allC_spine _ h2
    generalize Gen.lamTele x = p at hs h1 h2 h3
    obtain ⟨ts', b⟩ := p
    simp only at hs h1 h3
    split at hs
    · rename_i M0 R' fi' z' M1 s' hsp
      split at hs
      · simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
        rw [hsp] at h3
        have hMR := h3 (.lam M0 R') (by simp)
        have hz := h3 z' (by simp)
        have hMs := h3 (.lam M1 s') (by simp)
        simp only [allC, Bool.and_eq_true] at hMR hMs
        have hr : ∀ i, ∀ t ∈ ts'.eraseIdx i, allC Q t = true := fun i t ht => h1 t (List.mem_of_mem_eraseIdx ht)
        have hP := fun i => allC_piX' hMR.2 _ (hr i)
        refine allC_lamX' ?_ _ h1
        rw [allC_apps, allC_apps]
        simp only [allC, hR, hN, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, Bool.and_eq_true, hP]
        refine ⟨⟨allC_lamX' (allC_remapH _ _ (fun _ => rfl) _ _ _ hz) _ (hr _), allC_lamX' (allC_remapH _ _ (fun _ => rfl) _ _ _ hMs.2) _ (hr _)⟩, ?_⟩
        simp [allC]
      · cases hs
    · cases hs
  · exact h
end

/-! ## the def itself -/

theorem allCE_and {P Q : Name → Bool} : ∀ {e : Expr}, allCE P e = true → allCE Q e = true → allCE (fun m => P m && Q m) e = true
  | .const _ _, h, h' => by simp only [allCE] at h h' ⊢; rw [h, h']; rfl
  | .app f a, h, h' | .lam f a, h, h' | .forallE f a, h, h' => by
    simp only [allCE, Bool.and_eq_true] at h h' ⊢; exact ⟨allCE_and h.1 h'.1, allCE_and h.2 h'.2⟩
  | .proj _ _ e, h, h' => allCE_and (e := e) h h'
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .lit (.natVal _), _, _ | .lit (.byteArrayVal _), _, _ => rfl
theorem allCE_mono {P Q : Name → Bool} (hPQ : ∀ m, P m = true → Q m = true) : ∀ {e : Expr}, allCE P e = true → allCE Q e = true
  | .const m _, h => hPQ m h
  | .app f a, h | .lam f a, h | .forallE f a, h => by
    simp only [allCE, Bool.and_eq_true] at h ⊢; exact ⟨allCE_mono hPQ h.1, allCE_mono hPQ h.2⟩
  | .proj _ _ e, h => allCE_mono hPQ (e := e) h
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit (.natVal _), _ | .lit (.byteArrayVal _), _ => rfl
theorem allCE_lamV {P : Name → Bool} {b : Expr} (hb : allCE P b = true) : ∀ Ts : List Expr, (∀ T ∈ Ts, allCE P T = true) → allCE P (Gen.lamV Ts b) = true
  | [], _ => hb
  | T :: Ts, h => by
    show (allCE P T && allCE P (Gen.lamV Ts b)) = true
    rw [h T List.mem_cons_self, allCE_lamV hb Ts fun t h' => h t (List.mem_cons_of_mem _ h')]; rfl
theorem allCE_piV {P : Name → Bool} {b : Expr} (hb : allCE P b = true) : ∀ Ts : List Expr, (∀ T ∈ Ts, allCE P T = true) → allCE P (piV Ts b) = true
  | [], _ => hb
  | T :: Ts, h => by
    show (allCE P T && allCE P (piV Ts b)) = true
    rw [h T List.mem_cons_self, allCE_piV hb Ts fun t h' => h t (List.mem_cons_of_mem _ h')]; rfl
theorem allCE_apps {P : Name → Bool} : ∀ (as : List Expr) (f : Expr), allCE P f = true → (∀ a ∈ as, allCE P a = true) → allCE P (Engine.apps f as) = true
  | [], _, h, _ => h
  | a :: as, f, h, ha => allCE_apps as (.app f a) (by simp only [allCE, h, ha a List.mem_cons_self, Bool.and_self]) fun a' h' => ha a' (List.mem_cons_of_mem _ h')
/-- `noC` is `allCE` for terms without `let` and text -/
theorem allCE_of_noC {n : Name} : ∀ {e : Expr}, noC n e = true → allCE (fun m => m != n) e = true
  | .const _ _, h => h
  | .app f a, h | .lam f a, h | .forallE f a, h => by
    simp only [noC, Bool.and_eq_true] at h; simp only [allCE, Bool.and_eq_true]; exact ⟨allCE_of_noC h.1, allCE_of_noC h.2⟩
  | .proj _ _ e, h => allCE_of_noC (e := e) h
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit (.natVal _), _ | .lit (.byteArrayVal _), _ => rfl

theorem allCE_bvarsE {P : Name → Bool} : ∀ n, ∀ a ∈ bvarsE n, allCE P a = true
  | 0, _, h => by simp [bvarsE] at h
  | n + 1, a, h => (List.mem_cons.1 h).elim (fun e => e ▸ rfl) (allCE_bvarsE n a)
theorem allCE_trS {P : Name → Bool} (hF : ∀ m ∈ fixedN, P m = true) : ∀ s : Sh, allCE P (trS s) = true
  | .uw => hF _ (by decide +kernel)
  | .bf => hF _ (by decide +kernel)
  | .nt => hF _ (by decide +kernel)
  | .ls => by
    show (P (trName "List") && P (trName "UInt8")) = true
    rw [hF _ (by decide +kernel), hF _ (by decide +kernel)]; rfl
  | .p a b => by
    show (P (trName "Prod") && allCE P (trS a) && allCE P (trS b)) = true
    rw [hF _ (by decide +kernel), allCE_trS hF a, allCE_trS hF b]; rfl

theorem allCE_loopValX {P : Name → Bool} (hF : ∀ m ∈ nm2 "Nat" "rec" :: fixedN, P m = true) (n : String) (cj : Nat) (rest : List Sh) (res : Sh) {z s : X}
    (hz : allCE P (tr (zRemap cj rest.length z)) = true) (hs : allCE P (tr (sRemap n cj rest.length s)) = true) :
    allCE P (loopValX n cj rest res z s) = true := by
  have hT := allCE_trS fun m hm => hF m (List.mem_cons_of_mem _ hm)
  have hTs : ∀ T ∈ rest.map trS, allCE P T = true := fun T h => by obtain ⟨s, -, rfl⟩ := List.mem_map.1 h; exact hT s
  have hNt : allCE P Tiny.natC = true := hT .nt
  have hPi := allCE_piV (hT res) _ hTs
  unfold loopValX loopVal loopHead
  refine allCE_lamV (allCE_apps _ _ ?_ fun a ha => ?_) _ fun T h => ?_
  · have hR : P (nm2 "Nat" "rec") = true := hF _ List.mem_cons_self
    simp only [allCE, hR, hNt, hPi, allCE_lamV hz _ hTs, Bool.and_true, Bool.and_eq_true, true_and]
    refine ⟨by show (allCE P Tiny.natC && allCE P (piV _ _)) = true; rw [hNt, hPi]; rfl, allCE_lamV hs _ fun T h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact hNt
    · rcases List.mem_cons.1 h with rfl | h
      · exact hPi
      · exact hTs T h
  · exact allCE_bvarsE _ a (List.mem_of_mem_eraseIdx ha)
  · rcases List.mem_cons.1 (mv_mem.1 h) with rfl | h
    · exact hNt
    · exact hTs T h

theorem allC_of_avoidX {L : Name → Bool} : ∀ {x : X}, avoidX L x = true → allC (fun c => !L (trName c)) x = true
  | .c _ _, h => h
  | .app f a, h | .lam f a, h | .pi f a, h => by
    simp only [avoidX, Bool.and_eq_true] at h; simp only [allC, Bool.and_eq_true]; exact ⟨allC_of_avoidX h.1, allC_of_avoidX h.2⟩
  | .lt _ t v b, h => by
    simp only [avoidX, Bool.and_eq_true] at h; simp only [allC, Bool.and_eq_true]
    exact ⟨⟨allC_of_avoidX h.1.1, allC_of_avoidX h.1.2⟩, allC_of_avoidX h.2⟩
  | .bv _, _ | .nat _, _ => rfl

theorem close_def {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {kf : Nat} (hprog : Gen.progOkB kf (renameProg o) = true)
    {e : String × X × X} (he : e ∈ renameProg o) : closeName (trName e.1) = true := by
  obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp (orig_rec hprog (Gen.ShapeB.emitXs_shapeB_ren h) e he)
  obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hge
  refine List.all_eq_true.mp (recNames_emitXs h kf).1 _ (List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨x, hx, ?_⟩⟩)
  cases x with
  | d k T v hint => have hxe : (k == trName e.1 && _ && _) = true := hxe; simp only [Bool.and_eq_true, beq_iff_eq] at hxe; exact hxe.1.1
  | t n s pf => cases hxe

/-- the stored value of a def does not mention the def -/
theorem genVal_self {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {kf : Nat} (hprog : Gen.progOkB kf (renameProg o) = true)
    {j : Nat} {n0 : String} {ty0 v0 : X} (hj : o[j]? = some (n0, ty0, v0)) {n : String} {ty val : X}
    (e0 : (n, ty, val) = (renN (renDom o) n0, renX (renDom o) ty0, renX (renDom o) v0)) :
    allCE (fun m => m != trName n) (tr (Gen.genDef n ty val).1.val) = true := by
  have hm0 := List.mem_of_getElem? hj
  have he : (n, ty, val) ∈ renameProg o := List.mem_map.mpr ⟨_, hm0, e0.symm⟩
  have hcl : closeName (trName n) = true := close_def h hprog he
  have hent : Gen.entryOkB (sigOf (renameProg o)) kf (n, ty, val) = true := by
    simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at hprog; exact hprog.1.1.1 _ he
  have hsh := List.all_eq_true.mp (Gen.ShapeB.emitXs_shapeB_ren h) _ he
  unfold Gen.entryOkB at hent; unfold shapeB at hsh; simp only at hent hsh
  cases hs : sigTy ty with
  | none => rw [hs] at hent; cases hent
  | some p =>
    obtain ⟨ps, res⟩ := p
    rw [hs] at hent hsh; simp only [Bool.and_eq_true, beq_iff_eq] at hent hsh
    cases hb : strip ps.length val with
    | none => rw [hb] at hent; cases hent
    | some b =>
      rw [hb] at hent hsh; simp only [Bool.and_eq_true, beq_iff_eq] at hent hsh
      obtain ⟨hty, hval, hlh⟩ := hsh
      have hbo := hent.2
      by_cases hl : IsLoopB b
      · obtain ⟨ls, Mo, fi, z, T0, s, rfl⟩ := hl
        have hc : ps.reverse[fi]? = some Sh.nt := by
          unfold Gen.bodyOkB at hbo
          simp [GenR.noNC, GenR.outside] at hbo
          exact hbo.1.1.1.1.1.1
        have hz := (hz_emitXs h (Gen.Calls.emitXs_FL h) (Gen.Calls.emitXs_hdef h) _ he ps res ls Mo fi z T0 s hs hb).2
        have hself := lpCtx_self (o := o) (kf := kf) (e := (n, ty, val)) ⟨⟨src, h⟩, hprog, he, hs, hb, hc⟩
        obtain ⟨hps, hcf⟩ := Gen.at_place hc
        cases Mo with
        | lam M0 R =>
          simp only [loopHeadB, Bool.and_eq_true, beq_iff_eq] at hlh
          obtain ⟨rfl, rfl⟩ := hlh
          have hv := genDef_loopVal n ty (Gen.placeOf ps fi) fi (restOf ps fi) hcf res M0 T0 z s
          rw [← hps] at hv
          have hv : tr (Gen.genDef n ty val).1.val = loopValX n (Gen.placeOf ps fi) (restOf ps fi) res z s := by rw [hval]; exact hv
          rw [hv]
          refine allCE_loopValX (fun m hm => ?_) _ _ _ _ ?_ (allCE_of_noC (lp_noC _ _ _ hself))
          · have hF : (nm2 "Nat" "rec" :: fixedN).all (fun m => !closeName m) = true := by decide +kernel
            have := List.all_eq_true.mp hF m hm
            simp only [bne_iff_ne, ne_eq]; rintro rfl; rw [hcl] at this; cases this
          · refine allCE_tr (Q := fun c => !lpL (trName n) (trName c)) (fun c hc => ?_) _ (allC_remapH _ _ (fun _ => rfl) _ _ _ (allC_of_avoidX hz))
            simp only [lpL, Bool.not_eq_true', Bool.or_eq_false_iff] at hc
            simp only [bne, hc.1.1, Bool.not_false]
        | _ => simp [loopHeadB] at hlh
      · have hnl' : ∀ t c, b ≠ .lam t c := xsh_nonlam hent.1
        have hls : Gen.loopShape val = none := by
          unfold Gen.loopShape
          rw [hval, lamTele_lamX' hnl']
          simp only
          split
          · rename_i R j z s heq
            have := spine_eq' ((gspine_eq b).symm.trans heq)
            simp only [ExprSpec.apps, List.foldl_cons, List.foldl_nil] at this
            exact absurd ⟨_, _, _, _, _, _, this⟩ hl
          · rfl
        have hg : (Gen.genDef n ty val).1 = ⟨n, ty, val⟩ := by simp only [Gen.genDef, hls]
        rw [hg]
        simp only [Prod.mk.injEq] at e0
        obtain ⟨rfl, rfl, rfl⟩ := e0
        have hself := hself_emitXs h j n0 ty0 v0 hj ps res b hs hb hl
        obtain ⟨-, hres⟩ := Gen.ProgAll.emitXs_names h
        have hdot : ∀ e ∈ o, '.' ∉ e.1.toList := fun e he => Gen.ProgAll.nodot_of_reserved (hres e he)
        refine allCE_tr (Q := fun c => trName c != trName (renN (renDom o) n0)) (fun _ h => h) _ (allC_of_consts _ fun c hc => ?_)
        obtain ⟨m0, hm, rfl⟩ := consts_renX _ _ c hc
        simp only [bne_iff_ne, ne_eq]
        intro ec
        cases hf : fragC m0
        · rcases Gen.Calls.emitXs_calls h j n0 ty0 v0 hj m0 (mem_callNames.mpr ⟨hm, hf⟩) with ⟨j', hj', e1⟩ | ⟨rfl, -⟩
          · obtain ⟨e1', h1, rfl⟩ := Option.map_eq_some_iff.mp e1
            have h1m := List.mem_of_getElem? h1
            rw [Gen.renN_renS (List.mem_map_of_mem h1m), Gen.renN_renS (List.mem_map_of_mem (f := (·.1)) hm0)] at ec
            have := trName_renS_inj (hdot _ h1m) (hdot _ hm0) ec
            simp only at this; rw [← this] at hself; exact hself (mem_callNames.mpr ⟨hm, hf⟩)
          · exact hself (mem_callNames.mpr ⟨hm, hf⟩)
        · obtain ⟨h1, -, h3⟩ := hfrag_of (Gen.Calls.emitXs_FL h) (Gen.Calls.emitXs_hdef h) _ hm0 m0 hm hf
          rw [renN_of_not (by simpa using h3)] at ec
          rw [ec, hcl] at h1; cases h1

/-- the constants of the prelude that a stored value may mention -/
def preCs : List Name := ("Nat.rec" :: FL).map trName

/-- **a stored value mentions `preCs` and earlier defs only** -/
theorem genVal_order {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) {kf : Nat} (hprog : Gen.progOkB kf (renameProg o) = true)
    {j : Nat} {e : String × X × X} (hj : (renameProg o)[j]? = some e) :
    allCE (fun m => preCs.contains m || ((renameProg o).take j).any (trName ·.1 == m)) (tr (Gen.genDef e.1 e.2.1 e.2.2).1.val) = true := by
  have hj' := hj
  simp only [renameProg, List.getElem?_map, Option.map_eq_some_iff] at hj'
  obtain ⟨⟨n0, ty0, v0⟩, h0, rfl⟩ := hj'
  have hm0 := List.mem_of_getElem? h0
  have hw : allC (fun c => ("Nat.rec" :: FL).contains c || ((renameProg o).take (j + 1)).any (·.1 == c)) (renX (renDom o) v0) = true := by
    refine allC_of_consts _ fun c hc => ?_
    obtain ⟨m0, hm, rfl⟩ := consts_renX _ _ c hc
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem]
    cases hf : fragC m0
    · right
      have hi : ∃ i ≤ j, (o[i]?.map (·.1)) = some m0 := by
        rcases Gen.Calls.emitXs_calls h j n0 ty0 v0 h0 m0 (mem_callNames.mpr ⟨hm, hf⟩) with ⟨j', hj', e1⟩ | ⟨rfl, -⟩
        · exact ⟨j', Nat.le_of_lt hj', e1⟩
        · exact ⟨j, Nat.le_refl _, by rw [h0]; rfl⟩
      obtain ⟨i, hi, e1⟩ := hi
      obtain ⟨e1', h1, rfl⟩ := Option.map_eq_some_iff.mp e1
      exact ⟨_, List.mem_of_getElem? (i := i) (by rw [List.getElem?_take, ite_eq_left (by omega)]; simp only [renameProg, List.getElem?_map, h1]; rfl), rfl⟩
    · have hF := Gen.Calls.emitXs_FL h _ hm0 m0 hm hf
      obtain ⟨-, -, h3⟩ := hfrag_of (Gen.Calls.emitXs_FL h) (Gen.Calls.emitXs_hdef h) _ hm0 m0 hm hf
      rw [renN_of_not (by simpa using h3)]; exact .inl (List.mem_cons_of_mem _ hF)
  have hg := allCE_tr (P := fun m => preCs.contains m || ((renameProg o).take (j + 1)).any (trName ·.1 == m)) (fun c hc => by
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at hc ⊢
      exact hc.imp (fun h => List.mem_map_of_mem h) fun ⟨x, hx, e⟩ => ⟨x, hx, by rw [e]⟩) _
    (allC_genDef (Q := fun c => ("Nat.rec" :: FL).contains c || ((renameProg o).take (j + 1)).any (·.1 == c))
      (by rw [show ("Nat.rec" :: FL).contains "Nat" = true by decide +kernel]; rfl)
      (by rw [show ("Nat.rec" :: FL).contains "Nat.rec" = true by decide +kernel]; rfl) (renN (renDom o) n0) (renX (renDom o) ty0) hw)
  refine allCE_mono (fun m hm => ?_) (allCE_and hg (genVal_self h hprog h0 rfl))
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem, bne_iff_ne, ne_eq] at hm ⊢
  obtain ⟨hm | ⟨x, hx, rfl⟩, hne⟩ := hm
  · exact .inl hm
  · rw [List.take_add_one, hj] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact .inr ⟨x, hx, rfl⟩
    · simp only [Option.toList_some, List.mem_singleton] at hx; subst hx; exact absurd rfl hne

end Bridge.Close
