/- Bridge.Close.LoopTemp (CLOSE-B-LOOPS): **`SuccTyped` from CLOSE-B's record fold, run in a temp model.**

`Loop.SuccTyped` asks that the succ minor's body of a fuel loop be typed at every `ih`. Here it is derived:
for each `ih`, the loop name is added as a constant valued by `ih` with one more argument (the counter) that it ignores
(`ins_exists`, `val_step`; NOT its δ-value), the
aux records of the succ body are added by `rec_fold` / `kind_step` (they are typed against the loop's HEAD only, so
they do not care), `succ_body` types the body there, and `den_restrict` + `den_back` bring its value back.

The temp model is used for typing only. It is not the model of the final theorem. -/
import Bridge.Close.Loop
import Bridge.Close.Kinds

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC succC)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

theorem MemL.fwd {M : Model V env} {env' : Env} {M' : Model V env'} {φ : LevelParam → Nat}
    (htr : ∀ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval env' φ ρ e x) {Ts : List Expr} {xs : List V}
    (hm : MemL M φ Ts xs) : MemL M' φ Ts xs := by
  induction hm with
  | nil => exact .nil
  | cons hA hx _ ih => exact .cons (fun ρ => htr _ _ _ (hA ρ)) hx ih

theorem suffix_map {α β : Type} (f : α → β) {l : List β} :
    ∀ {L : List α}, l <:+ L.map f → ∃ S, S <:+ L ∧ S.map f = l
  | [], h => ⟨[], List.nil_suffix, by simpa using h⟩
  | a :: L, h => by
    rcases List.suffix_cons_iff.mp h with h | h
    · exact ⟨a :: L, List.suffix_refl _, h.symm⟩
    · obtain ⟨S, hS, e⟩ := suffix_map f h
      exact ⟨S, hS.trans (List.suffix_cons a L), e⟩

theorem find_extL_ne : ∀ (L : List (List Ent)) (env : Env) {m : Name}, m ∉ recNames L →
    (extL env L).find? m = env.find? m
  | [], _, _, _ => rfl
  | g :: gs, env, m, h => by
    simp only [recNames, List.flatMap_cons, List.mem_append, not_or] at h
    show (extL (extG env g) gs).find? m = _
    rw [find_extL_ne gs _ h.2, find_extG_ne h.1]

theorem findProj_extG : ∀ (g : List Ent) (env : Env), (∀ m ∈ gNames g, env.find? m = none) → (gNames g).Nodup →
    ∀ T i, (extG env g).findProj? T i = env.findProj? T i
  | [], _, _, _, _, _ => rfl
  | e :: es, env, hfr, hnd, T, i => by
    simp only [gNames, List.map_cons] at hfr hnd
    obtain ⟨hn, hnd'⟩ := List.nodup_cons.mp hnd
    have hfe : env.find? e.ci.name = none := by rw [Ent.ci_name]; exact hfr _ List.mem_cons_self
    show (extG (ext env e.ci) es).findProj? T i = _
    rw [findProj_extG es _ (fun m hm => by
      rw [find_ext_ne (by rw [Ent.ci_name]; exact fun h => hn (h ▸ hm))]
      exact hfr m (List.mem_cons_of_mem _ hm)) hnd' T i]
    exact findProj_ext hfe (by cases e <;> exact fun _ h => nomatch h) T i

theorem findProj_extL : ∀ (L : List (List Ent)) (env : Env), (∀ m ∈ recNames L, env.find? m = none) →
    (recNames L).Nodup → ∀ T i, (extL env L).findProj? T i = env.findProj? T i
  | [], _, _, _, _, _ => rfl
  | g :: gs, env, hfr, hnd, T, i => by
    simp only [recNames, List.flatMap_cons] at hfr hnd
    obtain ⟨hg, hgs, hdis⟩ := List.nodup_append.mp hnd
    show (extL (extG env g) gs).findProj? T i = _
    rw [findProj_extL gs _ (fun m hm => by
      rw [find_extG_ne (fun h => hdis _ h _ hm rfl)]
      exact hfr m (List.mem_append_right _ hm)) hgs T i]
    exact findProj_extG g env (fun m hm => hfr m (List.mem_append_left _ hm)) hg T i

theorem mem_recDs {x : Declaration} : ∀ {L : List (List Ent)} {ds : Array Declaration}, x ∈ ds → x ∈ recDs ds L
  | [], _, h => h
  | g :: gs, ds, h => by
    show x ∈ recDs (pushG ds g) gs
    exact mem_recDs (mem_pushG_ds h)

/-- **`SuccTyped` from the fold.** `Ls`: the record kinds of the succ body's aux defs, deps first; `tabF`: a table
holding the loop's head and theirs (CLOSE-B's table at the loop's position). -/
theorem succTyped_fold {M : Model V env} {ds : Array Declaration} {eqs : List (Expr × Expr)} (tabF : Tab)
    {K : Nat} {sig : String → Option (List Sh × Sh)} {kf : Nat} {nS : String} {cj : Nat} {rest : List Sh} {res : Sh} {s : X}
    (v : Expr) (hint : ReducibilityHint) (Ls : List RK)
    (hb : Base eqs M) (hst : Stores ds env) (hthms : DeqOk ds tabF eqs)
    (htab : TabOk M (tabOff tabF fun m => m == trName nS || (recNames (Ls.map RK.toG)).contains m))
    (hhN : ∀ h, tabF (trName nS) = some h →
      h.ps = [] ∧ piV h.Ts h.B = piV ((mv cj (Sh.nt :: rest)).map trS) (trS res) ∧ headSc h = true)
    (hfn : env.find? (trName nS) = none) (hnF : trName nS ≠ falseName) (hnE : trName nS ≠ eqName)
    (hwT : EngineLam.wfk 0 (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true)
    (heT : ecl (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true)
    (hlT : letFree (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true)
    (hnoC : ∀ p ∈ eqs, noC (trName nS) p.1 = true)
    (hfr : ∀ m ∈ recNames (Ls.map RK.toG), env.find? m = none)
    (hnd : (trName nS :: recNames (Ls.map RK.toG)).Nodup)
    (hkey : KeyUniq (Ls.map RK.toG))
    (hhd : ∀ g ∈ Ls.map RK.toG, ∀ e ∈ g, letFree e.ty = true ∧ match e with
      | .d k T _ _ => ∀ h, tabF k = some h → h.ps = [] ∧ piV h.Ts h.B = T ∧ headSc h = true
      | .t n _ _ => tabF n = none)
    (hall : ∀ x xs, (x :: xs) <:+ Ls →
      kindB (tabB tabF ((x :: xs).map RK.toG)) eqs K sig kf (Ls.map RK.toG) x = true)
    (hPr : tabF (nm "Prod") = some GenIte.prodHead)
    (hoks : nok sig kf K tabF eqs (trName nS) isu (.nt :: (mv cj (Sh.nt :: rest)).reverse) s = true)
    (htys : tyOk tabF eqs ((.nt :: (mv cj (Sh.nt :: rest)).reverse).map trS) K (N (trName nS) isu (.nt :: (mv cj (Sh.nt :: rest)).reverse) s)
      (trS res) = true)
    (haux : ∀ p ∈ auxRecs sig kf (trName nS) isu (.nt :: (mv cj (Sh.nt :: rest)).reverse) s,
      (∃ h, tabF p.1 = some h ∧ h.ps = []) ∧ ∃ g ∈ Ls.map RK.toG, p ∈ defsOf g)
    (hcl : ∀ (φ : LevelParam → Nat), ∀ T ∈ rest.map trS, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A)
    (hcj : cj ≤ rest.length) (hws : EngineLam.wfk (rest.length + 2) (tr s) = true)
    (hms : Gen.NoFuel.mentions (rest.length - cj + 1) s = false)
    (hnoN : noC (trName nS) (tr (sRemap nS cj rest.length s)) = true)
    (hnoR : noCs (fun m => (recNames (Ls.map RK.toG)).contains m) (tr (sRemap nS cj rest.length s)) = true) :
    SuccTyped M nS cj rest res s := by
  refine succTyped_of_temp (sig := sig) (kf := kf) (K := K) (isu := isu) hcj hws hms (fun φ NV P RV ih hN hPi hR hih => ?_)
  let R := Ls.map RK.toG
  let T := piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨hk_notin, hndR⟩ := List.nodup_cons.mp hnd
  -- the loop name, valued by `ih` with one more argument that it ignores
  obtain ⟨PF, F, dPF, hXm, hFi⟩ := ins_exists hR hN cj (rest.map trS) P ih (by simpa using hcj) (hcl φ) hPi hih
  have dT : Denotes M.cval env φ ρ0 T PF := by
    show Denotes M.cval env φ ρ0 (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) PF
    rw [← mv_map]; exact dPF ρ0
  obtain ⟨M1, hP1, hnat1, htab1, heqs1, hcv1, htr1, hk1, hback1⟩ := val_step hb.hP hb.hnat htab hb.heqs (trName nS)
    T v hint hfn hnF hnE hwT heT hnoC F ⟨_, den_phi hb.hP dT heT, hXm⟩
  have hst1 : Stores (ds.push (.defnDecl ⟨trName nS, [], T⟩ v hint)) (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)) :=
    stores_ext hst (c := .defnInfo ⟨trName nS, [], T⟩ v hint) hfn (pd := .defnDecl ⟨trName nS, [], T⟩ v hint)
      (fun cv hcv => by
        simp only [Cached.Declaration.Declares] at hcv; subst hcv
        exact ⟨rfl, rfl, annotOf_self hlT⟩)
  have hne : ∀ m ∈ recNames R, m ≠ trName nS := fun m hm e => hk_notin (e ▸ hm)
  have hfr1 : ∀ m ∈ recNames R, (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)).find? m = none := fun m hm => by
    rw [find_ext_ne (c := .defnInfo ⟨trName nS, [], T⟩ v hint) (hne m hm)]; exact hfr m hm
  obtain ⟨cC, hfC, hrC, hlC⟩ := hb.fC
  obtain ⟨cM, hfM, hrM⟩ := hb.fM
  have hfrN : ∀ n ∈ gNames [Ent.d (trName nS) T v hint], env.find? n = none := fun n hn => by
    simp only [gNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Ent.name] at hn
    rw [hn]; exact hfn
  have hG1 : GenStored (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)) := by
    obtain ⟨⟨c1, f1, r1⟩, ⟨c2, f2, r2⟩, ⟨c3, f3, r3⟩, ⟨c4, f4, r4⟩, ⟨c5, f5, r5⟩, ⟨c6, f6, r6⟩⟩ := hb.gen
    exact ⟨⟨c1, find_extG hfrN f1, r1⟩, ⟨c2, find_extG hfrN f2, r2⟩, ⟨c3, find_extG hfrN f3, r3⟩,
      ⟨c4, find_extG hfrN f4, r4⟩, ⟨c5, find_extG hfrN f5, r5⟩, ⟨c6, find_extG hfrN f6, r6⟩⟩
  have hB1 : BB eqs R M1 :=
    ⟨⟨hP1, hnat1, heqs1,
      ⟨cC, by rw [find_ext_ne (c := .defnInfo ⟨trName nS, [], T⟩ v hint) (ne_found hfC hfn)]; exact hfC, hrC, hlC⟩,
      ⟨cM, by rw [find_ext_ne (c := .defnInfo ⟨trName nS, [], T⟩ v hint) (ne_found hfM hfn)]; exact hfM, hrM⟩,
      fun φ' ρ' => (hb.hEq φ' ρ').elim fun E h => ⟨E, htr1 φ' ρ' _ _ h⟩, hG1⟩,
     fun g hg p hp hf => by
      refine absurd (hfr1 p.1 (List.mem_flatMap.mpr ⟨g, hg, ?_⟩)) hf
      simp only [defsOf, List.mem_filterMap] at hp
      obtain ⟨e, he, hep⟩ := hp
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      cases e <;> simp at hep
      rw [← hep]; rfl⟩
  have htabS : TabOk M1 (tabB tabF R) := by
    intro m hd hm
    simp only [tabB, tabOff] at hm
    split at hm
    · cases hm
    · rename_i hc
      by_cases e : m = trName nS
      · subst e
        obtain ⟨hps, hT, hsc⟩ := hhN hd hm
        refine headSem_defn hst1 M1 ⟨v, hint, ?_⟩ hsc
        rw [hps, hT]; exact Array.mem_push_self
      · refine htab1 m hd ?_
        have e' : (m == trName nS) = false := by simpa [beq_iff_eq] using e
        show (if (m == trName nS || (recNames (Ls.map RK.toG)).contains m) = true then none else tabF m) = some hd
        rw [e', Bool.false_or, ite_eq_right hc]; exact hm
  -- the aux records of `s`
  obtain ⟨M', hst', hB', htab', hsame', htr', -⟩ := rec_fold tabF (BB eqs R) R
    (ds.push (.defnDecl ⟨trName nS, [], T⟩ v hint))
    (fun g gs hsuf ds' env' M hstM hsub hB htab hfrg => by
      obtain ⟨S, hS, e⟩ := suffix_map RK.toG hsuf
      match S, hS, e with
      | x :: xs, hS, e =>
        simp only [List.map_cons, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact bb_step hkey (hsuf.mem List.mem_cons_self) hB hfrg
          (kind_step x (hall x xs hS) hstM
            (fun t ht => (hthms t ht).1.imp fun w hw => hsub _ (Array.mem_push_of_mem _ hw)) hB htab hfrg))
    hhd R (List.suffix_refl _) M1 hst1 (fun _ h => h) hB1 htabS hfr1 hndR
  have eT : tabB tabF [] = tabF := by funext n; simp [tabB, tabOff, recNames]
  rw [eT] at htab'
  obtain ⟨hb', hd'⟩ := hB'
  obtain ⟨cC', hfC', -, hlC'⟩ := hb'.fC
  obtain ⟨NV', Z0, SU, hN'⟩ := natSem hb'.hP hb'.hnat
  obtain rfl := Denotes_functional ((hN' φ).dN ρ0) (htr' φ ρ0 _ _ (htr1 φ ρ0 _ _ (hN ρ0)))
  have hadel : ADel M' sig kf (trName nS) isu (.nt :: (mv cj (Sh.nt :: rest)).reverse) s := by
    intro p hp
    obtain ⟨⟨h, ht, hps⟩, g, hg, hpg⟩ := haux p hp
    have hs := htab' _ _ ht
    have dC : ∀ φ ρ, Denotes M'.cval _ φ ρ (.const p.1 []) (M'.cval p.1 φ) := fun φ ρ => by
      have := hs.den φ ρ [] (by rw [hps]; rfl)
      rwa [hps] at this
    exact ⟨dC, fun φ ρ => hd' g hg p hpg (const_found (dC φ ρ)) φ ρ⟩
  have hzs : (recNames R).contains natZeroName = false ∧ (recNames R).contains natSuccName = false := by
    have hn := hnat1
    unfold natLitSupported at hn
    simp only [Bool.and_eq_true] at hn
    obtain ⟨⟨-, h2⟩, h3⟩ := hn
    constructor
    · cases hc : (recNames R).contains natZeroName with
      | false => rfl
      | true => rw [hfr1 _ (by simpa using hc)] at h2; cases h2
    · cases hc : (recNames R).contains natSuccName with
      | false => rfl
      | true => rw [hfr1 _ (by simpa using hc)] at h3; cases h3
  have hthms' : DeqOk (recDs (ds.push (.defnDecl ⟨trName nS, [], T⟩ v hint)) R) tabF eqs := fun t ht =>
    ⟨(hthms t ht).1.imp fun w hw => mem_recDs (Array.mem_push_of_mem _ hw), (hthms t ht).2⟩
  refine ⟨_, M', tabF, eqs, cC', F, Z0, SU, _, hb'.hP, hb'.hnat, htab', hb'.heqs, hst', hthms',
    hPr, hfC', hlC', hoks, hadel, htys, hN' φ, fun ρ => htr' φ ρ _ _ (htr1 φ ρ _ _ (hR ρ)),
    fun ρ Yc hY => Denotes_functional hY (htr' φ ρ _ _ (hk1 φ ρ)), fun k hk => hFi k hk,
    fun xs hm => MemL.fwd (fun ρ e x h => htr' φ ρ e x (htr1 φ ρ e x h)) hm, fun ρ Y h => ?_⟩
  refine hback1 φ ρ _ _ hnoN (den_restrict (fun m => (recNames R).contains m)
    (fun m hm => find_extL_ne R _ (by simpa using hm)) (fun m hm => hsame' m (by simpa using hm))
    (findProj_extL R _ hfr1 hndR) hzs.1 hzs.2 h hnoR)

/-! ## the two steps as `StepOut` (the fold's interface) -/

section out
variable {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
  (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  {ds : Array Declaration} (acc : Stores ds env) (hthms : DeqOk ds tab eqs)
  {sig : String → Option (List Sh × Sh)} {kf K : Nat} {nS : String} {cj : Nat} {rest : List Sh} {res : Sh} {z s : X}
  {ru : Name} {cR cC cn cZ cS : ConstantInfo}
include hP hnat htab heqs acc hthms

/-- **the loop def group** `[.d n T v hint]` -/
theorem loop_def_out (c : LoopCk M tab eqs sig kf K nS cj rest res z s ru cR cC iz) (hint : ReducibilityHint)
    (hfn : env.find? (trName nS) = none) (hnF : trName nS ≠ falseName) (hnE : trName nS ≠ eqName)
    (hw : EngineLam.wfk 0 (loopValX nS cj rest res z s) = true)
    (hwT : EngineLam.wfk 0 (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true)
    (he : ecl (loopValX nS cj rest res z s) = true) (heT : ecl (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) = true)
    (hnoC : ∀ p ∈ eqs, noC (trName nS) p.1 = true) :
    StepOut tab eqs M
      [.d (trName nS) (piV ((mv cj (Sh.nt :: rest)).map trS) (trS res)) (loopValX nS cj rest res z s) hint] := by
  obtain ⟨M1, h1, h2, h3, h4, h5, h6, -, h8⟩ :=
    loop_def_step hP hnat htab heqs acc hthms c hint hfn hnF hnE hw hwT he heT hnoC
  refine ⟨M1, h1, h2, h3, h4, fun m hm => h5 m ?_, h6, fun p hp => ?_⟩
  · simpa [gNames, Ent.name] using hm
  · simp only [defsOf, List.filterMap_cons, List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact h8

/-- **the loop equations group** `[.t n.zero stmtZ pf, .t n.succ stmtS pf']` -/
theorem loop_eqs_out (c : LoopCk M tab eqs sig kf K nS cj rest res z s ru cR cC iz)
    (q : LoopEq M tab eqs sig kf K nS cj rest res z s cn cZ cS iz isu) (zn sn : Name) (pfZ pfS : Expr)
    (hfz : env.find? zn = none) (hfs : env.find? sn = none) (hzs : sn ≠ zn)
    (hzF : zn ≠ falseName) (hzE : zn ≠ eqName) (hsF : sn ≠ falseName) (hsE : sn ≠ eqName)
    (hwZ : EngineLam.wfk 0 (stmtZ nS cj rest res z iz) = true) (hwS : EngineLam.wfk 0 (stmtS nS cj rest res s isu) = true)
    (heZ : ecl (stmtZ nS cj rest res z iz) = true) (heS : ecl (stmtS nS cj rest res s isu) = true)
    (hnoC : ∀ p ∈ eqs, noC zn p.1 = true ∧ noC sn p.1 = true) :
    StepOut tab eqs M [.t zn (stmtZ nS cj rest res z iz) pfZ, .t sn (stmtS nS cj rest res s isu) pfS] := by
  obtain ⟨M2, h1, h2, h3, h4, h5, h6⟩ :=
    loop_eqs_step hP hnat htab heqs acc hthms c q zn sn hfz hfs hzs hzF hzE hsF hsE hwZ hwS heZ heS hnoC
  refine ⟨M2, h1, h2, h3, h4, fun m hm => ?_, h6, fun p hp => by simp [defsOf] at hp⟩
  simp only [gNames, List.map_cons, List.map_nil, List.mem_cons, Ent.name, List.not_mem_nil, or_false, not_or] at hm
  exact h5 m hm.1 hm.2

end out

end Bridge.Close
